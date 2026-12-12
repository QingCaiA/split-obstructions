"""Rebuild, audit and replay SplitNine with one Lean worker and pinned imports."""
from pathlib import Path
import subprocess
import re
import json
import argparse
import hashlib
import os
import sys
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
sys.stdout.reconfigure(encoding="utf-8")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
parser.add_argument("--record", action="store_true")
parser.add_argument("--make-audit", action="store_true", help="regenerate Audit.lean and exit")
args = parser.parse_args()

order = "Base Checks Data Peeling Negative Cover Structure Deletion Results Rings RingSpectrum Forbidden".split()
library = [Path("SplitNine", name + ".lean") for name in order] + [Path("SplitNine.lean")]
if set(Path("SplitNine").glob("*.lean")) != set(library[:-1]):
    raise SystemExit("Module list changed")

statements = ["import SplitNine", "set_option pp.proofs false", ""]
names = []
for path in library:
    source = path.read_text(encoding="utf-8")
    if re.search(r"\b(unsafe|partial|axiom|sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|"
                 r"run_tac|run_cmd|implemented_by|extern|trustCompiler|proof_wanted)\b", source):
        raise SystemExit("Unexpected construct in " + str(path))
    scope = []
    statements.append("-- " + path.name)
    for line in source.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end "):
            scope.pop()
        m = re.match(r"^(?:noncomputable )?(theorem|lemma|def|abbrev) ([^\s({:]+)", line)
        if m:
            key = ".".join(scope+[m[2]])
            if m[1] in ("theorem", "lemma"):
                names.append(key)
                statements += ["#check " + key, "#print axioms " + key]
            elif path.stem != "Data":
                statements.append("#print " + key)
    statements.append("")
audit = "\n".join(statements).encode()
if args.make_audit:
    Path("Audit.lean").write_bytes(audit)
    sys.exit(0)
if Path("Audit.lean").read_bytes() != audit or not names:
    raise SystemExit("Stale or incomplete audit")

env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0", PYTHONDONTWRITEBYTECODE="1")
lines = []

def log(text):
    lines.append(text)
    print(text, flush=True)

def run(*cmd, cwd=root):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    out = proc.stdout.strip()
    if out:
        log(out)
    if proc.returncode or re.search(r"PANIC|warning:|error:|uncaught exception", out):
        raise SystemExit("Failed " + str(cmd[0]))
    return out

def manifest():
    files = library + [Path(f) for f in ("Audit.lean", "Replay.lean", "verify.py", "generate.py",
                                         "lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    return {f.as_posix(): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}

initial = manifest()
log(f"Checking {len(library)} modules and {len(names)} named public proofs")
log("Python " + sys.version.split()[0])
run(sys.executable, "generate.py", "--check")
version = run("lean", "--version")
if "version 4.19.0," not in version or "6caaee842e94" not in version:
    raise SystemExit("Wrong Lean release")
libs = []
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    d = (args.packages / pkg["name"]).resolve()
    log("Checking revision and tracked files for " + pkg["name"])
    if run("git", "rev-parse", "HEAD", cwd=d) != pkg["rev"]:
        raise SystemExit("Unexpected revision")
    if run("git", "status", "--porcelain", "--untracked-files=no", cwd=d):
        raise SystemExit("Tracked files changed")
    libs.append(d / ".lake/build/lib/lean")

opts = ["lean", "-j1", "-DwarningAsError=true"]
with tempfile.TemporaryDirectory(prefix="split-nine-") as build:
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build]+libs))
    Path(build,"SplitNine").mkdir()
    log("Fresh output directory. LEAN_PATH contains that directory and external builds only.")
    for path in library:
        dest = path.with_suffix(".olean")
        log(" ".join(opts) + " -o $BUILD/" + dest.as_posix() + " " + path.as_posix())
        run(*opts, "-o", Path(build, dest), path)
    log("PASS clean build")
    log(" ".join(opts) + " Audit.lean")
    out = run(*opts, "Audit.lean")
    if any("'" + name + "'" not in out for name in names):
        raise SystemExit("Missing theorem audit")
    log("PASS individual statement and axiom checks")
    log(" ".join(opts) + " --run Replay.lean")
    replay = run(*opts, "--run", "Replay.lean")
    if (f"PASS kernel replay {len(library)} modules " not in replay or
        "PASS transitive axioms after replay" not in replay or
        any("Module " + ".".join(path.with_suffix("").parts) + " (" not in replay for path in library)):
        raise SystemExit("Replay incomplete")
if manifest() != initial:
    raise SystemExit("Input changed during verification")
log("SHA256 inputs")
for filename, digest in initial.items():
    log(digest+"  "+filename)
log("PASS all checks")
if args.record:
    Path("verification").mkdir(exist_ok=True)
    Path("verification/check.txt").write_bytes(("\n".join(lines)+"\n").encode())

