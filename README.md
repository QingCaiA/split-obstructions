# Smallest obstructions to a one-sided forest partition

[中文成果说明](README.zh-CN.md) · [Paper](PAPER.md) · [Theorem map](CLAIMS.md) · [Priority review](PRIORITY.md) · [Verification](verification/check.txt)

A graph **splits** when its vertices can be partitioned into two induced forests $L,R$ with at most two neighbours in $R$ for each vertex of $L$. There is no crossing restriction on $R$. This is the [one-sided criterion](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Nine.lean#L11) from an earlier study of prescribed colour distributions.

**Nine vertices are necessary and sufficient for failure among simple graphs of degeneracy at most two.** There are exactly three failures of order nine up to isomorphism. Each has 15 edges and admits a split after deleting any edge. Exactly B is a 2-tree. It is the earlier nine-vertex example, in its original labelling.

![A, B and C with degree-five vertices in teal](three.svg)

The number of vertices of degree five distinguishes the graphs. [The main Lean file](SplitNine/Results.lean#L40) quantifies over arbitrary finite carriers and does not require connectivity.

## Two further results

* Through order nine there is an equivalent existence test. Keep the crossing bound, forbid cycles of lengths at most five on the left and forbid triangles on the right. [The full two-parameter theorem](SplitNine/Results.lean#L70) gives the precise cutoffs by type.
* There are [edge-minimal failures on $3m$ vertices](SplitNine/Rings.lean#L430) for every $m\ge3$, starting at B. Each is also minimal under vertex deletion. [No finite obstruction list](SplitNine/Forbidden.lean#L56) suffices on the whole class, even mixing ordinary and induced patterns. [No fixed finite cycle cutoffs suffice either](SplitNine/RingSpectrum.lean#L81).

The parent work showed that failure is sufficient for a linear threshold. The present results determine the first failures of the partition test. They do not settle necessity for linearity, classify all larger obstructions or resolve [the full threshold question](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31).

## Reproduction

Use Lean 4.19.0, Git, Python 3.10 or newer and the locked Lake dependencies. With the toolchain installed, the following commands obtain the external packages and their build cache, then check the project.

```sh
lake exe cache get
python verify.py
```

If the matching packages are already built, reuse their common parent directory.

```sh
python verify.py --packages /path/to/packages
```

`verify.py` checks package Git revisions and tracked files, regenerates the certificate bytes in memory, compiles every local module with one Lean worker into an empty temporary directory and treats warnings as errors. [Audit.lean](Audit.lean) prints public statements and their axioms. [Replay.lean](Replay.lean) builds a separate environment containing only external imports, submits every project declaration through `Lean.Environment.replay`, checks that all were added, and audits their transitive axioms. It rejects local axioms and unsafe or partial declarations. The external libraries and toolchain are trusted dependencies. The replay concerns this project's full declaration set.

The large [data module](SplitNine/Data.lean) can take several minutes to reduce and replay. The commands `python generate.py --check` and `python verify.py --record` respectively compare the candidate certificates with the committed bytes and save a new log after successful verification. No external search result is an axiom. The proof uses kernel reduction, including `decide +kernel`, without a native evaluation shortcut.

The [recorded run](verification/check.txt#L687) checked 147 named public proofs. Kernel replay accepted 482 declarations in 13 modules, including 374 theorem declarations. The only axioms in their combined dependency closure were `propext`, `Quot.sound` and `Classical.choice`.

## Credit

QingCaiA, 2026. OpenAI Codex assisted with the research, Lean proofs, implementation and writing. Original code is distributed under [MIT](LICENSE). The paper, text and diagram are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE.md) for attribution and dependencies. No claim of global priority, first formalization or external peer review.
