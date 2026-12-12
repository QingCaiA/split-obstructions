import SplitNine.Base

/-! Small total certificate checkers. Vertex numbers are base-16 digits.
Bit 9i+j records the ordered incidence i,j. -/
namespace SplitNine

noncomputable def edge (i j : ℕ) := (1 <<< (9*i+j)) ||| (1 <<< (9*j+i))

noncomputable def grow (g n i j : ℕ) := g ||| edge n i ||| edge n j

noncomputable def digit (p i : ℕ) := (p >>> (4*i)) &&& 15

noncomputable def subMask (x y : ℕ) := (x &&& y) == x

/-- A step takes four digits: removed vertex, allowed same-side neighbour
still present, then two allowed right neighbours (used only on the left). -/
noncomputable def peel (g l : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => z == 0) (fun _ rec z c =>
    let i := digit c 0
    let row := (g >>> (9*i)) &&& 511
    let r := 511 ^^^ l
    let side := if l.testBit i then l else r
    subMask (row &&& z &&& side) (1 <<< digit c 1) &&
    (!l.testBit i || subMask (row &&& r) ((1 <<< digit c 2) ||| (1 <<< digit c 3))) &&
    rec (z &&& (511 ^^^ (1 <<< i))) (c >>> 16))

noncomputable def positive (g c : ℕ) := peel g (c &&& 511) 9 511 (c >>> 9)

noncomputable def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)

noncomputable def relabel (n g h p : ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (digit p i < n) &&
    (List.range n).all fun j =>
      (i == j || digit p i != digit p j) &&
      (!g.testBit (9*i+j) || h.testBit (9*digit p i+digit p j))

noncomputable def terminal (g c : ℕ) : Bool :=
  if c < 2^40 then
    let h := if c >>> 36 == 0 then A else if c >>> 36 == 1 then B else C
    relabel 9 g h c
  else positive g c

noncomputable def fan (g : ℕ) (cs : List ℕ) : Bool :=
  cs.length == (pairs 8).length &&
    ((pairs 8).zip cs).all fun t => terminal (grow g 8 t.1.1 t.1.2) t.2

end SplitNine

namespace SplitNine

noncomputable def aligned {α β : Type} (p : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  ys.length == xs.length && (xs.zip ys).all fun t => p t.1 t.2

theorem aligned_sound {α β : Type} {p : α → β → Bool} {xs : List α} {ys : List β}
    (ok : aligned p xs ys = true) : ∀ x ∈ xs, ∃ y, p x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp [aligned] at ok
    | cons b ys =>
      simp only [aligned, Bool.and_eq_true, beq_iff_eq, List.length_cons,
        Nat.succ.injEq, List.zip_cons_cons, List.all_cons] at ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨b,ok.2.1⟩
      · exact ih (ys := ys) (by simpa [aligned] using And.intro ok.1 ok.2.2) _ h

noncomputable def link (k : ℕ) (hs : List ℕ) (g : ℕ) (ij : ℕ × ℕ) (c : ℕ) : Bool :=
  let u := grow g k ij.1 ij.2
  let t := c >>> 36
  if lt : t < hs.length then u == hs[t] || relabel (k+1) u hs[t] c else false

noncomputable def layer (k : ℕ) (hs : List ℕ) (gs : List ℕ) (cs : List (List ℕ)) :=
  aligned (fun g => aligned (link k hs g) (pairs k)) gs cs

def Ready (gs : List ℕ) : Prop := ∀ g ∈ gs, ∃ cs, fan g cs = true

theorem combine {xs ys : List ℕ} (a : Ready xs) (b : Ready ys) : Ready (xs ++ ys) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

end SplitNine
