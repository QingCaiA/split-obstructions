import SplitNine.Base
import Mathlib.Data.Finset.Prod

/-!
# Distinguishing the three obstructions

The number of vertices of degree five distinguishes them. An induced square
excludes *every* possible 2-tree construction order in two of the cases.
-/

namespace SplitNine
open Finset

variable {W : Type*} {X : Finset W} {G : W → W → Prop} {g h : ℕ}

theorem symA : ∀ x y, Adj A x y → Adj A y x := by decide
theorem symB : ∀ x y, Adj B x y → Adj B y x := by decide
theorem symC : ∀ x y, Adj C x y → Adj C y x := by decide
theorem loopA : ∀ x, ¬ Adj A x x := by decide
theorem loopB : ∀ x, ¬ Adj B x x := by decide
theorem loopC : ∀ x, ¬ Adj C x x := by decide

theorem deg_of_earlier (small : ∀ x : V,
    (univ.filter fun y => y < x ∧ Adj g x y).card ≤ 2) (irr : ∀ x, ¬ Adj g x x) :
    DegTwo (Adj g) univ := by
  intro T _ hT
  let x := T.max' hT
  refine ⟨x, T.max'_mem hT, (card_le_card ?_).trans (small x)⟩
  intro y hy
  obtain ⟨mem, adj⟩ := mem_filter.mp hy
  have ne : y ≠ x := fun eq => irr x (eq ▸ adj)
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (T.le_max' y mem) ne, adj⟩

theorem degA : DegTwo (Adj A) univ := deg_of_earlier (by decide) loopA
theorem degB : DegTwo (Adj B) univ := deg_of_earlier (by decide) loopB
theorem degC : DegTwo (Adj C) univ := deg_of_earlier (by decide) loopC

/-- For a simple graph, half the number of ordered adjacent pairs. -/
noncomputable def edgeCount (X : Finset W) (G : W → W → Prop) [DecidableRel G] : ℕ :=
  ((X ×ˢ X).filter fun p => G p.1 p.2).card / 2

theorem edgesA : edgeCount univ (Adj A) = 15 := by decide
theorem edgesB : edgeCount univ (Adj B) = 15 := by decide
theorem edgesC : edgeCount univ (Adj C) = 15 := by decide

theorem matches_edges [DecidableRel G] (m : Matches X G g) :
    edgeCount X G = edgeCount univ (Adj g) := by
  obtain ⟨f, inj, surj, adj⟩ := m
  unfold edgeCount
  refine congrArg (fun k : ℕ => k / 2) (card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_)
  · intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      (adj _ hx _ hy).mp (mem_filter.mp hp).2⟩
  · intro p hp q hq eq
    obtain ⟨px, py⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨qx, qy⟩ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (inj px qx (Prod.mk.inj eq).1) (inj py qy (Prod.mk.inj eq).2)
  · rintro ⟨u, v⟩ huv
    obtain ⟨x, hx, hfx⟩ := surj u
    obtain ⟨y, hy, hfy⟩ := surj v
    subst u v
    exact ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
      (adj x hx y hy).mpr (mem_filter.mp huv).2⟩, rfl⟩

noncomputable def degreeFive (g : ℕ) : ℕ :=
  (univ.filter fun x => (univ.filter (Adj g x)).card = 5).card

theorem iso_degreeFive (m : Iso g h) : degreeFive g = degreeFive h := by
  obtain ⟨p, adj⟩ := m
  refine card_bijective p p.bijective ?_
  intro x
  have d : (univ.filter (Adj g x)).card = (univ.filter (Adj h (p x))).card := by
    refine card_bijective p p.bijective ?_
    intro y
    simp only [mem_filter, mem_univ, true_and, adj]
  simp only [mem_filter, mem_univ, true_and, d]

theorem degreeFive_ABC : degreeFive A = 2 ∧ degreeFive B = 3 ∧ degreeFive C = 1 :=
  by decide

theorem nonisoAB : ¬ Iso A B := fun m => (by decide : degreeFive A ≠ degreeFive B) (iso_degreeFive m)
theorem nonisoAC : ¬ Iso A C := fun m => (by decide : degreeFive A ≠ degreeFive C) (iso_degreeFive m)
theorem nonisoBC : ¬ Iso B C := fun m => (by decide : degreeFive B ≠ degreeFive C) (iso_degreeFive m)


/-! Parent tables in the construction order, so the numbers in Base can be
checked directly against short descriptions of the labelled graphs. -/

noncomputable def parentsA (x : V) : Finset V :=
  if x.val ≤ 0 then ∅ else
  if x.val ≤ 1 then {0} else
  if x.val ≤ 4 then {0,1} else
  if x.val ≤ 5 then {0,2} else
  if x.val ≤ 6 then {1,2} else
  {3,4}

/-- The labelling of nineParents in Rainbow/Nine.lean at a07dede. -/
noncomputable def nineParents (x : V) : Finset V :=
  if x.val ≤ 0 then ∅ else
  if x.val ≤ 1 then {0} else
  if x.val ≤ 3 then {0,1} else
  if x.val ≤ 4 then {1,2} else
  if x.val ≤ 5 then {2,0} else
  if x.val ≤ 6 then {0,3} else
  if x.val ≤ 7 then {1,4} else
  {2,5}

def Nine (i j : V) : Prop := i ∈ nineParents j ∨ j ∈ nineParents i

noncomputable def parentsC (x : V) : Finset V :=
  if x.val ≤ 0 then ∅ else
  if x.val ≤ 1 then {0} else
  if x.val ≤ 3 then {0,1} else
  if x.val ≤ 4 then {0,2} else
  if x.val ≤ 5 then {1,2} else
  if x.val ≤ 6 then {2,3} else
  {4,5}

theorem A_iff_parents : ∀ i j, Adj A i j ↔ i ∈ parentsA j ∨ j ∈ parentsA i := by decide
theorem B_iff_nine : ∀ i j, Adj B i j ↔ Nine i j := by unfold Nine; decide
theorem C_iff_parents : ∀ i j, Adj C i j ↔ i ∈ parentsC j ∨ j ∈ parentsC i := by decide

/-- Begin with an edge and add each subsequent vertex on an existing edge. -/
def TwoTreeOrder {n : ℕ} (H : Fin n → Fin n → Prop) [DecidableRel H] : Prop :=
  2 ≤ n ∧ (∀ x y, H x y → H y x) ∧ (∀ x, ¬ H x x) ∧
  (∀ x y, x.val = 0 → y.val = 1 → H x y) ∧
  ∀ x : Fin n, 2 ≤ x.val →
    (univ.filter fun y => y < x ∧ H x y).card = 2 ∧
    ∀ u v, u < x → v < x → H x u → H x v → u ≠ v → H u v

/-- No labelling is prescribed. The map enumerates the carrier exactly once. -/
def TwoTree (X : Finset W) (G : W → W → Prop) [DecidableRel G] : Prop :=
  ∃ n : ℕ, ∃ f : Fin n → W, Function.Injective f ∧
    (∀ i, f i ∈ X) ∧ (∀ x ∈ X, ∃ i, f i = x) ∧
    TwoTreeOrder (fun i j => G (f i) (f j))

set_option maxHeartbeats 800000 in
theorem orderB : TwoTreeOrder (Adj B) := by
  simp only [TwoTreeOrder, ← and_imp]
  decide

theorem matchesB_twoTree [DecidableRel G] (m : Matches X G B) : TwoTree X G := by
  obtain ⟨p, inj, surj, adj⟩ := m
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice surj
  have hpf : ∀ i, p (f i) = i := fun i => (hf i).2
  refine ⟨9, f, Function.LeftInverse.injective hpf, fun i => (hf i).1,
    fun x hx => ⟨p x, inj (hf (p x)).1 hx (hpf (p x))⟩, ?_⟩
  have eq : (fun i j => G (f i) (f j)) = Adj B := by
    funext i j
    exact propext ((adj _ (hf i).1 _ (hf j).1).trans (by rw [hpf, hpf]))
  have aux : ∀ (H : V → V → Prop) [DecidableRel H], H = Adj B → TwoTreeOrder H := by
    intro H h e
    subst H
    have hi : h = adjDec B := Subsingleton.elim _ _
    subst h
    exact orderB
  exact aux _ eq


/-- In any proposed 2-tree order the last corner of an induced square
would have two earlier neighbours that are not adjacent. -/
theorem square_excludes_twoTree [DecidableRel G] {x y z w : W}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hw : w ∈ X)
    (xz : x ≠ z) (yw : y ≠ w)
    (xy : G x y) (yz : G y z) (zw : G z w) (wx : G w x)
    (noXZ : ¬ G x z) (noYW : ¬ G y w) : ¬ TwoTree X G := by
  rintro ⟨n, f, _, _, allX, _, sym, irr, _, parents⟩
  obtain ⟨i, rfl⟩ := allX x hx
  obtain ⟨j, rfl⟩ := allX y hy
  obtain ⟨k, rfl⟩ := allX z hz
  obtain ⟨l, rfl⟩ := allX w hw
  have later (a b c : Fin n) (ab : G (f a) (f b)) (ac : G (f a) (f c))
      (ne : f b ≠ f c) (missing : ¬ G (f b) (f c)) : a < b ∨ a < c := by
    have e1 : a ≠ b := fun e => irr b (e ▸ ab)
    have e2 : a ≠ c := fun e => irr c (e ▸ ac)
    have e3 : b ≠ c := fun e => ne (congrArg f e)
    by_cases h : a < b ∨ a < c
    · exact h
    exact False.elim (missing ((parents a (by omega)).2 b c
      (by omega) (by omega) ab ac e3))
  have iLater := later i j l xy (sym _ _ wx) yw noYW
  have jLater := later j i k (sym _ _ xy) yz xz noXZ
  have kLater := later k j l (sym _ _ yz) zw yw noYW
  have lLater := later l i k wx (sym _ _ zw) xz noXZ
  omega

theorem matches_square [DecidableRel G] (m : Matches X G g) (a b c d : V)
    (sq : a ≠ c ∧ b ≠ d ∧ Adj g a b ∧ Adj g b c ∧ Adj g c d ∧ Adj g d a ∧
      ¬ Adj g a c ∧ ¬ Adj g b d) : ¬ TwoTree X G := by
  obtain ⟨p, _, allV, adj⟩ := m
  obtain ⟨x, hx, rfl⟩ := allV a
  obtain ⟨y, hy, rfl⟩ := allV b
  obtain ⟨z, hz, rfl⟩ := allV c
  obtain ⟨w, hw, rfl⟩ := allV d
  obtain ⟨xz, yw, xy, yz, zw, wx, a, b⟩ := sq
  exact square_excludes_twoTree hx hy hz hw (fun e => xz (congrArg p e))
    (fun e => yw (congrArg p e)) ((adj _ hx _ hy).mpr xy) ((adj _ hy _ hz).mpr yz)
    ((adj _ hz _ hw).mpr zw) ((adj _ hw _ hx).mpr wx)
    (mt (adj _ hx _ hz).mp a) (mt (adj _ hy _ hw).mp b)

theorem matchesA_not_twoTree [DecidableRel G] (m : Matches X G A) : ¬ TwoTree X G :=
  matches_square m 3 7 4 8 (by decide)

theorem matchesC_not_twoTree [DecidableRel G] (m : Matches X G C) : ¬ TwoTree X G :=
  matches_square m 4 7 5 8 (by decide)

/-- Within the three types, being a 2-tree singles out the Nine type. -/
theorem twoTree_iff_B [DecidableRel G]
    (m : Matches X G A ∨ Matches X G B ∨ Matches X G C) : TwoTree X G ↔ Matches X G B := by
  refine ⟨fun h => ?_, matchesB_twoTree⟩
  rcases m with a | b | c
  · exact (matchesA_not_twoTree a h).elim
  · exact b
  · exact (matchesC_not_twoTree c h).elim


theorem same_carrier_iso (mg : Matches X G g) (mh : Matches X G h) : Iso g h := by
  obtain ⟨p, pinj, psurj, pg⟩ := mg
  obtain ⟨q, qinj, qsurj, qh⟩ := mh
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice psurj
  have hpf : ∀ i, p (f i) = i := fun i => (hf i).2
  let t := fun i => q (f i)
  have bij : Function.Bijective t := by
    refine ⟨fun i j e => Function.LeftInverse.injective hpf (qinj (hf i).1 (hf j).1 e), ?_⟩
    intro i
    obtain ⟨x, hx, eq⟩ := qsurj i
    exact ⟨p x, (congrArg q (pinj (hf (p x)).1 hx (hpf (p x)))).trans eq⟩
  refine ⟨Equiv.ofBijective t bij, fun i j => ?_⟩
  have left := pg _ (hf i).1 _ (hf j).1
  rw [hpf, hpf] at left
  exact left.symm.trans (qh _ (hf i).1 _ (hf j).1)

theorem unique_match (m : Matches X G A ∨ Matches X G B ∨ Matches X G C) :
    ∃! g, (g = A ∨ g = B ∨ g = C) ∧ Matches X G g := by
  rcases m with a | b | c
  · refine ⟨A, ⟨Or.inl rfl, a⟩, ?_⟩
    rintro _ ⟨rfl | rfl | rfl, t⟩
    · rfl
    · exact (nonisoAB (same_carrier_iso a t)).elim
    · exact (nonisoAC (same_carrier_iso a t)).elim
  · refine ⟨B, ⟨Or.inr (Or.inl rfl), b⟩, ?_⟩
    rintro _ ⟨rfl | rfl | rfl, t⟩
    · exact (nonisoAB (same_carrier_iso t b)).elim
    · rfl
    · exact (nonisoBC (same_carrier_iso b t)).elim
  · refine ⟨C, ⟨Or.inr (Or.inr rfl), c⟩, ?_⟩
    rintro _ ⟨rfl | rfl | rfl, t⟩
    · exact (nonisoAC (same_carrier_iso t c)).elim
    · exact (nonisoBC (same_carrier_iso t c)).elim
    · rfl

theorem fifteen_edges [DecidableRel G] (m : Matches X G A ∨ Matches X G B ∨ Matches X G C) :
    edgeCount X G = 15 := by
  rcases m with a | b | c
  · exact (matches_edges a).trans edgesA
  · exact (matches_edges b).trans edgesB
  · exact (matches_edges c).trans edgesC

end SplitNine
