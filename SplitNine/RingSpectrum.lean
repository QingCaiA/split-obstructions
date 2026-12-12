import SplitNine.Negative
import SplitNine.Rings

/-!
# Exact two-sided cycle-length cutoffs for the ring family

A monochromatic central cycle is forced as soon as left triangles are
forbidden and the one-sided degree bound holds. Two witness partitions
let us choose the side of that cycle without creating shorter ones.
-/

namespace SplitNine.Rings
open Finset
variable {m k b : ℕ}

/-- A side that separates each centre from its p vertex can have no
cycle omitting a centre. The forest argument is applied to the cycle's
own vertex set. -/
theorem through_centres {S : Finset (Vertex m)}
    (sep : ∀ i, x i ∈ S → p i ∉ S) {n : ℕ} {a : ℕ → Vertex m}
    (cy : Circuit E S a n) (i : Fin m) : x i ∈ (range n).image a := by
  let T := (range n).image a
  have inside : T ⊆ S := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact (cy.2.2.2 _ (mem_range.mp hj)).1
  have diff (j) (hx : x j ∈ T) (hp : p j ∈ T) : False := sep j (inside hx) (inside hp)
  by_contra missing
  have free : ¬ HasCycle E T := forest symmetric (fun _ _ e => e) ⟨i, Or.inl missing⟩
    (fun j hx hp => (diff j hx hp).elim) (fun j hx hp => (diff j hx hp).elim)
  exact free ⟨n, a, cy.1, cy.2.1, cy.2.2.1, fun j hj =>
    ⟨mem_image_of_mem _ (mem_range.mpr hj), (cy.2.2.2 j hj).2⟩⟩

theorem long_of_separated {S : Finset (Vertex m)}
    (sep : ∀ i, x i ∈ S → p i ∉ S) (lt : k < m) : LongCycles E S k := by
  intro n a cy
  have sub : (univ : Finset (Fin m)) ⊆ (range n).image (Prod.snd ∘ a) := by
    intro i _
    obtain ⟨j, hj, e⟩ := mem_image.mp (through_centres sep cy i)
    exact mem_image.mpr ⟨j, hj, congrArg Prod.snd e⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_univ, Fintype.card_fin, card_range] at bound
  exact lt.trans_le bound

private theorem long_of_no_centres {S : Finset (Vertex m)} (hm : 3 ≤ m)
    (empty : ∀ i, x i ∉ S) (k : ℕ) : LongCycles E S k := by
  intro n a cy
  have sep (i) (hx : x i ∈ S) : p i ∉ S := (empty i hx).elim
  obtain ⟨j, hj, e⟩ := mem_image.mp (through_centres sep cy ⟨0, by omega⟩)
  exact (empty _ (e ▸ (cy.2.2.2 _ (mem_range.mp hj)).1)).elim

private theorem witness (L : Finset (Vertex m)) (hl : LongCycles E L k)
    (hr : LongCycles E (univ \ L) b) (allR : ∀ i, r i ∈ L)
    (together : ∀ i j, x i ∈ L → x j ∈ L) : Truncated univ (@E m) k b := by
  refine ⟨L, subset_univ _, hl, hr, ?_⟩
  intro z hz a ha d hd c hc ea ed ec
  have pair : ∃ u v, ∀ y, y ∉ L → E z y → y = u ∨ y = v := by
    obtain ⟨i, rfl | rfl | rfl⟩ := parts z
    · refine ⟨p (prv i), p i, ?_⟩
      intro y hy e
      rcases at_x.mp e with rfl | rfl | h | h | rfl
      · exact (hy (together _ _ hz)).elim
      · exact (hy (together _ _ hz)).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (hy (allR i)).elim
    · refine ⟨x i, x (nxt i), ?_⟩
      intro y hy e
      rcases at_p.mp e with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (hy (allR i)).elim
    · exact ⟨x i, p i, fun _ _ e => at_r.mp e⟩
  obtain ⟨u, v, hit⟩ := pair
  rcases hit a (mem_sdiff.mp ha).2 ea with rfl | rfl <;>
    rcases hit d (mem_sdiff.mp hd).2 ed with rfl | rfl <;>
    rcases hit c (mem_sdiff.mp hc).2 ec with rfl | rfl <;>
    simp only [true_or, or_true]

/-- The two length bounds meet at exactly the size of the central cycle. -/
theorem spectrum (hm : 3 ≤ m) (k b : ℕ) :
    Truncated univ (@E m) k b ↔ k < m ∨ b < m := by
  constructor
  · rintro ⟨L, _, hl, hr, cross⟩
    by_cases small : k < 3
    · exact Or.inl (small.trans_le hm)
    have noTri : ¬ ∃ a, Circuit E L a 3 := by
      rintro ⟨a, ha⟩
      exact small (hl 3 a ha)
    by_cases seed : ∃ i, x i ∈ L
    · have allX := orbit _ seed (force_next_of_triangles hm noTri cross)
      obtain ⟨a, cy⟩ := centre_circuit hm allX
      exact Or.inl (hl m a cy)
    · have allX (i) : x i ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ _, fun h => seed ⟨i,h⟩⟩
      obtain ⟨a, cy⟩ := centre_circuit hm allX
      exact Or.inr (hr m a cy)
  · rintro (left | right)
    · let L := univ.filter (fun v : Vertex m => v.1 ≠ 1)
      have hx (i : Fin m) : x i ∈ L := by simp [L, x]
      exact witness L (long_of_separated (fun i _ => by simp [L,p]) left)
        (long_of_no_centres hm (fun i h => (mem_sdiff.mp h).2 (hx i)) b)
        (by simp [L,r]) (fun _ j _ => hx j)
    · let L := univ.filter (fun v : Vertex m => v.1 ≠ 0)
      have hx (i : Fin m) : x i ∉ L := by simp [L, x]
      exact witness L (long_of_no_centres hm hx k)
        (long_of_separated (fun _ _ h => (mem_sdiff.mp h).2 (by simp [L,p])) right)
        (by simp [L,r]) (fun i _ hi => (hx i hi).elim)


/-- No fixed pair of finite cycle cutoffs recovers the full criterion,
even on simple graphs of degeneracy at most two. -/
theorem no_uniform_cutoff (k b : ℕ) :
    ∃ m, 3 ≤ m ∧ k < m ∧ b < m ∧
      (∀ u v : Vertex m, E u v → E v u) ∧ (∀ u : Vertex m, ¬ E u u) ∧
      DegTwo (@E m) univ ∧ Truncated univ (@E m) k b ∧ ¬ Split univ (@E m) := by
  let m := k + b + 3
  have hm : 3 ≤ m := by omega
  exact ⟨m, hm, by omega, by omega, symmetric, loopless hm, degeneracy _,
    (spectrum hm k b).mpr (Or.inl (by omega)), obstruction hm⟩

end SplitNine.Rings
