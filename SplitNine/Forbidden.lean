import SplitNine.Cover
import SplitNine.Rings

/-! There is no finite forbidden-pattern characterization even in the
ambient class of simple 2-degenerate graphs. Each pattern may independently
use induced or ordinary subgraph containment. -/
namespace SplitNine
open Finset

namespace Rings
theorem proper {m : ℕ} (hm : 3 ≤ m) {Y : Finset (Vertex m)}
    (small : Y.card < 3*m) : Split Y E := by
  have missing : ∃ i : Vertex m, i ∉ Y := by
    by_contra no
    have sub : (univ : Finset (Vertex m)) ⊆ Y :=
      fun i _ => Classical.byContradiction fun h => no ⟨i,h⟩
    exact (not_le.mpr small) ((size m).ge.trans (card_le_card sub))
  obtain ⟨v,hv⟩ := missing
  have nbr : ∃ w, E v w := by
    obtain ⟨i,rfl|rfl|rfl⟩ := parts v
    · exact ⟨x (nxt i),at_x.mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨x i,at_p.mpr (Or.inl rfl)⟩
    · exact ⟨x i,at_r.mpr (Or.inl rfl)⟩
  obtain ⟨w,e⟩ := nbr
  let H := fun a b => E a b ∧ a ∈ Y ∧ b ∈ Y
  have ok : Split univ H :=
    edge_minimal hm (fun _ _ h => ⟨symmetric _ _ h.1,h.2.2,h.2.1⟩)
      (fun _ _ h => h.1) ⟨v,w,e,fun h => hv h.2.1⟩
  exact split_pull id (fun _ _ _ _ h => h) (fun _ _ => mem_univ _)
    (fun _ ha _ hb t => ⟨t,ha,hb⟩) ok
end Rings

abbrev Pattern := Σ n : ℕ, Bool × (Fin n → Fin n → Prop)

def Occurs {W : Type*} (P : Pattern) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : Fin P.1 → W, Function.Injective f ∧ (∀ i, f i ∈ X) ∧
    (∀ i j, P.2.2 i j → G (f i) (f j)) ∧
    (P.2.1 = true → ∀ i j, G (f i) (f j) → P.2.2 i j)

def Characterizes (ps : List Pattern) : Prop :=
  ∀ (W : Type) [DecidableEq W] (X : Finset W) (G : W → W → Prop) [DecidableRel G],
    (∀ a b, G a b → G b a) → (∀ a, ¬ G a a) → DegTwo G X →
      (¬ Split X G ↔ ∃ P ∈ ps, Occurs P X G)

private theorem bound_list (ps : List Pattern) : ∃ n, ∀ P ∈ ps, P.1 ≤ n := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨n,b⟩ := ih
    refine ⟨p.1+n,fun q h => ?_⟩
    rcases List.mem_cons.mp h with rfl|a
    · omega
    · have := b q a; omega

open Rings in
theorem no_finite_list (ps : List Pattern) : ¬ Characterizes ps := by
  intro works
  obtain ⟨n,b⟩ := bound_list ps
  let m := n+3
  have hm : 3 ≤ m := by omega
  obtain ⟨P,hP,f,inj,_,edges,back⟩ :=
    (works _ univ (@E m) symmetric (loopless hm) (degeneracy m)).mp (obstruction hm)
  let Y := univ.image f
  have small : Y.card < 3*m := by
    have le : Y.card ≤ P.1 := card_image_le.trans (by simp)
    have := b _ hP
    omega
  have dg : DegTwo E Y := fun T _ => degeneracy m T (subset_univ _)
  exact (works _ Y E symmetric (loopless hm) dg).mpr
    ⟨P,hP,f,inj,fun _ => mem_image_of_mem _ (mem_univ _),edges,back⟩ (proper hm small)

end SplitNine
