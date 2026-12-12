import SplitNine.Peeling
import SplitNine.Negative

/-! Soundness of generation up to relabelling. The invariant is subgraph
containment, so neither canonicity nor exact counts are required. -/
namespace SplitNine
open Finset
variable {W : Type*} {X : Finset W} {G : W → W → Prop} {g h k : ℕ}

theorem cycle_length {n : ℕ} {a : ℕ → W} (cy : Circuit G X a n) : n ≤ X.card := by
  rw [← card_range n]
  exact card_le_card_of_injOn a (fun i hi => (cy.2.2.2 i (mem_range.mp hi)).1) cy.2.2.1

theorem bounded_split [DecidableEq W] :
    Split X G ↔ Truncated X G X.card X.card := by
  refine ⟨fun h => split_truncated h _ _, ?_⟩
  rintro ⟨L,sub,left,right,cross⟩
  refine ⟨L,sub,?_,?_,cross⟩
  · rintro ⟨n,a,cy⟩
    exact (not_lt_of_ge ((cycle_length cy).trans (card_le_card sub))) (left n a cy)
  · rintro ⟨n,a,cy⟩
    exact (not_lt_of_ge ((cycle_length cy).trans (card_le_card sdiff_subset))) (right n a cy)

theorem split_pull [DecidableEq W] {U : Type*} [DecidableEq U] {Y : Finset U}
    {H : U → U → Prop} (f : W → U) (inj : Set.InjOn f ↑X) (mem : ∀ x ∈ X, f x ∈ Y)
    (pres : ∀ x ∈ X, ∀ y ∈ X, G x y → H (f x) (f y)) (s : Split Y H) : Split X G :=
  bounded_split.mpr (truncated_pull f inj mem pres (split_truncated s _ _))

def Fits (X : Finset W) (G : W → W → Prop) (k g : ℕ) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧ (∀ x ∈ X, (f x).val < k) ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → Adj g (f x) (f y)

theorem Fits.reindex {p : ℕ} (e : Fits X G k g) (hk : k ≤ 9)
    (ok : relabel k g h p = true) : Fits X G k h := by
  obtain ⟨f,inj,bound,pres⟩ := e
  simp only [relabel,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at ok
  let r (x : W) : V := ⟨digit p (f x).val % 9, Nat.mod_lt _ (by decide)⟩
  have val (x) (hx : x ∈ X) : (r x).val = digit p (f x).val :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ok _ (bound x hx)).1 hk)
  refine ⟨r,?_,fun x hx => (val x hx).trans_lt (ok _ (bound x hx)).1,?_⟩
  · intro x hx y hy eq
    have same := congrArg Fin.val eq
    rw [val x hx,val y hy] at same
    exact inj hx hy (Fin.ext (((ok _ (bound x hx)).2 _ (bound y hy)).1.resolve_right
      fun ne => ne same))
  · intro x hx y hy a
    unfold Adj
    rw [val x hx,val y hy]
    exact ((ok _ (bound x hx)).2 _ (bound y hy)).2.resolve_left
      (by have b := pres x hx y hy a; unfold Adj at b; simp [b])

theorem pair_mem {i j : ℕ} (a : i < j) (b : j < k) : (i,j) ∈ pairs k :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr b,List.mem_map.mpr ⟨i,List.mem_range.mpr a,rfl⟩⟩

theorem extend_fits [DecidableEq W] [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (lo : 2 ≤ k) (hi : k < 9)
    (x : W) (small : (X.filter (G x)).card ≤ 2)
    (e : Fits (X.erase x) G k g) :
    ∃ ij ∈ pairs k, Fits X G (k+1) (grow g k ij.1 ij.2) := by
  obtain ⟨f,inj,bound,pres⟩ := e
  let N := (X.filter (G x)).image (fun y => (f y).val)
  have sub : N ⊆ range k := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hy,t⟩ := mem_filter.mp hy
    exact mem_range.mpr (bound y (mem_erase.mpr ⟨fun q => loop x (q ▸ t),hy⟩))
  obtain ⟨M,hN,hM,sz⟩ := exists_subsuperset_card_eq sub
    (card_image_le.trans small) (by simpa using lo : 2 ≤ (range k).card)
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp sz
  have sorted : ∃ i j, i < j ∧ j < k ∧ N ⊆ {i,j} := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨a,b,lt,mem_range.mp (hM (by simp)),hN⟩
    · exact ⟨b,a,lt,mem_range.mp (hM (by simp)),by rwa [pair_comm]⟩
  obtain ⟨i,j,lt,hj,cover⟩ := sorted
  have parents (y) (hy : y ∈ X) (t : G x y) : (f y).val = i ∨ (f y).val = j := by
    have inN : (f y).val ∈ N := mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,t⟩,rfl⟩
    simpa using cover inN
  let r := fun y => if y=x then (⟨k,hi⟩ : V) else f y
  have old (y) (hy : y ∈ X) (ne : y ≠ x) := bound y (mem_erase.mpr ⟨ne,hy⟩)
  refine ⟨(i,j),pair_mem lt hj,r,?_,?_,?_⟩
  · intro y hy z hz q
    change y ∈ X at hy
    change z ∈ X at hz
    by_cases e : y = x <;> by_cases d : z = x
    · exact e.trans d.symm
    · have u := old z hz d
      simp [r,e,d,Fin.ext_iff] at q
      omega
    · have u := old y hy e
      simp [r,e,d,Fin.ext_iff] at q
      omega
    · exact inj (mem_erase.mpr ⟨e,hy⟩) (mem_erase.mpr ⟨d,hz⟩) (by simpa [r,e,d] using q)
  · intro y hy
    by_cases e : y=x
    · simp [r,e]
    · simpa [r,e] using Nat.lt_succ_of_lt (old y hy e)
  · intro y hy z hz t
    change Adj (grow g k i j) (r y) (r z)
    by_cases e : y = x
    · subst y
      have d : z ≠ x := fun q => loop x (q ▸ t)
      rcases parents z hz t with T|T <;>
        simp [Adj,grow,edge,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,r,d,T]
    by_cases d : z = x
    · subst z
      rcases parents y hy (sym _ _ t) with T|T <;>
        simp [Adj,grow,edge,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,r,e,T]
    have u := pres y (mem_erase.mpr ⟨e,hy⟩) z (mem_erase.mpr ⟨d,hz⟩) t
    unfold Adj at u
    simp [Adj,grow,Nat.testBit_or,r,e,d,u]


theorem link_sound {hs : List ℕ} {ij : ℕ × ℕ} {c : ℕ}
    (hk : k < 9) (e : Fits X G (k+1) (grow g k ij.1 ij.2))
    (ok : link k hs g ij c = true) : ∃ h ∈ hs, Fits X G (k+1) h := by
  unfold link at ok
  dsimp only at ok
  split at ok
  next ht =>
    refine ⟨_, List.getElem_mem ht, ?_⟩
    simp only [Bool.or_eq_true] at ok
    rcases ok with a | b
    · rwa [← eq_of_beq a]
    · exact e.reindex hk b
  · contradiction

variable [DecidableEq W] [DecidableRel G]

def Covers (G : W → W → Prop) [DecidableRel G] (k : ℕ) (gs : List ℕ) : Prop :=
  ∀ X, X.card ≤ k → DegTwo G X → ∃ g ∈ gs, Fits X G k g

theorem start (loop : ∀ x, ¬ G x x) : Covers G 2 [514] := by
  intro X size _
  refine ⟨514,by simp,?_⟩
  rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  have small : (X.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  let f : W → V := fun y => if y=x then 0 else 1
  have inj : Set.InjOn f ↑X := by
    intro y hy z hz q
    by_cases e : y = x <;> by_cases d : z = x
    · exact e.trans d.symm
    · simp [f,e,d] at q
    · simp [f,e,d] at q
    · exact card_le_one_iff.mp small (mem_erase.mpr ⟨e,hy⟩) (mem_erase.mpr ⟨d,hz⟩)
  refine ⟨f,inj,?_,?_⟩
  · intro y _
    unfold f
    split <;> decide
  · intro y hy z hz t
    have ne : f y ≠ f z := fun q => loop y ((inj hy hz q).symm ▸ t)
    unfold f at *
    split_ifs at * <;> first | contradiction | decide

theorem advance (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (lo : 2 ≤ k) (hi : k < 9) {gs : List ℕ} (prev : Covers G k gs)
    (size : X.card ≤ k+1) (dg : DegTwo G X) (ne : X.Nonempty) :
    ∃ g ∈ gs, ∃ ij ∈ pairs k, Fits X G (k+1) (grow g k ij.1 ij.2) := by
  obtain ⟨x,hx,deg⟩ := dg X Subset.rfl ne
  obtain ⟨g,hg,e⟩ := prev (X.erase x) (by rw [card_erase_of_mem hx]; omega)
    (fun T sub => dg T (sub.trans (erase_subset _ _)))
  exact ⟨g,hg,extend_fits sym loop lo hi x deg e⟩

theorem advance_layer (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (lo : 2 ≤ k) (hi : k < 9) {gs hs : List ℕ} {cs : List (List ℕ)}
    (next : layer k hs gs cs = true) (h0 : hs ≠ []) (prev : Covers G k gs) :
    Covers G (k+1) hs := by
  intro X size dg
  rcases X.eq_empty_or_nonempty with rfl|ne
  · cases hs with
    | nil => contradiction
    | cons h t => exact ⟨h,by simp,fun _ => 0, by simp, by simp, by simp⟩
  obtain ⟨g,hg,ij,hm,e⟩ := advance sym loop lo hi prev size dg ne
  obtain ⟨ds,hd⟩ := aligned_sound next g hg
  obtain ⟨c,hc⟩ := aligned_sound hd ij hm
  exact link_sound hi e hc

omit [DecidableRel G] in
theorem terminal_sound {c : ℕ} (sym : ∀ x y, G x y → G y x)
    (e : Fits X G 9 g) (ok : terminal g c = true) :
    Split X G ∨ Fits X G 9 A ∨ Fits X G 9 B ∨ Fits X G 9 C := by
  unfold terminal at ok
  split at ok
  · have a := e.reindex (by decide) ok

    split_ifs at a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr a))
  · obtain ⟨f,inj,_,pres⟩ := e
    exact Or.inl (split_pull f inj (fun _ _ => mem_univ _)
      (fun x hx y hy t => ⟨pres x hx y hy t,pres y hy x hx (sym _ _ t)⟩) (positive_sound ok))

theorem finish (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    {gs : List ℕ} (prev : Covers G 8 gs) (done : Ready gs)
    (size : X.card ≤ 9) (dg : DegTwo G X) :
    Split X G ∨ Fits X G 9 A ∨ Fits X G 9 B ∨ Fits X G 9 C := by
  rcases X.eq_empty_or_nonempty with rfl|ne
  · left
    have free : ¬ HasCycle G ∅ := by
      rintro ⟨n,a,h⟩
      exact not_mem_empty _ (h.2.2.2 0 (by have := h.1; omega)).1
    exact ⟨∅,Subset.rfl,free,by simpa using free,by simp⟩
  obtain ⟨g,hg,ij,hm,e⟩ := advance sym loop (by decide : 2 ≤ 8) (by decide) prev size dg ne
  obtain ⟨cs,hc⟩ := done g hg
  have good : aligned (fun p c => terminal (grow g 8 p.1 p.2) c) (pairs 8) cs = true := hc
  obtain ⟨c,ok⟩ := aligned_sound good ij hm
  exact terminal_sound sym e ok

end SplitNine
