import SplitNine.Base

/-!
A two-parameter refinement. Bound the lengths of the cycles forbidden on
each side, and retain the original one-sided crossing constraint. In each
case just triangles on the right suffice for the negative implication.

In the decision proofs, fxyzt excludes a left x with right neighbours y,z,t.
The l and r labels exclude the indicated cycles in the left and right parts.
Every leaf is a direct application of a verified clause.
-/

namespace SplitNine
open Finset
variable {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}

def LongCycles (G : W → W → Prop) (X : Finset W) (k : ℕ) : Prop :=
  ∀ n a, Circuit G X a n → k < n

def TruncatedAt (X : Finset W) (G : W → W → Prop) (k m : ℕ) (L : Finset W) : Prop :=
  L ⊆ X ∧ LongCycles G L k ∧ LongCycles G (X \ L) m ∧
    ∀ x ∈ L, ∀ a ∈ X \ L, ∀ b ∈ X \ L, ∀ c ∈ X \ L,
      G x a → G x b → G x c → a = b ∨ a = c ∨ b = c

def Truncated (X : Finset W) (G : W → W → Prop) (k m : ℕ) : Prop :=
  ∃ L, TruncatedAt X G k m L

theorem split_truncated (h : Split X G) (k m : ℕ) : Truncated X G k m := by
  obtain ⟨L,sub,left,right,cross⟩ := h
  exact ⟨L,sub,fun n a c => (left ⟨n,a,c⟩).elim,fun n a c => (right ⟨n,a,c⟩).elim,cross⟩

theorem truncated_mono {k m j n : ℕ} (h : Truncated X G k m)
    (jk : j ≤ k) (nm : n ≤ m) : Truncated X G j n := by
  obtain ⟨L,sub,left,right,cross⟩ := h
  exact ⟨L,sub,fun t a c => lt_of_le_of_lt jk (left t a c),
    fun t a c => lt_of_le_of_lt nm (right t a c),cross⟩

theorem truncated_right_small (X : Finset W) (G : W → W → Prop) (k : ℕ)
    {m : ℕ} (hm : m < 3) : Truncated X G k m := by
  refine ⟨∅,empty_subset X,?_,fun _ _ c => lt_of_lt_of_le hm c.1,?_⟩
  · intro n a c
    exact (not_mem_empty _ ((c.2.2.2 0 (by have := c.1; omega)).1)).elim
  · intro x hx
    exact (not_mem_empty _ hx).elim

omit [DecidableEq W] in
private theorem longCycles_pull {U : Type*} {Y : Finset U} {H : U → U → Prop}
    (f : W → U) (inj : Set.InjOn f ↑X) (mem : ∀ x ∈ X, f x ∈ Y)
    (edge : ∀ x ∈ X, ∀ y ∈ X, G x y → H (f x) (f y))
    {k : ℕ} (h : LongCycles H Y k) : LongCycles G X k := by
  intro n a c
  obtain ⟨len,close,injA,steps⟩ := c
  refine h n (f ∘ a) ⟨len, congrArg f close, ?_, ?_⟩
  · intro i hi j hj eq
    exact injA hi hj (inj (steps i (mem_range.mp hi)).1 (steps j (mem_range.mp hj)).1 eq)
  · intro i hi
    obtain ⟨hx,e⟩ := steps i hi
    have hy : a (i+1) ∈ X := by
      by_cases last : i+1 = n
      · rw [last,close]
        exact (steps 0 (by omega)).1
      · exact (steps _ (by omega : i+1 < n)).1
    exact ⟨mem _ hx, edge _ hx _ hy e⟩

theorem truncated_pull {U : Type*} [DecidableEq U] {Y : Finset U} {H : U → U → Prop}
    (f : W → U) (inj : Set.InjOn f ↑X) (mem : ∀ x ∈ X, f x ∈ Y)
    (edge : ∀ x ∈ X, ∀ y ∈ X, G x y → H (f x) (f y))
    {k m : ℕ} (h : Truncated Y H k m) : Truncated X G k m := by
  obtain ⟨L,_,hl,hr,cross⟩ := h
  let T := X.filter fun x => f x ∈ L
  have left : T ⊆ X := filter_subset _ _
  have right : X \ T ⊆ X := sdiff_subset
  have mapL (x) (hx : x ∈ T) : f x ∈ L := (mem_filter.mp hx).2
  have mapR (x) (hx : x ∈ X \ T) : f x ∈ Y \ L :=
    mem_sdiff.mpr ⟨mem x (right hx), fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨right hx,he⟩)⟩
  refine ⟨T,left,?_,?_,?_⟩
  · exact longCycles_pull f (fun _ hx _ hy => inj (left hx) (left hy)) mapL
      (fun x hx y hy => edge x (left hx) y (left hy)) hl
  · exact longCycles_pull f (fun _ hx _ hy => inj (right hx) (right hy)) mapR
      (fun x hx y hy => edge x (right hx) y (right hy)) hr
  · intro x hx a ha b hb c hc ea eb ec
    have e := edge x (left hx)
    rcases cross _ (mapL x hx) _ (mapR a ha) _ (mapR b hb) _ (mapR c hc)
        (e _ (right ha) ea) (e _ (right hb) eb) (e _ (right hc) ec) with ab | ac | bc
    · exact Or.inl (inj (right ha) (right hb) ab)
    · exact Or.inr (Or.inl (inj (right ha) (right hc) ac))
    · exact Or.inr (Or.inr (inj (right hb) (right hc) bc))

theorem matches_truncated {g : ℕ} (e : Matches X G g) (k m : ℕ) :
    Truncated X G k m ↔ Truncated univ (Adj g) k m := by
  obtain ⟨f,inj,surj,edge⟩ := e
  constructor
  · choose p hp he using surj
    refine truncated_pull p ?_ (fun x _ => hp x) ?_
    · intro x _ y _ eq
      exact (he x).symm.trans ((congrArg f eq).trans (he y))
    · intro x _ y _ h
      apply (edge _ (hp x) _ (hp y)).mpr
      rwa [he,he]
  · exact truncated_pull f inj (fun _ _ => mem_univ _) (fun x hx y hy => (edge x hx y hy).mp)

private noncomputable def atStep (w : List V) (i : ℕ) : V := w[i]?.getD (w[0]?.getD 0)

private def SimpleCycle (g : ℕ) (w : List V) : Prop :=
  3 ≤ w.length ∧ atStep w w.length = atStep w 0 ∧
  (∀ i j : Fin w.length, atStep w i = atStep w j → i.val = j.val) ∧
  ∀ i : Fin w.length, Adj g (atStep w i) (atStep w (i.val + 1))

private noncomputable instance cycleDec (g : ℕ) (w : List V) : Decidable (SimpleCycle g w) := by
  unfold SimpleCycle
  infer_instance

private theorem noMono {g : ℕ} {X : Finset V} {k : ℕ} (h : LongCycles (Adj g) X k)
    (w : List V) (proof : SimpleCycle g w) (small : w.length ≤ k) : ¬ ∀ x ∈ w, x ∈ X := by
  intro mono
  obtain ⟨len,close,inj,steps⟩ := proof
  apply (not_lt_of_ge small)
  apply h w.length (atStep w)
  refine ⟨len, close, ?_, ?_⟩
  · intro i hi j hj
    exact inj ⟨i, mem_range.mp hi⟩ ⟨j, mem_range.mp hj⟩
  · intro i hi
    refine ⟨mono _ ?_, steps ⟨i,hi⟩⟩
    simpa only [atStep, List.getElem?_eq_getElem hi, Option.getD_some] using
      (List.getElem_mem hi : w[i] ∈ w)

private theorem forbiddenStar {g : ℕ} {L : Finset V} {k m : ℕ}
    (h : TruncatedAt univ (Adj g) k m L) (x a b c : V)
    (proof : Adj g x a ∧ Adj g x b ∧ Adj g x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ¬ (x ∈ L ∧ a ∉ L ∧ b ∉ L ∧ c ∉ L) := by
  rintro ⟨hx,ha,hb,hc⟩
  obtain ⟨ea,eb,ec,ab,ac,bc⟩ := proof
  have right {i : V} (hi : i ∉ L) : i ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ i,hi⟩
  exact bc (((h.2.2.2 x hx a (right ha) b (right hb) c (right hc) ea eb ec).resolve_left ab).resolve_left ac)

private theorem failsA : ¬ Truncated univ (Adj A) 4 3 := by
  rintro ⟨L,h⟩
  have f0123 := forbiddenStar h 0 1 2 3 (by decide)
  have f0124 := forbiddenStar h 0 1 2 4 (by decide)
  have f0135 := forbiddenStar h 0 1 3 5 (by decide)
  have f0145 := forbiddenStar h 0 1 4 5 (by decide)
  have f0234 := forbiddenStar h 0 2 3 4 (by decide)
  have f0345 := forbiddenStar h 0 3 4 5 (by decide)
  have f1023 := forbiddenStar h 1 0 2 3 (by decide)
  have f1024 := forbiddenStar h 1 0 2 4 (by decide)
  have f1036 := forbiddenStar h 1 0 3 6 (by decide)
  have f1046 := forbiddenStar h 1 0 4 6 (by decide)
  have f3017 := forbiddenStar h 3 0 1 7 (by decide)
  have f3018 := forbiddenStar h 3 0 1 8 (by decide)
  have f3078 := forbiddenStar h 3 0 7 8 (by decide)
  have f3178 := forbiddenStar h 3 1 7 8 (by decide)
  have l013 := noMono h.2.1 [0,1,3] (by decide) (by decide)
  have r013 := noMono h.2.2.1 [0,1,3] (by decide) (by decide)
  have l014 := noMono h.2.1 [0,1,4] (by decide) (by decide)
  have r014 := noMono h.2.2.1 [0,1,4] (by decide) (by decide)
  have l025 := noMono h.2.1 [0,2,5] (by decide) (by decide)
  have l126 := noMono h.2.1 [1,2,6] (by decide) (by decide)
  have l0374 := noMono h.2.1 [0,3,7,4] (by decide) (by decide)
  have l0384 := noMono h.2.1 [0,3,8,4] (by decide) (by decide)
  have l1374 := noMono h.2.1 [1,3,7,4] (by decide) (by decide)
  have l1384 := noMono h.2.1 [1,3,8,4] (by decide) (by decide)
  have l3748 := noMono h.2.1 [3,7,4,8] (by decide) (by decide)

  clear h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true,
    mem_sdiff, mem_univ, true_and] at *
  by_cases h0 : 0 ∈ L
  · by_cases h1 : 1 ∈ L
    · by_cases h3 : 3 ∈ L
      · exact l013 ⟨h0,h1,h3⟩
      · by_cases h4 : 4 ∈ L
        · exact l014 ⟨h0,h1,h4⟩
        · by_cases h2 : 2 ∈ L
          · by_cases h5 : 5 ∈ L
            · exact l025 ⟨h0,h2,h5⟩
            · exact f0345 ⟨h0,h3,h4,h5⟩
          · exact f0234 ⟨h0,h2,h3,h4⟩
    · by_cases h3 : 3 ∈ L
      · by_cases h4 : 4 ∈ L
        · by_cases h7 : 7 ∈ L
          · exact l0374 ⟨h0,h3,h7,h4⟩
          · by_cases h8 : 8 ∈ L
            · exact l0384 ⟨h0,h3,h8,h4⟩
            · exact f3178 ⟨h3,h1,h7,h8⟩
        · by_cases h2 : 2 ∈ L
          · by_cases h5 : 5 ∈ L
            · exact l025 ⟨h0,h2,h5⟩
            · exact f0145 ⟨h0,h1,h4,h5⟩
          · exact f0124 ⟨h0,h1,h2,h4⟩
      · by_cases h2 : 2 ∈ L
        · by_cases h5 : 5 ∈ L
          · exact l025 ⟨h0,h2,h5⟩
          · exact f0135 ⟨h0,h1,h3,h5⟩
        · exact f0123 ⟨h0,h1,h2,h3⟩
  · by_cases h1 : 1 ∈ L
    · by_cases h3 : 3 ∈ L
      · by_cases h4 : 4 ∈ L
        · by_cases h7 : 7 ∈ L
          · exact l1374 ⟨h1,h3,h7,h4⟩
          · by_cases h8 : 8 ∈ L
            · exact l1384 ⟨h1,h3,h8,h4⟩
            · exact f3078 ⟨h3,h0,h7,h8⟩
        · by_cases h2 : 2 ∈ L
          · by_cases h6 : 6 ∈ L
            · exact l126 ⟨h1,h2,h6⟩
            · exact f1046 ⟨h1,h0,h4,h6⟩
          · exact f1024 ⟨h1,h0,h2,h4⟩
      · by_cases h2 : 2 ∈ L
        · by_cases h6 : 6 ∈ L
          · exact l126 ⟨h1,h2,h6⟩
          · exact f1036 ⟨h1,h0,h3,h6⟩
        · exact f1023 ⟨h1,h0,h2,h3⟩
    · by_cases h3 : 3 ∈ L
      · by_cases h4 : 4 ∈ L
        · by_cases h7 : 7 ∈ L
          · by_cases h8 : 8 ∈ L
            · exact l3748 ⟨h3,h7,h4,h8⟩
            · exact f3018 ⟨h3,h0,h1,h8⟩
          · exact f3017 ⟨h3,h0,h1,h7⟩
        · exact r014 ⟨h0,h1,h4⟩
      · exact r013 ⟨h0,h1,h3⟩

private theorem failsB : ¬ Truncated univ (Adj B) 3 3 := by
  rintro ⟨L,h⟩
  have f0123 := forbiddenStar h 0 1 2 3 (by decide)
  have f0126 := forbiddenStar h 0 1 2 6 (by decide)
  have f0135 := forbiddenStar h 0 1 3 5 (by decide)
  have f0156 := forbiddenStar h 0 1 5 6 (by decide)
  have f1024 := forbiddenStar h 1 0 2 4 (by decide)
  have f1027 := forbiddenStar h 1 0 2 7 (by decide)
  have f1234 := forbiddenStar h 1 2 3 4 (by decide)
  have f1237 := forbiddenStar h 1 2 3 7 (by decide)
  have f2015 := forbiddenStar h 2 0 1 5 (by decide)
  have f2018 := forbiddenStar h 2 0 1 8 (by decide)
  have f2045 := forbiddenStar h 2 0 4 5 (by decide)
  have f2048 := forbiddenStar h 2 0 4 8 (by decide)
  have l012 := noMono h.2.1 [0,1,2] (by decide) (by decide)
  have r012 := noMono h.2.2.1 [0,1,2] (by decide) (by decide)
  have l013 := noMono h.2.1 [0,1,3] (by decide) (by decide)
  have l025 := noMono h.2.1 [0,2,5] (by decide) (by decide)
  have l036 := noMono h.2.1 [0,3,6] (by decide) (by decide)
  have l124 := noMono h.2.1 [1,2,4] (by decide) (by decide)
  have l147 := noMono h.2.1 [1,4,7] (by decide) (by decide)
  have l258 := noMono h.2.1 [2,5,8] (by decide) (by decide)

  clear h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true,
    mem_sdiff, mem_univ, true_and] at *
  by_cases h0 : 0 ∈ L
  · by_cases h1 : 1 ∈ L
    · by_cases h2 : 2 ∈ L
      · exact l012 ⟨h0,h1,h2⟩
      · by_cases h3 : 3 ∈ L
        · exact l013 ⟨h0,h1,h3⟩
        · by_cases h4 : 4 ∈ L
          · by_cases h7 : 7 ∈ L
            · exact l147 ⟨h1,h4,h7⟩
            · exact f1237 ⟨h1,h2,h3,h7⟩
          · exact f1234 ⟨h1,h2,h3,h4⟩
    · by_cases h2 : 2 ∈ L
      · by_cases h5 : 5 ∈ L
        · exact l025 ⟨h0,h2,h5⟩
        · by_cases h3 : 3 ∈ L
          · by_cases h6 : 6 ∈ L
            · exact l036 ⟨h0,h3,h6⟩
            · exact f0156 ⟨h0,h1,h5,h6⟩
          · exact f0135 ⟨h0,h1,h3,h5⟩
      · by_cases h3 : 3 ∈ L
        · by_cases h6 : 6 ∈ L
          · exact l036 ⟨h0,h3,h6⟩
          · exact f0126 ⟨h0,h1,h2,h6⟩
        · exact f0123 ⟨h0,h1,h2,h3⟩
  · by_cases h1 : 1 ∈ L
    · by_cases h2 : 2 ∈ L
      · by_cases h4 : 4 ∈ L
        · exact l124 ⟨h1,h2,h4⟩
        · by_cases h5 : 5 ∈ L
          · by_cases h8 : 8 ∈ L
            · exact l258 ⟨h2,h5,h8⟩
            · exact f2048 ⟨h2,h0,h4,h8⟩
          · exact f2045 ⟨h2,h0,h4,h5⟩
      · by_cases h4 : 4 ∈ L
        · by_cases h7 : 7 ∈ L
          · exact l147 ⟨h1,h4,h7⟩
          · exact f1027 ⟨h1,h0,h2,h7⟩
        · exact f1024 ⟨h1,h0,h2,h4⟩
    · by_cases h2 : 2 ∈ L
      · by_cases h5 : 5 ∈ L
        · by_cases h8 : 8 ∈ L
          · exact l258 ⟨h2,h5,h8⟩
          · exact f2018 ⟨h2,h0,h1,h8⟩
        · exact f2015 ⟨h2,h0,h1,h5⟩
      · exact r012 ⟨h0,h1,h2⟩

private theorem failsC : ¬ Truncated univ (Adj C) 5 3 := by
  rintro ⟨L,h⟩
  have f0124 := forbiddenStar h 0 1 2 4 (by decide)
  have f0134 := forbiddenStar h 0 1 3 4 (by decide)
  have f0234 := forbiddenStar h 0 2 3 4 (by decide)
  have f1025 := forbiddenStar h 1 0 2 5 (by decide)
  have f1035 := forbiddenStar h 1 0 3 5 (by decide)
  have f1235 := forbiddenStar h 1 2 3 5 (by decide)
  have f2014 := forbiddenStar h 2 0 1 4 (by decide)
  have f2015 := forbiddenStar h 2 0 1 5 (by decide)
  have f2056 := forbiddenStar h 2 0 5 6 (by decide)
  have f2146 := forbiddenStar h 2 1 4 6 (by decide)
  have f4027 := forbiddenStar h 4 0 2 7 (by decide)
  have f4028 := forbiddenStar h 4 0 2 8 (by decide)
  have f4078 := forbiddenStar h 4 0 7 8 (by decide)
  have f4278 := forbiddenStar h 4 2 7 8 (by decide)
  have f5127 := forbiddenStar h 5 1 2 7 (by decide)
  have f5128 := forbiddenStar h 5 1 2 8 (by decide)
  have l012 := noMono h.2.1 [0,1,2] (by decide) (by decide)
  have l013 := noMono h.2.1 [0,1,3] (by decide) (by decide)
  have l024 := noMono h.2.1 [0,2,4] (by decide) (by decide)
  have r024 := noMono h.2.2.1 [0,2,4] (by decide) (by decide)
  have l125 := noMono h.2.1 [1,2,5] (by decide) (by decide)
  have r125 := noMono h.2.2.1 [1,2,5] (by decide) (by decide)
  have l0263 := noMono h.2.1 [0,2,6,3] (by decide) (by decide)
  have l1263 := noMono h.2.1 [1,2,6,3] (by decide) (by decide)
  have l2475 := noMono h.2.1 [2,4,7,5] (by decide) (by decide)
  have l2485 := noMono h.2.1 [2,4,8,5] (by decide) (by decide)
  have l4758 := noMono h.2.1 [4,7,5,8] (by decide) (by decide)
  have l01574 := noMono h.2.1 [0,1,5,7,4] (by decide) (by decide)
  have l01584 := noMono h.2.1 [0,1,5,8,4] (by decide) (by decide)

  clear h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true,
    mem_sdiff, mem_univ, true_and] at *
  by_cases h2 : 2 ∈ L
  · by_cases h0 : 0 ∈ L
    · by_cases h1 : 1 ∈ L
      · exact l012 ⟨h0,h1,h2⟩
      · by_cases h4 : 4 ∈ L
        · exact l024 ⟨h0,h2,h4⟩
        · by_cases h3 : 3 ∈ L
          · by_cases h6 : 6 ∈ L
            · exact l0263 ⟨h0,h2,h6,h3⟩
            · exact f2146 ⟨h2,h1,h4,h6⟩
          · exact f0134 ⟨h0,h1,h3,h4⟩
    · by_cases h1 : 1 ∈ L
      · by_cases h5 : 5 ∈ L
        · exact l125 ⟨h1,h2,h5⟩
        · by_cases h3 : 3 ∈ L
          · by_cases h6 : 6 ∈ L
            · exact l1263 ⟨h1,h2,h6,h3⟩
            · exact f2056 ⟨h2,h0,h5,h6⟩
          · exact f1035 ⟨h1,h0,h3,h5⟩
      · by_cases h4 : 4 ∈ L
        · by_cases h5 : 5 ∈ L
          · by_cases h7 : 7 ∈ L
            · exact l2475 ⟨h2,h4,h7,h5⟩
            · by_cases h8 : 8 ∈ L
              · exact l2485 ⟨h2,h4,h8,h5⟩
              · exact f4078 ⟨h4,h0,h7,h8⟩
          · exact f2015 ⟨h2,h0,h1,h5⟩
        · exact f2014 ⟨h2,h0,h1,h4⟩
  · by_cases h4 : 4 ∈ L
    · by_cases h5 : 5 ∈ L
      · by_cases h7 : 7 ∈ L
        · by_cases h8 : 8 ∈ L
          · exact l4758 ⟨h4,h7,h5,h8⟩
          · by_cases h0 : 0 ∈ L
            · by_cases h1 : 1 ∈ L
              · exact l01574 ⟨h0,h1,h5,h7,h4⟩
              · exact f5128 ⟨h5,h1,h2,h8⟩
            · exact f4028 ⟨h4,h0,h2,h8⟩
        · by_cases h0 : 0 ∈ L
          · by_cases h1 : 1 ∈ L
            · by_cases h8 : 8 ∈ L
              · exact l01584 ⟨h0,h1,h5,h8,h4⟩
              · exact f4278 ⟨h4,h2,h7,h8⟩
            · exact f5127 ⟨h5,h1,h2,h7⟩
          · exact f4027 ⟨h4,h0,h2,h7⟩
      · by_cases h1 : 1 ∈ L
        · by_cases h0 : 0 ∈ L
          · by_cases h3 : 3 ∈ L
            · exact l013 ⟨h0,h1,h3⟩
            · exact f1235 ⟨h1,h2,h3,h5⟩
          · exact f1025 ⟨h1,h0,h2,h5⟩
        · exact r125 ⟨h1,h2,h5⟩
    · by_cases h0 : 0 ∈ L
      · by_cases h1 : 1 ∈ L
        · by_cases h3 : 3 ∈ L
          · exact l013 ⟨h0,h1,h3⟩
          · exact f0234 ⟨h0,h2,h3,h4⟩
        · exact f0124 ⟨h0,h1,h2,h4⟩
      · exact r024 ⟨h0,h2,h4⟩

private theorem posWitness {g k : ℕ} (L : Finset V) (hl : LongCycles (Adj g) L k)
    (hr : ∀ x ∈ univ \ L, ∀ y ∈ univ \ L, ¬ Adj g x y)
    (hx : ∀ x ∈ L, ∀ a ∈ univ \ L, ∀ b ∈ univ \ L, ∀ c ∈ univ \ L,
      Adj g x a → Adj g x b → Adj g x c → a = b ∨ a = c ∨ b = c)
    (m : ℕ) : Truncated univ (Adj g) k m := by
  refine ⟨L, subset_univ L, hl, ?_, hx⟩
  intro n a c
  have len := c.1
  have f := c.2.2.2
  have e := f 0 (by omega)
  exact (hr _ e.1 _ (f 1 (by omega)).1 e.2).elim

private theorem noThree {g : ℕ} {L : Finset V}
    (h : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, Adj g x y → Adj g y z → ¬ Adj g z x) :
    LongCycles (Adj g) L 3 := by
  intro n a c
  have len := c.1
  by_contra hn
  obtain rfl : n = 3 := by omega
  have f := c.2.2.2
  obtain ⟨hx,xy⟩ := f 0 (by decide)
  obtain ⟨hy,yz⟩ := f 1 (by decide)
  obtain ⟨hz,zx⟩ := f 2 (by decide)
  change Adj g (a 2) (a 3) at zx
  rw [c.2.1] at zx
  exact h _ hx _ hy _ hz xy yz zx

private theorem noFour {g : ℕ} {L : Finset V} (h3 : LongCycles (Adj g) L 3)
    (h : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ∀ w ∈ L,
      Adj g x y → Adj g y z → Adj g z w → Adj g w x → x = z ∨ y = w) :
    LongCycles (Adj g) L 4 := by
  intro n a c
  have len := h3 n a c
  by_contra hn
  obtain rfl : n = 4 := by omega
  have f := c.2.2.2
  obtain ⟨hx,xy⟩ := f 0 (by decide)
  obtain ⟨hy,yz⟩ := f 1 (by decide)
  obtain ⟨hz,zw⟩ := f 2 (by decide)
  obtain ⟨hw,wx⟩ := f 3 (by decide)
  change Adj g (a 3) (a 4) at wx
  rw [c.2.1] at wx
  rcases h _ hx _ hy _ hz _ hw xy yz zw wx with eq | eq
  · have : 0 = 2 := c.2.2.1 (by decide) (by decide) eq
    contradiction
  · have : 1 = 3 := c.2.2.1 (by decide) (by decide) eq
    contradiction

private theorem posA (m : ℕ) : Truncated univ (Adj A) 3 m :=
  posWitness {0,2,3,4,6,7} (noThree (by decide)) (by decide) (by decide) m

private theorem posB (m : ℕ) : Truncated univ (Adj B) 2 m :=
  posWitness {0,1,2,3,4,5} (fun _ _ c => c.1) (by decide) (by decide) m

private theorem posC (m : ℕ) : Truncated univ (Adj C) 4 m :=
  posWitness {0,1,4,5,6,7} (noFour (noThree (by decide)) (by decide)) (by decide) (by decide) m

private theorem spectrum {g t : ℕ} (neg : ¬ Truncated univ (Adj g) (t+1) 3)
    (pos : ∀ n, Truncated univ (Adj g) t n) (k m : ℕ) :
    Truncated univ (Adj g) k m ↔ k < t+1 ∨ m < 3 := by
  constructor
  · intro h
    by_contra hn
    exact neg (truncated_mono h (by omega) (by omega))
  · rintro (hk | hm)
    · exact truncated_mono (pos m) (by omega) le_rfl
    · exact truncated_right_small _ _ _ hm

theorem spectrumA (k m : ℕ) : Truncated univ (Adj A) k m ↔ k < 4 ∨ m < 3 :=
  spectrum failsA posA k m

theorem spectrumB (k m : ℕ) : Truncated univ (Adj B) k m ↔ k < 3 ∨ m < 3 :=
  spectrum failsB posB k m

theorem spectrumC (k m : ℕ) : Truncated univ (Adj C) k m ↔ k < 5 ∨ m < 3 :=
  spectrum failsC posC k m

theorem badA : ¬ Split univ (Adj A) := fun h => failsA (split_truncated h 4 3)

theorem badB : ¬ Split univ (Adj B) := fun h => failsB (split_truncated h 3 3)

theorem badC : ¬ Split univ (Adj C) := fun h => failsC (split_truncated h 5 3)

end SplitNine
