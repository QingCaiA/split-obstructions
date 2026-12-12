import SplitNine.Checks

/-! Certificate soundness for the existence of a split. The checker need
not assume that a mask is symmetric. We can always use its mutual part. -/
namespace SplitNine
open Finset

def Mutual (g : ℕ) (i j : V) : Prop := Adj g i j ∧ Adj g j i

theorem cycle_neighbors {W : Type*} {G : W → W → Prop} {X : Finset W}
    (sym : ∀ x y, G x y → G y x) {a : ℕ → W} {n : ℕ} (cy : Circuit G X a n)
    {i : ℕ} (hi : i < n) :
    ∃ j < n, ∃ k < n, a j ≠ a k ∧ G (a i) (a j) ∧ G (a i) (a k) := by
  obtain ⟨hn,close,inj,h⟩ := cy
  have ne (j k : ℕ) (hj : j < n) (hk : k < n) (e : j ≠ k) : a j ≠ a k :=
    fun f => e (inj (mem_range.mpr hj) (mem_range.mpr hk) f)
  have back : G (a 0) (a (n-1)) := by
    have t := (h (n-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega), close] at t
    exact sym _ _ t
  by_cases z : i = 0
  · subst i
    exact ⟨n-1,by omega,1,by omega,ne _ _ (by omega) (by omega) (by omega),back,(h 0 hi).2⟩
  have prev : G (a i) (a (i-1)) := by
    have t := (h (i-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega)] at t
    exact sym _ _ t
  by_cases b : i+1 < n
  · exact ⟨i-1,by omega,i+1,b,ne _ _ (by omega) b (by omega),prev,(h i hi).2⟩
  have last := (h i hi).2
  rw [show i+1=n by omega,close] at last
  exact ⟨i-1,by omega,0,by omega,ne _ _ (by omega) (by omega) (by omega),prev,last⟩

private theorem full (i : V) : (511 : ℕ).testBit i.val = true := by
  revert i
  decide

private theorem flip (l : ℕ) (i : V) : (511 ^^^ l).testBit i.val = !l.testBit i.val := by
  rw [Nat.testBit_xor,full]
  cases l.testBit i.val <;> rfl

private theorem keep {z i : ℕ} {x : V} (hz : z.testBit x.val = true) (h : x.val ≠ i) :
    (z &&& (511 ^^^ (1 <<< i))).testBit x.val = true := by
  simp [Nat.testBit_and, hz, full, flip, Nat.one_shiftLeft, Nat.testBit_two_pow, Ne.symm h]

private theorem sub_bit {m b i : ℕ} (h : subMask m b = true)
    (t : m.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun n : ℕ => n.testBit i) (show m &&& b = m from eq_of_beq h)
  simpa [Nat.testBit_and,t] using e

private theorem incidence {g : ℕ} {x y : V} (h : Adj g x y) :
    ((g >>> (9*x.val)) &&& 511).testBit y.val = true := by
  rw [Nat.testBit_and,Nat.testBit_shiftRight,full,h]
  rfl

private theorem no_mono {g l : ℕ} {a : ℕ → V} {T : Finset V} {n : ℕ}
    (cy : Circuit (Mutual g) T a n) {s : Bool}
    (mono : ∀ j < n, l.testBit (a j).val = s)
    {m z c : ℕ} (ok : peel g l m z c = true)
    (inside : ∀ j < n, z.testBit (a j).val = true) : False := by
  induction m generalizing z c with
  | zero =>
    simp [peel] at ok
    subst z
    simpa using inside 0 (by have := cy.1; omega)
  | succ m ih =>
    simp only [peel, Bool.and_eq_true] at ok
    refine ih ok.2 fun i hi => keep (inside i hi) ?_
    intro eq
    obtain ⟨j,hj,k,hk,ne,ej,ek⟩ := cycle_neighbors (fun _ _ h => h.symm) cy hi
    have unique (v : ℕ) (hv : v < n) (e : Mutual g (a i) (a v)) :
        (a v).val = digit c 1 := by
      have test := ok.1.1
      rw [← eq] at test
      have t := sub_bit (i := (a v).val) test (by
        rw [Nat.testBit_and, Nat.testBit_and, incidence e.1, inside v hv, mono i hi]
        cases s <;> simp [flip, full, mono v hv])
      simpa [Nat.one_shiftLeft, Nat.testBit_two_pow,eq_comm] using t
    exact ne (Fin.ext ((unique j hj ej).trans (unique k hk ek).symm))

private theorem cross_ok {g l : ℕ} {x : V} (hx : l.testBit x.val = true)
    {m z c : ℕ} (ok : peel g l m z c = true) (inside : z.testBit x.val = true) :
    ∃ u v : ℕ, ∀ y : V, l.testBit y.val = false → Adj g x y → y.val = u ∨ y.val = v := by
  induction m generalizing z c with
  | zero =>
    simp [peel] at ok
    subst z
    simp at inside
  | succ m ih =>
    simp only [peel, Bool.and_eq_true] at ok
    by_cases eq : x.val = digit c 0
    · refine ⟨digit c 2, digit c 3, ?_⟩
      intro y hy e
      have test := ok.1.2
      rw [← eq,hx] at test
      simp only [Bool.not_true, Bool.false_or] at test
      have t := sub_bit (i := y.val) test (by rw [Nat.testBit_and, incidence e, flip, hy]; rfl)
      simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at t
      exact t.imp Eq.symm Eq.symm
    · exact ih ok.2 (keep inside eq)

theorem positive_sound {g c : ℕ} (ok : positive g c = true) : Split univ (Mutual g) := by
  let l := c &&& 511
  let L := univ.filter fun i : V => l.testBit i.val
  have left (x : V) (hx : x ∈ L) : l.testBit x.val = true := (mem_filter.mp hx).2
  have right (x : V) (hx : x ∈ univ \ L) : l.testBit x.val = false := by
    simpa [L] using (mem_sdiff.mp hx).2
  refine ⟨L,subset_univ _,?_,?_,?_⟩
  · rintro ⟨n,a,h⟩
    exact no_mono h (fun i hi => left _ (h.2.2.2 i hi).1) ok (fun _ _ => full _)
  · rintro ⟨n,a,h⟩
    exact no_mono h (fun i hi => right _ (h.2.2.2 i hi).1) ok (fun _ _ => full _)
  intro x hx a ha b hb d hd ea eb ed
  obtain ⟨u,v,p⟩ := cross_ok (left x hx) ok (full _)
  have e := p a (right _ ha) ea.1
  have f := p b (right _ hb) eb.1
  have t := p d (right _ hd) ed.1
  rcases e with e|e <;> rcases f with f|f <;> rcases t with t|t <;> simp only [Fin.ext_iff] <;> omega

end SplitNine
