import SplitNine.Cover
import SplitNine.Data
import SplitNine.Structure

/-! Single-edge tests certify the absence of *all* proper, possibly
non-spanning obstructions inside each of the three hosts. -/
namespace SplitNine
open Finset
variable {W : Type*} [DecidableEq W] {X : Finset W} {G H : W → W → Prop} {g : ℕ}

def Drop (G : W → W → Prop) (a b x y : W) : Prop :=
  G x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)

def Critical (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, G a b → Split X (Drop G a b)

noncomputable def checkDrops (g : ℕ) (cs : List ℕ) : Bool :=
  aligned (fun p c => !(g.testBit (9*p.1+p.2)) || positive (g ^^^ edge p.1 p.2) c)
    (pairs 9) cs

private theorem unchanged {i j x y : V} (e : Adj g x y)
    (a : ¬ (x=i ∧ y=j)) (b : ¬ (x=j ∧ y=i)) :
    Adj (g ^^^ edge i.val j.val) x y := by
  have u : 9*i.val+j.val ≠ 9*x.val+y.val := by
    intro eq
    apply a; constructor <;> apply Fin.ext <;> rcases lt_trichotomy i.val x.val with t|t|t <;> omega
  have v : 9*j.val+i.val ≠ 9*x.val+y.val := by
    intro eq
    apply b; constructor <;> apply Fin.ext <;> rcases lt_trichotomy j.val x.val with t|t|t <;> omega
  unfold Adj at *
  rw [Nat.testBit_xor,e]
  simp [edge,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,u,v]

theorem checkDrops_sound {cs : List ℕ} (sym : ∀ x y, Adj g x y → Adj g y x)
    (loop : ∀ x, ¬ Adj g x x) (ok : checkDrops g cs = true) : Critical univ (Adj g) := by
  have at_pair (i j : V) (lt : i < j) (e : Adj g i j) :
      Split univ (Drop (Adj g) i j) := by
    obtain ⟨c,h⟩ := aligned_sound ok (i.val,j.val) (pair_mem lt j.isLt)
    unfold Adj at e
    simp only [e,Bool.not_true,Bool.false_or] at h
    refine split_pull id (fun _ _ _ _ q => q) (fun _ _ => mem_univ _) ?_ (positive_sound h)
    rintro x _ y _ ⟨t,a,b⟩
    exact ⟨unchanged t a b,unchanged (sym _ _ t)
      (fun ⟨u,v⟩ => b ⟨v,u⟩) (fun ⟨u,v⟩ => a ⟨v,u⟩)⟩
  intro i _ j _ e
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact at_pair i j lt e
  · exact (loop _ e).elim
  · exact split_pull id (fun _ _ _ _ q => q) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (at_pair j i lt (sym _ _ e))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem criticalA : Critical univ (Adj A) :=
  checkDrops_sound (cs := Data.DA) symA loopA (by decide +kernel)
theorem criticalB : Critical univ (Adj B) :=
  checkDrops_sound (cs := Data.DB) symB loopB (by decide +kernel)
theorem criticalC : Critical univ (Adj C) :=
  checkDrops_sound (cs := Data.DC) symC loopC (by decide +kernel)

/-- A non-splittable subgraph inside a critical graph without isolated
vertices must cover every edge, hence every vertex. -/
theorem rigid (sym : ∀ x y, G x y → G y x) (bad : ¬ Split X G)
    (crit : Critical univ (Adj g)) (full : ∀ i, ∃ j, Adj g i j)
    (f : W → V) (inj : Set.InjOn f ↑X) (pres : ∀ x ∈ X, ∀ y ∈ X, G x y → Adj g (f x) (f y)) :
    (∀ i, ∃ x ∈ X, f x = i) ∧ ∀ x ∈ X, ∀ y ∈ X, G x y ↔ Adj g (f x) (f y) := by
  have onto (i j : V) (e : Adj g i j) :
      ∃ x ∈ X, ∃ y ∈ X, G x y ∧ f x = i ∧ f y = j := by
    by_contra no
    refine bad (split_pull f inj (fun _ _ => mem_univ _) ?_
      (crit i (mem_univ _) j (mem_univ _) e))
    intro x hx y hy t
    exact ⟨pres x hx y hy t,fun h => no ⟨x,hx,y,hy,t,h⟩,
      fun h => no ⟨y,hy,x,hx,sym _ _ t,h.2,h.1⟩⟩
  constructor
  · intro i
    obtain ⟨j,e⟩ := full i
    obtain ⟨x,hx,_,_,_,a,_⟩ := onto i j e
    exact ⟨x,hx,a⟩
  · intro x hx y hy
    refine ⟨pres x hx y hy,fun t => ?_⟩
    obtain ⟨a,ha,b,hb,e,u,v⟩ := onto _ _ t
    rwa [← inj ha hx u,← inj hb hy v]

theorem critical_match (sym : ∀ x y, G x y → G y x) (bad : ¬ Split X G)
    (fit : Fits X G 9 g) (crit : Critical univ (Adj g)) (full : ∀ i, ∃ j, Adj g i j) :
    Matches X G g := by
  obtain ⟨f,inj,_,pres⟩ := fit
  exact ⟨f,inj,rigid sym bad crit full f inj pres⟩

theorem matches_critical (m : Matches X G g) (crit : Critical univ (Adj g)) :
    Critical X G := by
  obtain ⟨f,inj,_,e⟩ := m
  intro a ha b hb h
  refine split_pull f inj (fun _ _ => mem_univ _) ?_
    (crit _ (mem_univ _) _ (mem_univ _) ((e a ha b hb).mp h))
  rintro x hx y hy ⟨t,p,q⟩
  exact ⟨(e _ hx _ hy).mp t,fun u => p ⟨inj hx ha u.1,inj hy hb u.2⟩,
    fun u => q ⟨inj hx hb u.1,inj hy ha u.2⟩⟩

theorem strict_subgraph (crit : Critical X G) (sym : ∀ x y, H x y → H y x)
    (sub : ∀ x ∈ X, ∀ y ∈ X, H x y → G x y)
    (miss : ∃ x ∈ X, ∃ y ∈ X, G x y ∧ ¬ H x y) : Split X H := by
  obtain ⟨a,ha,b,hb,e,d⟩ := miss
  refine split_pull id (fun _ _ _ _ q => q) (fun _ ht => ht) ?_ (crit _ ha _ hb e)
  intro x hx y hy t
  refine ⟨sub x hx y hy t,?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    exact d t
  · rintro ⟨rfl,rfl⟩
    exact d (sym _ _ t)

end SplitNine
