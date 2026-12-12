import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Fin
import Mathlib.Tactic.FinCases

/-! Simple graphs on a finite carrier. Cycles and the asymmetric partition
follow the conventions of QingCaiA/rainbow-degeneracy-two, a07dede. -/

namespace SplitNine
open Finset
variable {W : Type*}

def Circuit (G : W → W → Prop) (X : Finset W) (a : ℕ → W) (n : ℕ) : Prop :=
  3 ≤ n ∧ a n = a 0 ∧ Set.InjOn a ↑(range n) ∧
    ∀ i < n, a i ∈ X ∧ G (a i) (a (i+1))

def HasCycle (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ n a, Circuit G X a n

def Valid [DecidableEq W] (X : Finset W) (G : W → W → Prop) (L : Finset W) : Prop :=
  L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ x ∈ L, ∀ a ∈ X \ L, ∀ b ∈ X \ L, ∀ c ∈ X \ L,
      G x a → G x b → G x c → a = b ∨ a = c ∨ b = c

def Split [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L, Valid X G L

def DegTwo (G : W → W → Prop) [DecidableRel G] (X : Finset W) : Prop :=
  ∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2

abbrev V := Fin 9

def Adj (g : ℕ) (i j : V) : Prop := g.testBit (9 * i.val + j.val) = true

noncomputable instance adjDec (g : ℕ) : DecidableRel (Adj g) := fun _ _ => by unfold Adj; infer_instance

noncomputable def A : ℕ := 113558264806715322841662
noncomputable def B : ℕ := 170171385401895797209710
noncomputable def C : ℕ := 227116542956940127132190

def Iso (g h : ℕ) : Prop := ∃ p : Equiv.Perm V, ∀ i j, Adj g i j ↔ Adj h (p i) (p j)

def Matches (X : Finset W) (G : W → W → Prop) (g : ℕ) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧ (∀ i, ∃ x ∈ X, f x = i) ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y ↔ Adj g (f x) (f y)

end SplitNine
