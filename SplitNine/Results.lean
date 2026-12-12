import SplitNine.Deletion

/-! Complete classification on arbitrary finite carriers up to order nine. -/
namespace SplitNine
open Finset
variable {W : Type*} {X : Finset W} {G : W → W → Prop} {g : ℕ}

theorem matches_size (m : Matches X G g) : X.card = 9 := by
  obtain ⟨f,h,s,_⟩ := m
  have sz : (univ : Finset V).card = 9 := by simp [V]
  exact le_antisymm ((card_le_card_of_injOn f (fun _ _ => mem_univ _) h).trans_eq sz)
    (sz.ge.trans (card_le_card_of_surjOn f (fun i _ => s i)))

variable [DecidableEq W]

theorem matched_bad (m : Matches X G A ∨ Matches X G B ∨ Matches X G C) : ¬ Split X G := by
  intro s
  have t := split_truncated s 5 3
  rcases m with a|b|c
  · exact (by decide : ¬ (5 < 4 ∨ 3 < 3)) ((spectrumA _ _).mp ((matches_truncated a _ _).mp t))
  · exact (by decide : ¬ (5 < 3 ∨ 3 < 3)) ((spectrumB _ _).mp ((matches_truncated b _ _).mp t))
  · exact (by decide : ¬ (5 < 5 ∨ 3 < 3)) ((spectrumC _ _).mp ((matches_truncated c _ _).mp t))

variable [DecidableRel G] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
  (dg : DegTwo G X)

include sym loop dg

theorem covered (size : X.card ≤ 9) :
    Split X G ∨ Fits X G 9 A ∨ Fits X G 9 B ∨ Fits X G 9 C := by
  have c2 := start loop
  have c3 := advance_layer sym loop (by decide) (by decide) Data.T2 (by decide) c2
  have c4 := advance_layer sym loop (by decide) (by decide) Data.T3 (by decide) c3
  have c5 := advance_layer sym loop (by decide) (by decide) Data.T4 (by decide) c4
  have c6 := advance_layer sym loop (by decide) (by decide) Data.T5 (by decide) c5
  have c7 := advance_layer sym loop (by decide) (by decide) Data.T6 (by decide) c6
  have c8 := advance_layer sym loop (by decide) (by decide) Data.T7 (by decide) c7
  exact finish sym loop c8 Data.complete size dg

theorem classification (size : X.card ≤ 9) :
    ¬ Split X G ↔ Matches X G A ∨ Matches X G B ∨ Matches X G C := by
  refine ⟨fun bad => ?_,matched_bad⟩
  rcases (covered sym loop dg size).resolve_left bad with a|b|c
  · exact Or.inl (critical_match sym bad a criticalA (by decide))
  · exact Or.inr (Or.inl (critical_match sym bad b criticalB (by decide)))
  · exact Or.inr (Or.inr (critical_match sym bad c criticalC (by decide)))

theorem through_eight (size : X.card ≤ 8) : Split X G := by
  by_contra h
  rcases (classification sym loop dg (by omega)).mp h with a|b|c
  · have := matches_size a; omega
  · have := matches_size b; omega
  · have := matches_size c; omega

theorem sharp_order (bad : ¬ Split X G) : 9 ≤ X.card := by
  by_contra h
  exact bad (through_eight sym loop dg (by omega))

theorem nine_structure (size : X.card ≤ 9) (bad : ¬ Split X G) :
    X.card = 9 ∧ edgeCount X G = 15 ∧ Critical X G ∧ (TwoTree X G ↔ Matches X G B) ∧
    ∃! t, (t = A ∨ t = B ∨ t = C) ∧ Matches X G t := by
  have m := (classification sym loop dg size).mp bad
  refine ⟨le_antisymm size (sharp_order sym loop dg bad), fifteen_edges m, ?_,
    twoTree_iff_B m, unique_match m⟩
  rcases m with a|b|c
  · exact matches_critical a criticalA
  · exact matches_critical b criticalB
  · exact matches_critical c criticalC

theorem truncated_classification (size : X.card ≤ 9) (k b : ℕ) :
    ¬ Truncated X G k b ↔
      3 ≤ b ∧ ((4 ≤ k ∧ Matches X G A) ∨ (3 ≤ k ∧ Matches X G B) ∨
        (5 ≤ k ∧ Matches X G C)) := by
  constructor
  · intro no
    have bad : ¬ Split X G := fun s => no (split_truncated s k b)
    rcases (classification sym loop dg size).mp bad with a|z|c
    · rw [matches_truncated a, spectrumA] at no
      exact ⟨by omega,Or.inl ⟨by omega,a⟩⟩
    · rw [matches_truncated z, spectrumB] at no
      exact ⟨by omega,Or.inr (Or.inl ⟨by omega,z⟩)⟩
    · rw [matches_truncated c, spectrumC] at no
      exact ⟨by omega,Or.inr (Or.inr ⟨by omega,c⟩)⟩
  · rintro ⟨hb,⟨hk,a⟩|⟨hk,z⟩|⟨hk,c⟩⟩ t
    · rw [matches_truncated a, spectrumA] at t; omega
    · rw [matches_truncated z, spectrumB] at t; omega
    · rw [matches_truncated c, spectrumC] at t; omega

theorem short_cycles_suffice (size : X.card ≤ 9) :
    Split X G ↔ Truncated X G 5 3 := by
  refine ⟨fun s => split_truncated s _ _,fun t => ?_⟩
  by_contra no
  refine (truncated_classification sym loop dg size 5 3).mpr ⟨by decide,?_⟩ t
  rcases (classification sym loop dg size).mp no with a|b|c
  · exact Or.inl ⟨by decide,a⟩
  · exact Or.inr (Or.inl ⟨by decide,b⟩)
  · exact Or.inr (Or.inr ⟨by decide,c⟩)

omit sym loop dg in
theorem attained : (univ : Finset V).card = 9 ∧ (∀ i j, Adj B i j → Adj B j i) ∧
    (∀ i, ¬ Adj B i i) ∧ DegTwo (Adj B) univ ∧ TwoTree univ (Adj B) ∧ ¬ Split univ (Adj B) :=
  ⟨by simp [V],symB,loopB,degB,matchesB_twoTree
    ⟨id,fun _ _ _ _ e => e,fun i => ⟨i,mem_univ _,rfl⟩,fun _ _ _ _ => Iff.rfl⟩,badB⟩

end SplitNine
