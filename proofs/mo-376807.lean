import OMAStatements.S_mo_376807
import Mathlib

namespace OMA.P_mo_376807

open FirstOrder FirstOrder.Language

universe u v

lemma quot_iff (G : Type v) (A : Type u) [Group G] [Group A] :
    (∃ (K : Subgroup G) (hK : K.Normal),
        letI : K.Normal := hK
        Nonempty ((G ⧸ K) ≃* A)) ↔ ∃ π : G →* A, Function.Surjective π := by
  constructor
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
      e.surjective.comp (QuotientGroup.mk'_surjective K)⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π.ker, π.normal_ker, ⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩

lemma realize_combo {L : Language} (M : Type v) [L.Structure M] (a b c : L.Sentence) :
    Sentence.Realize (M := M) ((a ⊓ b.not) ⊔ (b ⊓ c)) ↔
      ((Sentence.Realize (M := M) a ∧ ¬ Sentence.Realize (M := M) b) ∨
        (Sentence.Realize (M := M) b ∧ Sentence.Realize (M := M) c)) := by
  simp [Sentence.Realize, Formula.Realize]

lemma realize_bot' {L : Language} (M : Type v) [L.Structure M] :
    ¬ Sentence.Realize (M := M) (⊥ : L.Sentence) := by
  simp [Sentence.Realize, Formula.Realize]

end OMA.P_mo_376807

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_376807.main := by
  intro H n hn A _ _ hA
  clear hA hn
  induction n with
  | zero =>
    refine ⟨⊥, fun G _ _ hG => ?_⟩
    have := Nat.card_pos (α := G)
    omega
  | succ N ih =>
    obtain ⟨θN, hθN⟩ := ih
    have hφ : ∃ φ : OMA.S_mo_376807.groupLanguage.Sentence,
        ∀ (G : Type _) [Group G] [Finite G], Nat.card G = N + 1 →
          (Sentence.Realize (M := G) φ ↔ ∃ π : G →* A, Function.Surjective π) := by
      by_cases hd : Nat.card A ∣ N + 1
      · obtain ⟨φ, hφ⟩ := H (N + 1) (Nat.succ_pos N) A hd
        refine ⟨φ, fun G _ _ hG => ?_⟩
        rw [hφ G hG]
        exact OMA.P_mo_376807.quot_iff G A
      · refine ⟨⊥, fun G _ _ hG => ?_⟩
        constructor
        · intro h
          exact absurd h (OMA.P_mo_376807.realize_bot' G)
        · rintro ⟨π, hπ⟩
          exfalso
          apply hd
          rw [← hG]
          exact Subgroup.card_dvd_of_surjective π hπ
    obtain ⟨φ, hφ⟩ := hφ
    refine ⟨(θN ⊓ (Sentence.cardGe OMA.S_mo_376807.groupLanguage (N + 1)).not) ⊔
      (Sentence.cardGe OMA.S_mo_376807.groupLanguage (N + 1) ⊓ φ), fun G _ _ hG => ?_⟩
    have hc : Sentence.Realize (M := G) (Sentence.cardGe OMA.S_mo_376807.groupLanguage (N + 1)) ↔
        N + 1 ≤ Nat.card G := by
      rw [Sentence.realize_cardGe, ← Nat.cast_card, Nat.cast_le]
    rw [OMA.P_mo_376807.realize_combo, hc]
    by_cases hG' : Nat.card G ≤ N
    · rw [hθN G hG']
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · omega
      · intro h
        exact Or.inl ⟨h, by omega⟩
    · have hG2 : Nat.card G = N + 1 := by omega
      rw [hφ G hG2]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · omega
        · exact h
      · intro h
        exact Or.inr ⟨by omega, h⟩
