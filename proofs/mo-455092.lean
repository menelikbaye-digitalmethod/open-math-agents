import OMAStatements.S_mo_455092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  intro H
  let : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  obtain ⟨C, ⟨e⟩⟩ := H (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)
  have key : ∀ b : Multiplicative (ZMod 3),
      (∃ h : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3),
        ∀ x, h (Multiplicative.ofAdd 1 * x) = b * h x) ↔ b ≠ 1 := by
    intro b
    constructor
    · rintro ⟨h, hh⟩ rfl
      have := h.injective (a₁ := Multiplicative.ofAdd 1 * 1) (a₂ := 1) (by simpa using hh 1)
      revert this; decide
    · intro hb
      by_cases h1 : b = Multiplicative.ofAdd 1
      · exact ⟨Homeomorph.refl _, fun x => by simp [h1]⟩
      · refine ⟨{ toEquiv := Equiv.inv _,
                      continuous_toFun := continuous_of_discreteTopology,
                      continuous_invFun := continuous_of_discreteTopology }, fun x => ?_⟩
        have hb2 : b = Multiplicative.ofAdd 2 := by
          revert hb h1; revert b; decide
        subst hb2
        show (Multiplicative.ofAdd 1 * x)⁻¹ = Multiplicative.ofAdd 2 * x⁻¹
        revert x; decide
  have h1 : Nat.card {b : Multiplicative (ZMod 3) //
      ∃ h : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3),
        ∀ x, h (Multiplicative.ofAdd 1 * x) = b * h x} = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide
  rw [Nat.card_congr e] at h1
  have := Subgroup.card_subgroup_dvd_card C
  rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod 3))] at this
  rw [h1] at this
  revert this; decide
