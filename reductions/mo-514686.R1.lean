import OMAStatements.S_mo_514686

-- Credit: @manolosake
-- The radical identity is due to John C in the original question.
namespace OMA.R_mo_514686_R1

open Polynomial

-- The analytic step selects the exterior root of each quadratic pair.
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∀ α : ℝ,
    (∀ x ∈ Set.Icc 0 Real.pi, 0 < α + Real.cos x ^ n) →
    intervalIntegral (fun x => Real.log (α + Real.cos x ^ n)) 0 Real.pi
      MeasureTheory.volume = 0 →
    ∃ u : ℝ, 1 < u ∧ u ^ n = α ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧
      ∃ w : Fin n → ℂ,
        (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) ∧
        (∀ j, 1 < ‖w j‖) ∧ ∏ j, w j = 2 ^ n

-- One monic annihilator works for every choice of roots with the required product.
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∃ P : Polynomial ℚ,
    P.Monic ∧ P.natDegree = Nat.choose (n-1) ((n-1)/2) ∧
    ∀ (u : ℝ) (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
      (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
      (∏ j, w j) = 2 ^ n → aeval (u^n) P = 0

-- A smaller rational polynomial cannot vanish on the selected real branch.
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∀ (u : ℝ), 1 < u → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
    (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
    (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n →
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree < Nat.choose (n-1) ((n-1)/2) →
      aeval (u^n) P ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_514686.main := by
  intro analytic upper lower n hn hn' α hpos hint
  obtain ⟨u, hu, rfl, ζ, hζ, w, hw, hlarge, hprod⟩ := analytic n hn hn' α hpos hint
  obtain ⟨P, hmonic, hdeg, hroot⟩ := upper n hn hn'
  have hzero := hroot u ζ hζ w hw hprod
  have integral : IsIntegral ℚ (u^n) := ⟨P, hmonic, hzero⟩
  rw [IntermediateField.adjoin.finrank integral, ← hdeg]
  apply le_antisymm (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hzero) hmonic.ne_zero)
  apply le_of_not_gt
  intro hsmall
  rw [hdeg] at hsmall
  exact lower n hn hn' u hu ζ hζ w hw hlarge hprod _ (minpoly.ne_zero integral) hsmall
    (minpoly.aeval ℚ (u^n))

end OMA.R_mo_514686_R1
