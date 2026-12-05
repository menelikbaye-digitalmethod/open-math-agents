import Mathlib

/-!
# Prime ideal quotients from coefficient boxes in a number field

Source: https://mathoverflow.net/questions/486551
Credit: @romechenko

For the tuple x, write a for the corresponding element of the ideal I.
The quotient of its principal ideal by I is a nonzero prime ideal P
exactly when (a) = I * P. The count uses the inclusive box and the
normalization (2B)^n from the question. For a fixed ideal and basis this
ratio has order 1 / log B.
-/

open NumberField

namespace OMA.S_mo_486551

noncomputable def goodTuples {K : Type*} [Field K] [NumberField K]
    {d : ℕ} {I : Ideal (𝓞 K)} (b : Module.Basis (Fin d) ℤ I) (B : ℕ) : ℕ :=
  Nat.card {x : Fin d → ℤ //
    (∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ)) ∧
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
      Ideal.span {((∑ i : Fin d, x i • b i : I) : 𝓞 K)} = I * P}

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)), I ≠ ⊥ →
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ I),
        ∃ (c C : ℝ) (B₀ : ℕ), 0 < c ∧ 0 < C ∧ 2 ≤ B₀ ∧
          ∀ B : ℕ, B₀ ≤ B →
            let ratio := (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d
            c / Real.log (B : ℝ) ≤ ratio ∧ ratio ≤ C / Real.log (B : ℝ) := by
  sorry

end OMA.S_mo_486551
