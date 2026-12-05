import Mathlib

/-! The fixed-polynomial and dimension-uniform questions in MathOverflow 267752
have different answers. Coefficients are indexed by squarefree monomials, and
all coordinates are independent standard real Gaussian variables. -/

namespace OMA.S_mo_267752

open MeasureTheory ProbabilityTheory

abbrev Coeff (n : ℕ) := Finset (Fin n) → ℝ

noncomputable def gauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def value {n : ℕ} (c : Coeff n) (x : Fin n → ℝ) : ℝ :=
  ∑ I : Finset (Fin n), c I * ∏ j ∈ I, x j

def degreeLE {n : ℕ} (c : Coeff n) (d : ℕ) : Prop :=
  ∀ I, d < I.card → c I = 0

def degreeExactly {n : ℕ} (c : Coeff n) (d : ℕ) : Prop :=
  degreeLE c d ∧ ∃ I, I.card = d ∧ c I ≠ 0

noncomputable def smallBall {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t u : ℝ) : ℝ :=
  (gauss n).real {x | |f x - t| ≤ u}

/-- A fixed polynomial is dominated at every center by any of its top-degree
monomials centered at zero. With only degree and Gaussian L² normalization
fixed across dimensions, no exponent strictly greater than 1/d works. -/
theorem main :
    (∀ (n : ℕ) (c : Coeff n) (I : Finset (Fin n)), I.Nonempty → c I ≠ 0 →
      degreeLE c I.card → ∀ t u : ℝ, 0 < u →
      smallBall (value c) t u ≤ smallBall (fun x => c I * ∏ j ∈ I, x j) 0 u) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ β K δ : ℝ, 1 / (d : ℝ) < β → 0 < K → 0 < δ →
      ∃ (n : ℕ) (c : Coeff n) (u : ℝ), degreeExactly c d ∧
        (∫ x, (value c x)^2 ∂gauss n) = 1 ∧
        0 < u ∧ u < δ ∧ K * u ^ β < smallBall (value c) 0 u) := by
  sorry

end OMA.S_mo_267752
