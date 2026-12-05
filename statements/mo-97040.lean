import Mathlib

/-!
# Optimizing the Bui--Milinovich--Ng integral

Source: https://mathoverflow.net/questions/97040/

The strict target has an infimum rather than a least feasible c. The statement
characterizes it by a countable search over rational exponents r and rational
trial polynomials, with explicit integrals already evaluated as scalar series.
It also gives the extremizing profile at the threshold through its symmetric
integral equation. The upper bound below has a rational polynomial witness.
-/
namespace OMA.S_mo_97040

open MeasureTheory Set

noncomputable def weight (r x : ℝ) : ℝ := (1 - x) ^ (r ^ 2 - 1)

def Admissible (r : ℝ) (f : ℝ → ℝ) : Prop :=
  1 ≤ r ∧ ContinuousOn f (Icc 0 1) ∧ BoundedVariationOn f (Icc 0 1) ∧
  MemLp f 2 (volume.restrict (Icc 0 1)) ∧
  (∫ x in (0 : ℝ)..1, weight r x * (f x)^2) = 1

noncomputable def score (c r : ℝ) (f : ℝ → ℝ) : ℝ :=
  c + 2 * r / Real.pi * ∫ x in (0 : ℝ)..1, weight r x * f x *
    ∫ v in (0 : ℝ)..x, Real.sin (Real.pi * c * v) / v * f (x - v)

def Feasible (c : ℝ) : Prop := ∃ r f, Admissible r f ∧ 1 < score c r f

/-- Integral of x^m against the weight. -/
noncomputable def moment (r : ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) / ∏ j ∈ Finset.range (m+1), (r^2 + j)

/-- Ordered (outer i, inner j) monomial contribution, before symmetrization.
The constant diagonal coefficient also incorporates the normalization test. -/
noncomputable def entry (c r : ℝ) (i j : ℕ) : ℝ :=
  (c - 1) * moment r (i+j) + 2 * r * ∑' k : ℕ,
    (-1 : ℝ)^k * Real.pi^(2*k) * c^(2*k+1) *
    (j.factorial : ℝ) * moment r (i+j+2*k+1) /
    ((2*k+1 : ℕ) * ((2*k+j+1).factorial : ℝ))

noncomputable def polynomialTest (c r : ℝ) (p : Polynomial ℚ) : ℝ :=
  ∑ i ∈ p.support, ∑ j ∈ p.support,
    (p.coeff i : ℝ) * (p.coeff j : ℝ) * entry c r i j

def trialParameters : Set ℝ :=
  {c | 0 < c ∧ ∃ r : ℚ, 1 ≤ r ∧ ∃ p : Polynomial ℚ, 0 < polynomialTest c r p}

theorem main :
    ∃ c₀ r₀ : ℝ, ∃ f₀ : ℝ → ℝ,
      1/2 < c₀ ∧ c₀ < 10309527/20000000 ∧ IsGLB trialParameters c₀ ∧
      Admissible r₀ f₀ ∧ score c₀ r₀ f₀ = 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (1-c₀) * weight r₀ x * f₀ x =
        r₀ * ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
           Real.sinc (Real.pi * c₀ * (x-y)) * f₀ y) ∧
      (∀ c : ℝ, 0 < c → (Feasible c ↔ c₀ < c)) ∧
      (∀ c : ℝ, c₀ < c → 1 < score c r₀ f₀) := by
  sorry

end OMA.S_mo_97040
