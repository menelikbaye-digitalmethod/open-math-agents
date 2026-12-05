import Mathlib

/-! Source: https://mathoverflow.net/questions/81812/integral-with-modified-bessel-function-and-exponentials
For `n` equal to the Bessel order and `b = beta/4`, the two source integrals
share the factor `(sqrt b)^n`. The formulas below evaluate the normalized
integrals. `combined_branch` specifies the entire extension of the combined
product, so the part of the second integral below `x = 1` is unambiguous.
The normalized ordinary Bessel J₁ transform has an explicit truncation bound.
-/

open MeasureTheory Set
open scoped Interval

namespace OMA.S_mo_81812

noncomputable def powerTerm (k n : ℕ) (b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  b^j/((j.factorial:ℝ)*((n+j).factorial:ℝ))*x^(k+j)

noncomputable def seriesKernel (k n : ℕ) (b x : ℝ) : ℝ := ∑' j, powerTerm k n b j x

noncomputable def laplaceValue (n : ℕ) (b c : ℝ) : ℝ := Real.exp (b/c)/c^(n+1)

noncomputable def transformIntegrand (n : ℕ) (b c α t : ℝ) : ℝ :=
  Real.exp (-t)*seriesKernel 0 1 (-α) t*laplaceValue n b (c+t)

noncomputable def transformed (n : ℕ) (b c α : ℝ) : ℝ :=
  laplaceValue n b c - α*(∫ t in Ioi (0:ℝ), transformIntegrand n b c α t)

noncomputable def unshifted (n : ℕ) (b c α x : ℝ) : ℝ :=
  Real.exp (-α/(1+x))*Real.exp (-c*x)*seriesKernel n n b x

noncomputable def shifted (n : ℕ) (b c α x : ℝ) : ℝ :=
  Real.exp (-α/x)*Real.exp (-c*x)*seriesKernel n n b (x-1)

noncomputable def compactCorrection (n : ℕ) (b c α : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.exp (-α/(1-t))*Real.exp (c*t)*seriesKernel n n b (-t)

/-- The modified Bessel function of the first kind, given by its integer-order series. -/
noncomputable def modifiedI (n : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (z/2)^(n+2*j)/((j.factorial:ℂ)*((n+j).factorial:ℂ))

theorem main :
    (∀ (n : ℕ) (b x : ℝ), 0 ≤ b → ∀ w : ℂ, w^2 = (x:ℂ) →
      w^n*modifiedI n (2*(Real.sqrt b : ℂ)*w) = ((Real.sqrt b)^n*seriesKernel n n b x : ℝ)) ∧
    ∀ (n : ℕ) (b c α : ℝ), 0 ≤ b → 0 < c → 0 ≤ α →
      (∫ x in Ioi (0:ℝ), unshifted n b c α x) = transformed n b c α ∧
      (∫ x in Ioi (0:ℝ), shifted n b c α x) =
        Real.exp (-c)*(transformed n b c α+compactCorrection n b c α) ∧
      ∀ T : ℝ, 0 ≤ T →
        |α*(∫ t in Ioi T, transformIntegrand n b c α t)| ≤
          laplaceValue n b c*Real.exp (-T/2)*(Real.exp (2*α)-1) := by sorry

end OMA.S_mo_81812
