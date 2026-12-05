import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-!
MathOverflow 242403 asks for special-function representations of four antiderivatives.
The statement gives convergent expansions on overlapping real intervals, with a
geometric error bound and transformations to elementary moments and Ei differences.
See https://mathoverflow.net/questions/242403/.
-/

namespace OMA.S_mo_242403

noncomputable def moment (l : ℝ) (k : ℤ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, x^k*Real.exp (l*x)

noncomputable def ratio (c β x : ℝ) : ℝ := c*x*Real.exp (β*x)

noncomputable def quotient (c l β x : ℝ) : ℝ :=
  Real.exp (l*x)/(1-ratio c β x)

noncomputable def lowTerm (c l β a b : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*c^j*moment (l+β*j) j a b) / 2^(n+1)

noncomputable def highTerm (c l β a b : ℝ) (n : ℕ) : ℝ :=
  -c⁻¹^(n+1) * moment (l-β*(n+1)) (-(n+1:ℤ)) a b

noncomputable def exponentialIntegralDifference (s a b : ℝ) : ℝ :=
  moment s (-1) (Real.log a) (Real.log b)

noncomputable def logarithmKernel (t : ℝ) : ℝ := 1/(Real.sqrt (1+4*t)*Real.log t)

noncomputable def binomialHalf (n : ℕ) : ℝ := Ring.multichoose (1/2:ℝ) n

noncomputable def logLowTerm (a b : ℝ) (n : ℕ) : ℝ :=
  (binomialHalf n/(Real.sqrt 2*2^n)) * (∑ j ∈ Finset.range (n+1),
    (n.choose j : ℝ)*(-4:ℝ)^j*exponentialIntegralDifference (j+1) a b)

noncomputable def logHighTerm (a b : ℝ) (n : ℕ) : ℝ :=
  binomialHalf n*(-(1/4):ℝ)^n/2 * exponentialIntegralDifference (1/2-n) a b

noncomputable def logChange (x : ℝ) : ℝ := x*(x+1)

noncomputable def eiDifference (a b : ℝ) : ℝ := moment 1 (-1) a b

/-- Convergence and the error after retaining the first (N) terms. -/
def CertifiedSeries (a b M q value : ℝ) (term : ℕ → ℝ) : Prop :=
  HasSum term value ∧
    ∀ N : ℕ, |value - ∑ n ∈ Finset.range N, term n| ≤ (b-a)*M*q^N/(1-q)

theorem main :
    ∀ a b : ℝ, a ≤ b →
      (∀ c l β M q : ℝ, 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, |Real.exp (l*x)/2| ≤ M) →
        (∀ x ∈ Icc a b, |(1+ratio c β x)/2| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (lowTerm c l β a b)) ∧
      (∀ c l β M q : ℝ, c ≠ 0 → (∀ x ∈ Icc a b, x ≠ 0) →
        0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, |-Real.exp (l*x)/ratio c β x| ≤ M) →
        (∀ x ∈ Icc a b, |(ratio c β x)⁻¹| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (highTerm c l β a b)) ∧
      (∀ r : ℝ, r ≠ 1 → |(1+r)/2| < 1 ∨ (r ≠ 0 ∧ |r⁻¹| < 1)) ∧
      (∀ M q : ℝ, 0 < a → 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, x ≠ 1) →
        (∀ x ∈ Icc a b, |1/(Real.sqrt 2 * Real.log x)| ≤ M) →
        (∀ x ∈ Icc a b, |(1-4*x)/2| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logLowTerm a b)) ∧
      (∀ M q : ℝ, 0 < a → 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, x ≠ 1) →
        (∀ x ∈ Icc a b, |1/(2*Real.sqrt x * Real.log x)| ≤ M) →
        (∀ x ∈ Icc a b, |-1/(4*x)| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logHighTerm a b)) ∧
      (∀ x : ℝ, 0 < x → |(1-4*x)/2| < 1 ∨ |-1/(4*x)| < 1) ∧
      (∀ x : ℝ, 1/(Real.exp x-x) = quotient 1 (-1) (-1) x ∧
        1/(x*Real.exp x-1) = -quotient 1 0 1 x) ∧
      ((∀ t ∈ Icc a b, Real.exp t+t ≠ 0) →
        (∫ x in Real.exp a..Real.exp b, 1/(x+Real.log x)) =
          ∫ t in a..b, quotient (-1) 0 (-1) t) ∧
      (0 < a → (∀ t ∈ Icc (logChange a) (logChange b), t ≠ 1) →
        (∫ x in a..b, 1/(Real.log x+Real.log (x+1))) =
          ∫ t in logChange a..logChange b, logarithmKernel t) ∧
      (∀ l : ℝ, ∀ k : ℤ, (1 ≤ k ∨ ∀ x ∈ Icc a b, x ≠ 0) →
        (k:ℝ)*moment l (k-1) a b + l*moment l k a b =
          b^k*Real.exp (l*b) - a^k*Real.exp (l*a)) ∧
      (∀ k : ℕ, moment 0 k a b = (b^(k+1)-a^(k+1))/(k+1)) ∧
      (∀ l : ℝ, l ≠ 0 → moment l 0 a b = (Real.exp (l*b)-Real.exp (l*a))/l) ∧
      ((∀ x ∈ Icc a b, x ≠ 0) → moment 0 (-1) a b = Real.log (b/a)) ∧
      (∀ l : ℝ, l ≠ 0 → (∀ x ∈ Icc a b, x ≠ 0) →
        moment l (-1) a b = eiDifference (l*a) (l*b)) := by
  sorry

end OMA.S_mo_242403
