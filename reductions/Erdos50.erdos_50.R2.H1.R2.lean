import OMAReductions.R_Erdos50_erdos_50_R2
import Mathlib

-- Reduction Erdos50.erdos_50.R2.H1.R2 of step Erdos50.erdos_50.R2.H1
-- Credit: @DataCraftsmanAU

/-!
# The Diophantine input need only be required at squarefree moduli

The step derives, for an irrational `x` in `(0, 1)` that is not a value of the totient ratio,
that the distribution function `f` of `phi(n)/n` has no positive derivative at `x`, from two
inputs: a Diophantine lower bound on `|phi(d)/d - x|` for every modulus `d`, and a sifting upper
bound on `sum d⁻¹` over finite sets of *squarefree* moduli all of whose totient ratios lie within
`h` of `x`. The second input is already squarefree-only; the first one is not, and this reduction
removes that asymmetry.

* The first leaf keeps the step with the Diophantine input imposed only at squarefree moduli. It
  is a real strengthening: the analytic argument is handed less, so its leaf gets the same
  conclusion from a weaker hypothesis.
* The second leaf is the arithmetic that shows nothing is lost: every modulus `d` has a squarefree
  `r ≤ d` with the same totient ratio, `phi(r)/r = phi(d)/d`. Take `r` to be the squarefree kernel
  of `d`, since both sides equal `prod p in d.primeFactors, (1 - 1/p)`. This is a finite
  computation over the factorization of `d`, with no analysis in it.

The reason the passage works at all is that the Diophantine bound is monotone in the modulus: the
factor `|phi(d)/d - x| * (1 + log |phi(d)/d - x|⁻¹)` is fixed by the radical of `d`, so a larger
modulus only makes the right-hand side bigger. So a bound proved at `rad d` is a bound at `d`,
which is the direction the first leaf needs.
-/

namespace OMA.R_Erdos50_erdos_50_R2_H1_R2

/-- The step, with the Diophantine input imposed only at squarefree moduli. -/
def H1 : Prop := ∀ f : ℝ → ℝ,
  (∀ c ∈ Set.Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, (¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) → Irrational x →
    (∀ B > (0 : ℝ), ∃ δ > 0, ∀ d : ℕ, 0 < d → Squarefree d → 0 < |(d.totient : ℝ) / d - x| →
      |(d.totient : ℝ) / d - x| < δ →
      B ≤ (d : ℝ) * |(d.totient : ℝ) / d - x| * (1 + Real.log |(d.totient : ℝ) / d - x|⁻¹)) →
    (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
      (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
    ¬∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x

/-- Every modulus has a squarefree companion not exceeding it with the same totient ratio. -/
def H2 : Prop := ∀ d : ℕ, 0 < d →
  ∃ r : ℕ, Squarefree r ∧ 0 < r ∧ r ≤ d ∧ (Nat.totient r : ℝ) / r = (Nat.totient d : ℝ) / d

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2.H1 := by
  intro h1 h2 f hf x hx hnot irr hA hB
  refine h1 f hf x hx hnot irr ?_ hB
  intro B hB0
  obtain ⟨δ, hδ0, hδ⟩ := hA B hB0
  exact ⟨δ, hδ0, fun d hd _ hpos hlt => hδ d hd hpos hlt⟩

end OMA.R_Erdos50_erdos_50_R2_H1_R2
