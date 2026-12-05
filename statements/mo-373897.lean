import Mathlib

/-! # Bounds on Selberg–Delange coefficient derivatives
Source: https://mathoverflow.net/questions/373897

Cauchy's estimate gives a standard bound from circle bounds on the input data.
Here `H s z` is differentiated in `s` at 1, and `gamma j z` is γⱼ(z).
The radius is chosen inside the holomorphy domain of the coefficient.
The bound is simultaneous in the coefficient index and derivative order;
in particular any uniform bounds on the input data can be substituted.
-/
namespace OMA.S_mo_373897

/-- The Selberg–Delange coefficient in the question, with n+j=k. -/
noncomputable def coefficient (H : ℂ → ℂ → ℂ) (gamma : ℕ → ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (Complex.Gamma (z - (k : ℂ)))⁻¹ *
    ∑ n ∈ Finset.range (k + 1),
      iteratedDeriv n (fun s => H s z) 1 * gamma (k - n) z /
        ((n.factorial : ℂ) * ((k - n).factorial : ℂ))

theorem main :
    ∀ (H : ℂ → ℂ → ℂ) (gamma : ℕ → ℂ → ℂ) (k m : ℕ)
      (r G : ℝ) (A B : ℕ → ℝ),
      0 < r →
      DiffContOnCl ℂ (coefficient H gamma k) (Metric.ball 0 r) →
      (∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(Complex.Gamma (z - (k : ℂ)))⁻¹‖ ≤ G) →
      (∀ z ∈ Metric.sphere (0 : ℂ) r, ∀ n ≤ k,
        ‖iteratedDeriv n (fun s => H s z) 1‖ ≤ A n) →
      (∀ z ∈ Metric.sphere (0 : ℂ) r, ∀ j ≤ k, ‖gamma j z‖ ≤ B j) →
      ‖iteratedDeriv m (coefficient H gamma k) 0‖ ≤
        (m.factorial : ℝ) * (G * ∑ n ∈ Finset.range (k + 1),
          A n * B (k - n) / ((n.factorial : ℝ) * ((k - n).factorial : ℝ))) / r ^ m := by
  sorry

end OMA.S_mo_373897
