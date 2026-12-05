import Mathlib

/-!
# Asymptotic analysis of generating functions

Source: https://mathoverflow.net/questions/234526

The expansion is read as a convergent complex Puiseux series near zero. Its even
terms form `P`, and its odd terms form `(-z)^(5/2) * B`. On the left half-plane
the principal power of `-z` selects an analytic branch. A different branch only
changes the coefficients of `B`. The condition at index zero pads the sequence
on the positive integers. Extended nonnegative reals distinguish an infinite
limsup from a finite one.
-/

open Filter Topology

namespace OMA.S_mo_234526

theorem main :
    ∀ (a : ℕ → ℝ), a 0 = 0 → (∀ n, 0 < n → 0 < a n) →
    limsup (fun n : ℕ => ENNReal.ofReal (a n ^ (n : ℝ)⁻¹)) atTop = 1 →
    ∀ (F P B : ℂ → ℂ),
    (∀ z : ℂ, z.re < 0 → HasSum (fun n : ℕ => (a n : ℂ) * Complex.exp (n * z)) (F z)) →
    AnalyticAt ℂ P 0 → AnalyticAt ℂ B 0 → B 0 ≠ 0 →
    (∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, F z = P z + (-z) ^ (5 / 2 : ℂ) * B z) →
    let L := limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (7 / 2 : ℝ) * a n)) atTop
    0 < L ∧ L < ⊤ := by
  sorry

end OMA.S_mo_234526
