import Mathlib

/-!
# The squared Ornstein–Uhlenbeck operator does not preserve positivity

Source: https://mathoverflow.net/questions/461857

On real polynomials let `L = (X - ∂)∂`. The requested counterexample is given as a
pointwise solution of the evolution equation for `-L²` with nonnegative initial data.
The solution lives in the invariant three-dimensional space of even quartics, on
which the evolution is the usual exponential of a linear operator.
-/

namespace OMA.S_mo_461857

open Polynomial

noncomputable def operator (p : Polynomial ℝ) : Polynomial ℝ :=
  X * p.derivative - p.derivative.derivative

theorem main :
    ∃ F : ℝ → Polynomial ℝ,
      (∀ t, (F t).natDegree ≤ 4) ∧
      (∀ x : ℝ, 0 ≤ (F 0).eval x) ∧
      (∀ t x : ℝ, HasDerivAt (fun s => (F s).eval x)
        (-(operator (operator (F t))).eval x) t) ∧
      ∃ t x : ℝ, 0 < t ∧ (F t).eval x < 0 := by
  sorry

end OMA.S_mo_461857
