import Mathlib

/-!
# Karatsuba's strong conjecture on short-interval maxima of ζ on the critical line

Source: https://mathoverflow.net/questions/273412
Credit: Sudharsan Rajendiran

The question recalls Karatsuba's strong conjecture (his conjecture 3): with
F(T, Δ) = max over t ∈ [T, T + Δ] of |ζ(1/2 + i t)|, there is a constant A > 0 such that
F(T, Δ) ≥ T^(-A) for Δ = Δ(T) = 1 / log T. (The question asks whether it follows from the
Lindelöf hypothesis; we state the conjecture itself, unconditionally, as Karatsuba posed it.)

Formalization conventions:
* The inequality is asserted for all sufficiently large T (T ≥ T₀), the usual reading for a
  statement involving 1 / log T.
* Since t ↦ |ζ(1/2 + i t)| is continuous, the maximum over [T, T + Δ] is at least T^(-A) iff some
  t in that interval has |ζ(1/2 + i t)| ≥ T^(-A); we state the latter.
-/

namespace OMA.S_mo_273412

theorem main :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  sorry

end OMA.S_mo_273412
