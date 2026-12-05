import Mathlib

/-!
# A281180: the sequence modulo k is eventually periodic with period dividing phi(k)^2

Source: https://oeis.org/A281180
Credit: @marcusbuffett

a(n) = (2n-1)! * [x^(2n-1)] S(x), where S(x) = Integral (1 + S(x)^2)^2 dx, i.e. `S(0) = 0` and
`S' = (1 + S^2)^2`. The terms are indexed from `n = 1`.

Conjecture (Peter Bala): the sequence {a(n)} reduced modulo a positive integer k is eventually periodic with the period dividing phi(k)^2, where phi = A000010 is Euler's totient.

`eCoeff f n = n! * [x^n] f` is the `n`-th e.g.f. coefficient. The series are determined by
their equations; the statement asserts that series satisfying the defining equations exist, that
the sequence's terms are integers, and the periodicity for every modulus `k ≥ 1`.
-/

namespace OMA.S_oeis_a281180

/-- The `n`-th e.g.f. coefficient `n! * [x^n] f`. -/
noncomputable def eCoeff (f : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * PowerSeries.coeff n f

theorem main :
    ∃ S : PowerSeries ℚ,
      PowerSeries.constantCoeff S = 0 ∧
      PowerSeries.derivative ℚ S = (1 + S ^ 2) ^ 2 ∧
      ∃ a : ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = eCoeff S (2 * n - 1)) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n →
          Int.ModEq (k : ℤ) (a (n + (Nat.totient k) ^ 2)) (a n) := by
  sorry

end OMA.S_oeis_a281180
