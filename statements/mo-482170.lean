import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The in-place rational-basis coefficient algorithm for A208832

MathOverflow question 482170, https://mathoverflow.net/q/482170 (CC BY-SA 4.0).
The running value in the inner loop is carry and the entry saved on each pass
is the first entry of the resulting row. Taking a finite sum through n suffices
to evaluate the coefficient of degree n in the formal expansion.
-/

namespace OMA.S_mo_482170

open PowerSeries
noncomputable section

def carry (i : ℕ) (r : ℕ → ℚ) : ℕ → ℚ
  | 0 => r 0
  | q + 1 => r (q + 1) + i * carry i r q

def row : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | i + 1 => fun q => row i (q + 1) + 2 * (i + 1 : ℕ) * carry (i + 1) (row i) q

def a : ℕ → ℚ
  | 0 => 1
  | n + 1 => row n 0

def weight (i : ℕ) : PowerSeries ℚ :=
  (1 - C (i : ℚ) * X) * (1 + C (i : ℚ) * X)⁻¹

def basis (k : ℕ) : PowerSeries ℚ := ∏ j ∈ Finset.range k, weight (j + 1)

theorem main : ∀ n : ℕ, coeff n
    (∑ k ∈ Finset.range (n + 1), C (a k) * (X : PowerSeries ℚ)^k * basis k) = 1 := by
  sorry

end
end OMA.S_mo_482170

