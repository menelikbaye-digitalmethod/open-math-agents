import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gaps in OEIS A172468

Source: https://oeis.org/A172468 and https://oeis.org/A172470.
The sequence starts at positive indices and includes precisely those n for
which A166986(n)/2 − A167389(n) = 1.

For n > 0, write the imaginary part of W_n(−log(2)/2) as
y = 2πn + π/2 − t with 0 < t < π/2. The positive-index branch has
y + arg(W_n(−log(2)/2)) = (2n+1)π. Thus the real part is −y tan(t),
and taking the logarithm of the modulus in w exp(w) = −log(2)/2
gives the equation below. The floor expression for A167389 is the
one given in https://oeis.org/A167389.
-/

namespace OMA.S_oeis_a172468

noncomputable section

open Real

def height (n : ℕ) (t : ℝ) : ℝ :=
  2 * π * n + π / 2 - t

def branchEquation (n : ℕ) (t : ℝ) : ℝ :=
  height n t * tan t + log (cos t) - log (height n t) + log (log 2 / 2)

def member (n : ℕ) : Prop :=
  0 < n ∧ ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ branchEquation n t = 0 ∧
    ⌊((n : ℝ) + 2) / log 2⌋ - 2 -
      ⌊height n t / (2 * π * log 2) + 1 / 2⌋ = 1

theorem main :
    ∀ m n : ℕ, member m → member n → m < n →
      (∀ k : ℕ, m < k → k < n → ¬ member k) →
      n - m = 9 ∨ n - m = 52 ∨ n - m = 61 := by
  sorry

end

end OMA.S_oeis_a172468
