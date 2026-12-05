import OMAReductions.R_mse_5049175_R1
import Mathlib

/-! Resolve both unmixed and mixed-parity gcd upper bounds when one index is 2 or 3.
The extra linear factor at -1/2 is absent from every odd-index sum, and the
endpoint roots of every even-index sum are simple by nonvanishing of even Bernoulli numbers (positive even zeta values). -/
namespace OMA.R_mse_5049175_R1_H2_R1
open OMA.S_mse_5049175


def H1 : Prop := ∀ n m : ℕ, 1 < n → 1 < m → min n m ≤ 3 → gcd (f n) (f m) ∣
  (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

def H2 : Prop := ∀ n m : ℕ, 3 < n → 3 < m → n ≠ m → ¬ (n=9 ∧ m=10) → ¬ (n=10 ∧ m=9) → gcd (f n) (f m) ∣
  (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

theorem main : H1 → H2 → OMA.R_mse_5049175_R1.H2 := by
  intro h k n m hn hm hne h9 h10
  by_cases hh : min n m ≤ 3
  · exact h n m hn hm hh
  · exact k n m (by omega) (by omega) hne h9 h10
end OMA.R_mse_5049175_R1_H2_R1
