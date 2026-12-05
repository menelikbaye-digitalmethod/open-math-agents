import Mathlib

/-!
# Asymptotics of fractional-part sums over primes

Source: https://mathoverflow.net/questions/362933/asymptotics-on-a-double-sum-over-primes

The final displayed sum is A. The original expression is A minus B, with
the separate k=0 term included in B. The two limits specify first-order
asymptotics and leave the first nonzero term of the difference open.
-/

namespace OMA.S_mo_362933

open Filter
open scoped Topology

noncomputable def A (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
    Real.log p * ∑' k : ℕ, Int.fract ((n : ℝ) / (p : ℝ) ^ (k + 1))

noncomputable def B (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
    Real.log p * ∑' k : ℕ, Int.fract (((n : ℝ) - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ k))

theorem main :
    Tendsto (fun n : ℕ ↦ A n / n) atTop (𝓝 (1 - Real.eulerMascheroniConstant)) ∧
    Tendsto (fun n : ℕ ↦ (A n - B n) / n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_362933
