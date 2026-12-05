import Mathlib

/-!
# Numerical gap between minimal-model central charges and Beraha numbers

Source: https://mathoverflow.net/questions/275775/
The author explicitly records an inequality and asks why the tabulated values can
come close without agreeing. The first part states the comparison and its equality
cases throughout the stated index range. The second quantifies near saturation
by the leading asymptotic coefficient of the difference. The authors describe
the anyon model and its central charges in https://arxiv.org/abs/1707.05787,
Section IV.C and Table VI. The general physical conjecture and the proposed
chromatic-polynomial connection are separate from this numerical comparison.
-/

namespace OMA.S_mo_275775
open Real Filter
open scoped Topology

noncomputable def charge (m : ℕ) : ℝ := 1 - 6 / ((m:ℝ)*(m+1))
noncomputable def power (m : ℕ) : ℝ := (4:ℝ) ^ charge m
noncomputable def berahaNext (m : ℕ) : ℝ := 4 * cos (π / ((m:ℝ)+1))^2

theorem main :
    (∀ m : ℕ, 2 ≤ m → berahaNext m ≤ power m ∧
      (berahaNext m = power m ↔ m = 2 ∨ m = 3)) ∧
    Tendsto (fun m : ℕ => (m:ℝ)*(m+1)*(power m - berahaNext m))
      atTop (𝓝 (4*(π^2 - 6*log 4))) := by
  sorry

end OMA.S_mo_275775
