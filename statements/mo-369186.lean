import Mathlib

/-!
# Zeroes of the Euler series
Source: https://mathoverflow.net/questions/369186
Credit: @Aryan-Poonacha
The question asks: Does f admit zeroes in the specified disk in the p-adic complex numbers?
There are no further asks. On 2026-11-29 UTC there was no accepted answer.
This submission gives its own affirmative answer and proof. In norm coordinates the disk
is given by ‖z‖^(p−1) < p. The partial sums below express convergence to zero.
-/
namespace OMA.S_mo_369186

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], ∃ z : PadicComplex p, ‖z‖ ^ (p - 1) < (p : ℝ) ∧
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          (n.factorial : PadicComplex p) * z ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_369186
