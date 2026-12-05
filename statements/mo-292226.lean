import Mathlib

/-!
Source: https://mathoverflow.net/questions/292226

The question asks whether the threshold-percolation bound of Theorem 27 of
Balister, Bollobás, Johnson and Walters holds on the loopless discrete torus.
The theorem predicts a percolating set of size (1 − d/r)n^d + O(n^(d−1))
for r equal to d or d+1. The question specifically points to d = 2 and r = 3.

The side length is written m+3 so all forward and backward coordinate
neighbours are distinct. A configuration is its finite set of active sites.
At each synchronous step a site is active exactly when at least r neighbours
were active. Percolation means that some iterate is the full set.
The constants in the error estimate may depend on d and r.
The MathOverflow post has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_292226

abbrev Site (d m : ℕ) := Fin d → ZMod (m + 3)

noncomputable def step {d m : ℕ} (r : ℕ) (A : Finset (Site d m)) : Finset (Site d m) := by
  classical
  exact Finset.univ.filter fun x =>
    r ≤ ∑ i : Fin d, ((if x + Pi.single i 1 ∈ A then 1 else 0) +
      (if x - Pi.single i 1 ∈ A then 1 else 0))

theorem main : ∀ d : ℕ, 0 < d → ∀ r : ℕ, (r = d ∨ r = d + 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ m ≥ M, ∃ A : Finset (Site d m),
      (∃ t : ℕ, (step r)^[t] A = Finset.univ) ∧
      |(A.card : ℝ) - (1 - (d : ℝ) / r) * (m + 3 : ℝ)^d| ≤ C * (m + 3 : ℝ)^(d - 1) := by
  sorry

end OMA.S_mo_292226
