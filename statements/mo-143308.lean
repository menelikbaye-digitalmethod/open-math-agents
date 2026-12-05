import Mathlib

/-!
# Getting a bound via polynomial equations

Source: https://mathoverflow.net/questions/143308
Credit: @zarnab222-dev

For even m >= 6 the source considers, with indices of x counted mod m, the system
sum_{j=0}^{m-1} x_j x_{2k-j} = 0 and x_k x_{m-k} = 1 and x_k x_{m/2+k} = w^k x_{2k}
(each for k = 1, ..., m/2 - 1), together with x_{m/2} = 1 and w^{m/2} = 1, and asserts that its
solution set is nonempty since (x_0, x_1, ..., x_{m-1}, w) = ((2-m)/2, 1, ..., 1, 1) is always a
solution. This states that assertion, for every even m >= 6. The vector x_0, ..., x_{m-1} is
given as x : ℕ → ℂ of which only the values at 0, ..., m-1 are used: every index is reduced
mod m, and 2k - j for 0 <= j < m is written (2k + m - j) % m.
-/

namespace OMA.S_mo_143308

/-- The polynomial system of the source, for even m, unknowns x_0, ..., x_{m-1} and w. -/
def IsSolution (m : ℕ) (x : ℕ → ℂ) (w : ℂ) : Prop :=
  (∀ k ∈ Finset.Icc 1 (m / 2 - 1),
      ∑ j ∈ Finset.range m, x j * x ((2 * k + m - j) % m) = 0) ∧
  (∀ k ∈ Finset.Icc 1 (m / 2 - 1), x (k % m) * x ((m - k) % m) = 1) ∧
  x ((m / 2) % m) = 1 ∧
  (∀ k ∈ Finset.Icc 1 (m / 2 - 1), x (k % m) * x ((m / 2 + k) % m) = w ^ k * x ((2 * k) % m)) ∧
  w ^ (m / 2) = 1

theorem main : ∀ m : ℕ, 6 ≤ m → Even m →
    IsSolution m (fun i => if i = 0 then (2 - (m : ℂ)) / 2 else 1) 1 := by
  sorry

end OMA.S_mo_143308
