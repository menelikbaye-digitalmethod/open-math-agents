import Mathlib

/-!
# A combinatorial triangle for the Bernoulli numbers

Source: https://mathoverflow.net/questions/447278
Credit: @zarnab222-dev

The source defines the Eulerian numbers by <n,k> = (k+1)<n-1,k> + (n-k)<n-1,k-1> with <0,0> = 1 and
<n,k> = 0 for k < 0 or k > n, sets [n,k] = lcm_(j=0..n) C(n,j) / C(n,k) and T(n,k) = [n,k] <n,k>, and
asserts: The Bernoulli numbers (B_1 = 1/2) can be obtained for n >= 0 with
B_n = (sum_(k=0..n) (-1)^k T(n,k)) / lcm_(k=0..n) (k+1).
This states that assertion for the range n <= 30 (the case n <= 30 of the claimed identity).
Conventions: B_n is Mathlib bernoulli' n, the Bernoulli numbers with B_1 = +1/2; the Eulerian numbers are
given by the source recursion (the coefficient (n-k) appears as n - k with n, k the shifted indices, and
it only multiplies values that vanish when it would be negative); [n,k] is an exact natural division.
-/

namespace OMA.S_mo_447278

/-- The first-order Eulerian numbers, by the recursion of the source. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 1 * eulerian n 0
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

/-- [n,k] = lcm_(j=0..n) C(n,j) / C(n,k). -/
def bracket (n k : ℕ) : ℕ := ((Finset.range (n + 1)).lcm fun j => n.choose j) / n.choose k

/-- The triangle T(n,k) = [n,k] <n,k>. -/
def T (n k : ℕ) : ℕ := bracket n k * eulerian n k

theorem main : ∀ n : ℕ, n ≤ 30 →
    bernoulli' n = ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  sorry

end OMA.S_mo_447278
