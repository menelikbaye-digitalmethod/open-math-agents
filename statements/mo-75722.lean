import Mathlib

/-!
# A combinatorial bound involving Stirling numbers of the second type

Source: https://mathoverflow.net/questions/75722
Credit: @zarnab222-dev

The asker needs the inequality
(prod p_i) sum_{j=0}^n (-1)^j (sum over k_1+...+k_r = n-j of prod (p_i-1)^{k_i}) - (-1)^n
>= A_{n,r} (prod p_i) sum over k_1+...+k_r = n of prod binom(p_i-1, k_i)/(k_i+1),
with n >= 3, A_{n,r} = binom(n+r-1, n) (n+r)! / (r! S_{n+r,r}) and S the Stirling numbers of the
second kind, for positive integers n, r, p_i. This states the special case r = 2 of that inequality
for 3 <= n <= 10 and 1 <= p_1, p_2 <= 12. Sums over k_1 + k_2 = m run over k_1 = i in [0, m] with k_2 = m - i;
all arithmetic is in the rationals, and p_i - 1 is taken after casting.
-/

namespace OMA.S_mo_75722

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- The constant A_{n,r}. -/
def A (n r : ℕ) : ℚ :=
  ((Nat.choose (n + r - 1) n : ℚ) * (Nat.factorial (n + r) : ℚ)) /
    ((Nat.factorial r : ℚ) * (stirling2 (n + r) r : ℚ))

/-- The left side for r = 2. -/
def lhs (n p q : ℕ) : ℚ :=
  (p : ℚ) * (q : ℚ) * (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j *
      ∑ i ∈ Finset.range (n - j + 1), ((p : ℚ) - 1) ^ i * ((q : ℚ) - 1) ^ (n - j - i)) - (-1 : ℚ) ^ n

/-- The right side for r = 2. -/
def rhs (n p q : ℕ) : ℚ :=
  A n 2 * ((p : ℚ) * (q : ℚ)) * ∑ i ∈ Finset.range (n + 1),
    ((Nat.choose (p - 1) i : ℚ) / ((i : ℚ) + 1)) * ((Nat.choose (q - 1) (n - i) : ℚ) / (((n - i : ℕ) : ℚ) + 1))

theorem main : ∀ n ∈ Finset.Icc 3 10, ∀ p ∈ Finset.Icc 1 12, ∀ q ∈ Finset.Icc 1 12, lhs n p q ≥ rhs n p q := by
  sorry

end OMA.S_mo_75722
