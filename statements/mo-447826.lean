import Mathlib

/-!
# Using Ramanujan-type Legendrian sequences to find new formulas for 1/pi

Source: https://mathoverflow.net/questions/447826
Credit: @zarnab222-dev

This states the case 0 <= n < 40 of the source's claim that its four explicit sequences satisfy
its four recurrences. The source defines, for example,
alpha_n = (-1)^n binom(2n,n) sum_{j=0}^n (-432)^{n-j} binom(n,j) binom(3j,j) binom(6j,3j), and says the
sequences alpha, beta, gamma, delta satisfy
(n+1)^3 s_{n+1} = (2n+1)(a n^2 + a n + b) s_n - (a/2)^2 n (4n^2 - 1) s_{n-1}
with (a, b) = (1728, 744), (256, 104), (108, 42), (64, 24) respectively. Everything is in the integers;
at n = 0 the index n - 1 is truncated to 0, which is harmless because that term carries the factor n.
-/

namespace OMA.S_mo_447826

/-- The sequence alpha_n of the source. -/
def alpha (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-432 : ℤ) ^ (n - j) * ((n.choose j * (3 * j).choose j * (6 * j).choose (3 * j) : ℕ) : ℤ)

/-- The sequence beta_n of the source. -/
def beta (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-64 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (4 * j).choose (2 * j) : ℕ) : ℤ)

/-- The sequence gamma_n of the source. -/
def gamma (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-27 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (3 * j).choose j : ℕ) : ℤ)

/-- The sequence delta_n of the source. -/
def delta (n : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-16 : ℤ) ^ (n - j) * ((n.choose j * (2 * j).choose j * (2 * j).choose j : ℕ) : ℤ)

theorem main : ∀ n ∈ Finset.range 40,
    (((n : ℤ) + 1) ^ 3 * alpha (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * beta (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * gamma (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * delta (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta (n - 1)) := by
  sorry

end OMA.S_mo_447826
