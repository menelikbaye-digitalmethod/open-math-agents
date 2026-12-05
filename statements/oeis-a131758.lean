import Mathlib

/-!
# A131758: content of Copeland's polynomial rows

Source: https://oeis.org/A131758
Credit: @marcusbuffett

The row polynomials are `P(n,t) = Sum_{m=0..n} a(n,m) t^m` with
`a(n,m) = (-1)^n n! Sum_{k=0..m} (-1)^k C(n+1,k) Lag(n,m-k+1)`, where
`Lag(n,x) = Sum_{j=0..n} (-1)^j C(n,j) x^j / j!` is the Laguerre polynomial.

Conjecture (Tom Copeland): the greatest common divisor of the coefficients of each polynomial
is given by A060872(n)/n or, equivalently, by A038548(n), the number of divisors `d` of `n`
with `d ≤ sqrt(n)`.

The statement records that each row consists of integers (the array is an integer triangle)
and that for every `n ≥ 1` the gcd of the absolute values of the row's integer coefficients is
A038548(n).
-/

namespace OMA.S_oeis_a131758

/-- The coefficient `a(n,m)`, computed in the rationals. -/
def a (n m : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * (Nat.factorial n : ℚ) *
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ) * (∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (m - k + 1 : ℕ) ^ j /
          (Nat.factorial j : ℚ))

/-- `row` lists the coefficients `a(n,0), ..., a(n,n)` as integers. -/
def IsSourceRow (n : ℕ) (row : Fin (n + 1) → ℤ) : Prop :=
  ∀ m : Fin (n + 1), (row m : ℚ) = a n m.val

/-- The gcd of the absolute values of the coefficients. -/
def rowContent {n : ℕ} (row : Fin (n + 1) → ℤ) : ℕ :=
  Finset.univ.gcd (fun m => (row m).natAbs)

/-- A038548: the number of divisors `d` of `n` with `d * d ≤ n`. -/
def D (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => d * d ≤ n)).card

theorem main :
    (∀ n : ℕ, ∃ row : Fin (n + 1) → ℤ, IsSourceRow n row) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ row : Fin (n + 1) → ℤ,
        IsSourceRow n row → rowContent row = D n := by
  sorry

end OMA.S_oeis_a131758
