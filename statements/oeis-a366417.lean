import Mathlib

/-!
# OEIS A366417: A006571 at the squarefree numbers

Source: https://oeis.org/A366417
Credit: Sudharsan Rajendiran

A366417(n) = A006571(A005117(n)) (offset 1), where A005117 lists the squarefree numbers and A006571
is the expansion of `q * Product_{k >= 1} (1 - q^k)^2 (1 - q^(11 k))^2`. The entry conjectures
`a(n) = A366450(A005117(n))` (verified up to `n = 98`), where
`A366450(n) = Sum_{k=1..n} A366362(n,k) * A023900(k) / n`,
`A366362(n,k) = Sum_{y=1..n} Sum_{x=1..n} [gcd(f(x,y), n) = k]` with `f(x,y) = x^3 - x^2 - y^2 - y`,
and `A023900(k) = Product_{p prime, p | k} (1 - p)`.

Conventions: `A005117(n) = Nat.nth Squarefree (n - 1)` (so `A005117(1) = 1`). The coefficient of
`q^m` (`m >= 1`) in A006571 is the coefficient of `q^(m-1)` in the finite product over
`1 <= k <= m` (factors with larger `k` do not affect it), computed in `ℤ⟦X⟧`. The gcd is
`Int.gcd` of the integer `f(x,y)` and `n`. A366450 is computed in `ℚ` as written (the division by
`n` is exact on the data). We checked numerically that these definitions reproduce the data of
A006571, A366450 and A366417.
-/

namespace OMA.S_oeis_a366417

/-- A006571(m): the coefficient of `q^m` in `q * Product_{k >= 1} (1 - q^k)^2 (1 - q^(11 k))^2`. -/
noncomputable def A006571 (m : ℕ) : ℤ :=
  if m = 0 then 0 else
    PowerSeries.coeff (m - 1)
      (∏ k ∈ Finset.range m,
        (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
          PowerSeries ℤ)

/-- A005117(n): the `n`-th squarefree number (`n >= 1`). -/
noncomputable def A005117 (n : ℕ) : ℕ := Nat.nth Squarefree (n - 1)

/-- A366417(n) = A006571(A005117(n)). -/
noncomputable def a (n : ℕ) : ℤ := A006571 (A005117 n)

/-- `f(x,y) = x^3 - x^2 - y^2 - y`. -/
def f (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

/-- A366362(n,k): the number of `(x, y)` in `[1, n]^2` with `gcd(f(x,y), n) = k`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ => Int.gcd (f p.1 p.2) n = k)).card

/-- A023900(k) = Product_{p prime, p | k} (1 - p). -/
def A023900 (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, (1 - (p : ℤ))

/-- A366450(n) = Sum_{k=1..n} A366362(n,k) * A023900(k) / n, computed in `ℚ`. -/
def A366450 (n : ℕ) : ℚ := (∑ k ∈ Finset.Icc 1 n, (T n k : ℚ) * (A023900 k : ℚ)) / n

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = A366450 (A005117 n) := by
  sorry

end OMA.S_oeis_a366417
