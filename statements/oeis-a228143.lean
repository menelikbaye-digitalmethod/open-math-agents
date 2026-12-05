import Mathlib

/-!
# OEIS A228143: Hankel determinants of the Apery numbers

Source: https://oeis.org/A228143
Credit: Sudharsan Rajendiran

A228143(n) is the determinant of the `(n+1) × (n+1)` Hankel-type matrix with `(i,j)`-entry
A005259(i+j), `i, j = 0..n`, where A005259 are the Apery numbers
`Sum_{k=0..n} C(n,k)^2 C(n+k,k)^2` (offset 0). Zhi-Wei Sun conjectures: `a(n)/24^n` is always a
positive integer; similarly, if `b(n)` denotes the Hankel-type determinant with entries
A005258(i+j) (A005258(n) = `Sum_{k=0..n} C(n,k)^2 C(n+k,k)`), then `b(n)/10^n` is always a
positive integer; also, if `p` is a prime with `floor(p/10)` odd and `p` not congruent to 31 or
39 modulo 40, then `p` divides `b((p-1)/2)`. We state these three claims as a conjunction. (The
separate integrality conjecture of Peter Bala for `A(x/3)^(1/8)` has been proved, and the limit
conjecture for `a(n)^(1/n^2)` is not included.)

Conventions: determinants are over `ℤ`, with the entry at `(i, j)` given by the sequence at
`i + j` computed in `ℕ` (`(i : ℕ) + (j : ℕ)`). Positive integer quotient is written
`0 < a(n)` and `24^n ∣ a(n)`.
-/

namespace OMA.S_oeis_a228143

/-- The Apery numbers A005259. -/
def apery (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2

/-- The Apery numbers A005258. -/
def apery' (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k

/-- The Hankel determinant of `f` of size `n + 1`. -/
def hankel (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin (n + 1) => (f ((i : ℕ) + (j : ℕ)) : ℤ))

theorem main :
    (∀ n : ℕ, 0 < hankel apery n ∧ (24 : ℤ) ^ n ∣ hankel apery n) ∧
    (∀ n : ℕ, 0 < hankel apery' n ∧ (10 : ℤ) ^ n ∣ hankel apery' n) ∧
    (∀ p : ℕ, p.Prime → Odd (p / 10) → p % 40 ≠ 31 → p % 40 ≠ 39 →
      (p : ℤ) ∣ hankel apery' ((p - 1) / 2)) := by
  sorry

end OMA.S_oeis_a228143
