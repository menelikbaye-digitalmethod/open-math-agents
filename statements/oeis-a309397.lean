import Mathlib

/-!
# A309397: `gcd(n^2, numerator(H_{n-1}))`.

Source: https://oeis.org/A309397
Name: `a(n) = gcd(n^2, A001008(n-1))` for `n > 1`, where `A001008(k)` is the
numerator of the harmonic number `H(k) = Sum_{i=1..k} 1/i`.

Conjecture: for `n > 3`, if `a(n) = n^2`, then `n` is prime.  By Wolstenholme's
theorem the converse holds for every prime `p > 3`: `p^2` divides the numerator
of `H(p-1)`, so `a(p) = p^2`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 69 listed terms
beginning `1, 3, 1, 25, 1, 49, 1, ...`, and the condition `a(n) = n^2` was
checked for `4 <= n <= 2000`, where it holds exactly for the primes `> 3`.
The body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a309397

/-- `harmonicNum m` is the numerator of the harmonic number
`H(m) = 1 + 1/2 + ... + 1/m`, written as a reduced fraction. -/
def harmonicNum (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).sum (fun i => (1 : ℚ) / (i : ℚ))).num.natAbs

/-- `a309397 n` is `gcd(n^2, numerator(H_{n-1}))`. -/
def a309397 (n : ℕ) : ℕ :=
  Nat.gcd (n ^ 2) (harmonicNum (n - 1))

/-- Conjecture: for `n > 3`, the equality `a(n) = n^2` forces `n` to be prime. -/
theorem main :
    ∀ n : ℕ, 3 < n → (a309397 n = n ^ 2 → Nat.Prime n) := by
  sorry

end OMA.S_oeis_a309397
