import Mathlib

/-!
# A375345: A gcd-recurrence sequence whose terms are conjectured prime.

Source: https://oeis.org/A375345
Name: `a(n) = b(n, n-1)` where `b(n, m) = b(n, m-1) + gcd(b(n, m-1), n-m)`
for `m > 0` with `b(n, 0) = n`.

Conjecture (Mikhail Kurkov, Aug 12 2024): every term is prime.  Vaclav
Kotesovec reports the conjecture was checked up to `n = 10^6`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 62 listed
terms beginning `3, 5, 7, 11, 11, 13, 17, 17, 19, 23, ...`; an independent
primality test found no composite term for `2 <= n <= 30000`.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a375345

/-- The auxiliary two-argument recurrence `b(n, m)` from the definition of
`A375345`: `b(n, 0) = n` and `b(n, m+1) = b(n, m) + gcd(b(n, m), n-(m+1))`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 =>
      let x := b n m
      x + Nat.gcd x (n - (m + 1))

/-- `a(n)`: the `n`-th term of A375345, obtained by running the auxiliary
recurrence for `n-1` steps starting from `n`. -/
def a375345 (n : ℕ) : ℕ := b n (n - 1)

theorem main :
    ∀ n : ℕ, 2 ≤ n → Nat.Prime (a375345 n) := by
  sorry

end OMA.S_oeis_a375345
