import Mathlib

/-!
# Primality testing using Chebyshev polynomials

Source: https://mathoverflow.net/questions/370280
Credit: @jarrettbranch

The question asks for a proof or a counterexample of the following claim:
*Let n be an odd natural number that is not a perfect square and let c be the smallest odd prime
number such that (c/n) = -1, where (·/·) denotes a Jacobi symbol. Let T_m(x) be the m-th Chebyshev
polynomial of the first kind, then n is prime iff T_n(1+√c) ≡ 1-√c (mod n).* (The asker verified it
for `n` up to `10^10`.)

Conventions:
* `T_m` is Mathlib's `Polynomial.Chebyshev.T ℤ m`. It is evaluated at `1 + √c` in the ring
  `ℤ√c = Zsqrtd c` of numbers `a + b√c`. The congruence `T_n(1+√c) ≡ 1 - √c (mod n)` holds in
  `ℤ√c / n ℤ√c`, i.e. the rational part is `≡ 1` and the `√c` part is `≡ -1 (mod n)`.
* `c` is the least odd prime with Jacobi symbol `jacobiSym c n = -1`. Such primes exist when `n` is
  odd and not a perfect square, so `sInf` is the actual minimum. Since `1` is a perfect square,
  `n ≥ 3`.
* `main` states the claim as posed (it is the "proof" alternative of the question).
-/

namespace OMA.S_mo_370280

/-- The least odd prime `c` with `(c/n) = -1`. -/
noncomputable def leastNonResidue (n : ℕ) : ℕ := sInf {c | c.Prime ∧ c ≠ 2 ∧ jacobiSym c n = -1}

/-- `T_n(1 + √c)` in `ℤ√c`. -/
noncomputable def chebyshevValue (c : ℤ) (n : ℕ) : ℤ√c :=
  Polynomial.aeval (⟨1, 1⟩ : ℤ√c) (Polynomial.Chebyshev.T ℤ n)

/-- The claim of the question: for odd non-square `n`, with `c` the least odd prime having
`(c/n) = -1`, `n` is prime iff `T_n(1 + √c) ≡ 1 - √c (mod n)`. -/
theorem main : ∀ n : ℕ, Odd n → ¬ IsSquare n →
    (n.Prime ↔ ((chebyshevValue (leastNonResidue n) n).re ≡ 1 [ZMOD n] ∧
      (chebyshevValue (leastNonResidue n) n).im ≡ -1 [ZMOD n])) := by
  sorry

end OMA.S_mo_370280
