import Mathlib

/-!
# OEIS A002146: primes 7 mod 8 reach each odd class number before primes 3 mod 8

Source: https://oeis.org/A002146
`a(n)` is the smallest prime `p ≡ 7 (mod 8)` such that `Q(sqrt(-p))` has class number `2n+1`,
offset 0, terms 7, 23, 47, 71, 199, 167, 191, ... A002148(n) is the smallest prime
`p ≡ 3 (mod 8)` such that `Q(sqrt(-p))` has class number `2n+1`: 3, 59, 131, 251, 419, ...
Conjecture (Jianing Song, Jul 20 2022): `a(n) < A002148(n)` for all `n ≥ 1`.

Conventions. `Q(sqrt(-p))` has class number `h` means: some number field `K` of degree 2 over
`ℚ` containing a square root of `-p` has `NumberField.classNumber K = h` (all such fields are
isomorphic to `Q(sqrt(-p))`, so "some" and "every" agree). For each `n ≥ 1`, the conjecture asserts that both residue classes contain a prime with class
number `2n+1`, and that the least such prime congruent to 7 modulo 8 is smaller than the least
such prime congruent to 3 modulo 8. The listed terms
of both sequences were reproduced by counting reduced binary quadratic forms of discriminant
`-p`, which gives the class number of `Q(sqrt(-p))` for primes `p ≡ 3 (mod 4)`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a002146

/-- `Q(sqrt(-p))` has class number `h`. -/
def HasClassNumber (p h : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
    (∃ x : K, x ^ 2 = -(p : K)) ∧ NumberField.classNumber K = h

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ,
      IsLeast {r : ℕ | r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)} p ∧
      IsLeast {r : ℕ | r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)} q ∧
      p < q := by
  sorry

end OMA.S_oeis_a002146
