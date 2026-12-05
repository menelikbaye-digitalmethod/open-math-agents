import Mathlib

/-!
# OEIS A215199: consecutive numbers of the form p*q^n

Source: https://oeis.org/A215199
Credit: Sudharsan Rajendiran

A215199(n) (offset 1) is the smallest number `k` such that `k` and `k+1` are both of the form
`p*q^n` where `p` and `q` are distinct primes. Writing `k = p*q^n` and `k+1 = r*s^n`, the entry
conjectures that `q` and `s` are either 2 or 3 for all terms. We state this conjecture. (A further,
more technical conjecture of David A. Corneth on continued fractions of `(3/2)^n` is not stated.)

Conventions: `Form n k` means `k = p * q^n` with `p ≠ q` primes. For `n = 1` such a representation
is not unique (e.g. `14 = 7*2 = 2*7`), so the conjecture is read as: some representations of `a(n)`
and `a(n)+1` have `q, s ∈ {2, 3}`. To avoid asserting existence of terms, the claim is stated for
every `n ≥ 1` for which some `k` with `Form n k ∧ Form n (k+1)` exists (then `a n` is the least one).
-/

namespace OMA.S_oeis_a215199

/-- `k = p * q^n` with `p` and `q` distinct primes. -/
def Form (n k : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ k = p * q ^ n

/-- A215199(n): the least `k` with `k` and `k+1` both of the form `p*q^n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Form n k ∧ Form n (k + 1)}

/-- Conjecture: in `a(n) = p*q^n` and `a(n)+1 = r*s^n`, the primes `q` and `s` are 2 or 3. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → (∃ k, Form n k ∧ Form n (k + 1)) →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ q ∧ r ≠ s ∧
        a n = p * q ^ n ∧ a n + 1 = r * s ^ n ∧ (q = 2 ∨ q = 3) ∧ (s = 2 ∨ s = 3) := by
  sorry

end OMA.S_oeis_a215199
