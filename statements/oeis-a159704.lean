import Mathlib

/-!
# OEIS A159704: Goldbach decompositions into cousin primes

Source: https://oeis.org/A159704 (OEIS Foundation, CC BY-SA 4.0).

Entry A159704 counts pairs of primes `p < q` with `p + q = 2n`, where each of `p` and `q`
is a member of a cousin-prime pair (a pair of primes differing by `4`). Its comment conjectures
that for `n > 5573` there is at least one such pair.

Formalization notes:
* `HasCousin x` means that `x` is prime and either `x + 4` or `x - 4` is prime. The latter
  formulation is written without truncated natural subtraction as `r + 4 = x` or `x + 4 = r`.
* The conjecture is stated as the existence of one unordered pair, using `p < q` as in the entry.
-/

namespace OMA.S_oeis_a159704

/-- `x` is a member of a cousin-prime pair. -/
def HasCousin (x : ℕ) : Prop :=
  x.Prime ∧ ∃ r : ℕ, r.Prime ∧ (x + 4 = r ∨ r + 4 = x)

/-- Beyond the checked initial range, every `2n` has a Goldbach decomposition into two
primes that both belong to cousin-prime pairs. -/
theorem main :
    ∀ n : ℕ, 5573 < n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧ HasCousin p ∧ HasCousin q := by
  sorry

end OMA.S_oeis_a159704
