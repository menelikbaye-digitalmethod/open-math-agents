import Mathlib

/-!
# OEIS A159708: Goldbach decompositions into primes with consecutive sexy neighbors

Source: https://oeis.org/A159708 (OEIS Foundation, CC BY-SA 4.0).

Entry A159708 counts certain pairs of primes `p < q` with `p + q = 2n`. Each of `p` and `q`
is required to belong to a pair of consecutive primes differing by `6`, while `p` and `q`
themselves are not consecutive primes. Its comment conjectures that such a pair exists for
every `n > 4093`.

Formalization notes:
* `ConsecutivePrimes x y` means that there is no prime strictly between the primes `x` and `y`.
* `IsConsecutiveSexyPair x y` additionally requires `x + 6 = y`.
* Membership in either end of such a sexy pair is allowed, matching the source's alternatives
  `p - 6, p` or `p, p + 6`.
-/

namespace OMA.S_oeis_a159708

/-- `x` and `y` are consecutive primes. -/
def ConsecutivePrimes (x y : ℕ) : Prop :=
  x.Prime ∧ y.Prime ∧ x < y ∧ ∀ z : ℕ, z.Prime → x < z → y ≤ z

/-- `x` and `y` are consecutive primes differing by six. -/
def IsConsecutiveSexyPair (x y : ℕ) : Prop :=
  ConsecutivePrimes x y ∧ x + 6 = y

/-- `x` is one end of a consecutive-prime pair differing by six. -/
def HasConsecutiveSexyNeighbor (x : ℕ) : Prop :=
  ∃ a b : ℕ, IsConsecutiveSexyPair a b ∧ (x = a ∨ x = b)

/-- Beyond the checked initial range, every `2n` has a decomposition into two nonconsecutive
primes, both of which have a consecutive sexy-prime neighbor. -/
theorem main :
    ∀ n : ℕ, 4093 < n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
        ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q := by
  sorry

end OMA.S_oeis_a159708
