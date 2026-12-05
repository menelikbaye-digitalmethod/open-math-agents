import Mathlib

/-!
# OEIS A332878: least unused number divisible by 1 + Omega of the previous term

Source: https://oeis.org/A332878
Credit: Sudharsan Rajendiran

A332878: `a(1) = 1`; `a(n+1)` is the smallest number not yet seen in the sequence which is
divisible by `1 + Omega(a(n))`, where `Omega` (A001222) is the number of prime factors counted
with multiplicity. David James Sycamore conjectures (Feb 2020): this is a permutation of the
natural numbers in which the primes appear in their natural order; a prime `p > 2` arises as
`a(k)` if and only if `a(k-1) = 2^(p-1)`, in which case `a(k+1) = 2p`. We state all of these
as a conjunction (the open question how the prime indices continue is not a claim).

Conventions: `Omega m = (Nat.primeFactorsList m).length`. `terms k = [a(k+1), ..., a(1)]` (newest
first); `next l` is the least positive `m` not in `l` divisible by `1 + Omega` of the head of `l`
(an `sInf`; unused multiples always exist). Offset 1, `a 0` is a junk value. The permutation
claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; primes in natural order means that for `i, j ≥ 1`
with `a i`, `a j` prime and `a i < a j` we have `i < j`; the last two claims are for `k ≥ 2`.
-/

namespace OMA.S_oeis_a332878

/-- `Omega m`: the number of prime factors of `m` counted with multiplicity (A001222). -/
def Omega (m : ℕ) : ℕ := (Nat.primeFactorsList m).length

/-- The next term given the previous terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ (1 + Omega (l.headD 0)) ∣ m}

/-- `terms k = [a(k+1), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A332878(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) ∧
    (∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → (a k = p ↔ a (k - 1) = 2 ^ (p - 1))) ∧
    (∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k + 1) = 2 * p) := by
  sorry

end OMA.S_oeis_a332878
