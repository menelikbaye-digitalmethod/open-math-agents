import Mathlib

/-!
# OEIS A257313: EKG-like sequence on numbers of the form prime + 8

Source: https://oeis.org/A257313

Credit: @max-otc

Claim: the sequence n ↦ a(n) - 8 (n ≥ 1) is a permutation of the primes, i.e. a bijection from {n ≥ 1} onto the set of primes.
Conventions: offset 1, a(1)=10, a(2)=11. For n > 2, a(n) is the smallest number p+8 (p prime) not among earlier terms with gcd(a(n-1), a(n)) > 1.
The sequence is built via lists of the first n+2 terms, using sInf for the minimum.
-/

namespace OMA.S_oeis_a257313

/-- Next term given the list of terms so far: the smallest p+8 (p prime) not in the list that shares a factor with the last term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p + 8) ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 1)}

/-- `L k` is the list of the first k+2 terms. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [10, 11]
  | k + 1 => L k ++ [next (L k)]

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (L n).getD (n - 1) 0

theorem main : Set.BijOn (fun n => a n - 8) (Set.Ici 1) {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257313
