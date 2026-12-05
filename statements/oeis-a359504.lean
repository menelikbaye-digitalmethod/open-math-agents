import Mathlib

/-!
# OEIS A359504: primes from the smallest subset product P with P+1 having a new prime factor

Source: https://oeis.org/A359504
Credit: Sudharsan Rajendiran

a(n) is calculated by considering in ascending order all products `P` of zero or more terms from
`{a(1..n-1)}` until finding one where `P + 1` has a prime factor not in `{a(1..n-1)}`, in which case
a(n) is the smallest such prime factor. (Sequence by Joel Brennan, Jan 03 2023.)
Conjecture (stated in the entry): for this first `P`, `P + 1` has at most one prime factor not
already in the sequence, so the requirement of taking the smallest such factor is unnecessary.

Conventions: `terms j` is the list `[a(1), ..., a(j)]` (so `terms 0 = []`). The products of zero or
more earlier terms are the products `∏ x ∈ s, x` over subsets `s` of the set of earlier terms (the
terms are distinct primes); `firstP l` is the least such product `P` for which `P + 1` has a prime
factor outside `l`. The conjecture is stated for every step `j`, i.e. for every `n = j + 1 ≥ 1`.
-/

namespace OMA.S_oeis_a359504

/-- The products of zero or more (distinct) elements of `l`. -/
def prods (l : List ℕ) : Finset ℕ := l.toFinset.powerset.image fun s => ∏ x ∈ s, x

/-- The least product `P` of earlier terms such that `P + 1` has a prime factor not in `l`. -/
noncomputable def firstP (l : List ℕ) : ℕ :=
  sInf {P | P ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ P + 1 ∧ q ∉ l}

/-- The next term: the smallest prime factor of `firstP l + 1` that is not in `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {q | q.Prime ∧ q ∣ firstP l + 1 ∧ q ∉ l}

/-- `terms j = [a(1), ..., a(j)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | j + 1 => terms j ++ [next (terms j)]

/-- A359504(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: at every step, `P + 1` (for the first suitable product `P`) has at most one prime
factor that is not among the earlier terms. -/
theorem main : ∀ j : ℕ,
    ((firstP (terms j) + 1).primeFactors.filter (fun q => q ∉ terms j)).card ≤ 1 := by
  sorry

end OMA.S_oeis_a359504
