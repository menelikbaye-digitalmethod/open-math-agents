import Mathlib

/-!
# OEIS A365861: a(1) = 4; a(n) is the first unlisted semiprime k with |k - a(n-1)| and k + a(n-1) semiprime

Source: https://oeis.org/A365861
Credit: @max-otc

Conjecture: the sequence is a permutation of A001358 (the semiprimes), i.e. it is injective
and its set of values is exactly the set of semiprimes.
Conventions: offset 1; semiprime means exactly two prime factors counted with multiplicity;
|k - a(n-1)| is Nat.dist. If no valid k existed, sInf of the empty set gives 0, which is not
a semiprime, so the conjecture would fail there.
-/

namespace OMA.S_oeis_a365861

/-- Semiprime: exactly two prime factors counted with multiplicity. -/
def IsSemi (n : ℕ) : Prop := n.primeFactorsList.length = 2

/-- The list of terms a(1), ..., a(n+1). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4]
  | n + 1 =>
    terms n ++ [sInf {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)}]

/-- The sequence a(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

theorem main : Set.InjOn a (Set.Ici 1) ∧ a '' Set.Ici 1 = {k : ℕ | IsSemi k} := by
  sorry

end OMA.S_oeis_a365861
