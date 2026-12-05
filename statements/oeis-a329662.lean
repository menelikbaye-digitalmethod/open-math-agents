import Mathlib

/-!
# OEIS A329662: first occurrence of n in A331410, strictly increasing

Source: https://oeis.org/A329662
Credit: @max-otc

Claim: a(n) > a(n-1) for all n ≥ 1, where a(n) is the position of the first occurrence of n in A331410.
Conventions: a is indexed from 0 (OEIS offset 0). A331410 is indexed from 1 (offset 1). Powers of 2 include 1 = 2^0.
Not stated here: the vague part 'a(n) ~= sqrt(5)*a(n-1)' (approximate equality, no precise asymptotic statement).
-/

namespace OMA.S_oeis_a329662

/-- One step of the map k -> k + k/p, where p is the largest prime factor of k. -/
def step (k : ℕ) : ℕ := k + k / (k.primeFactors.sup id)

/-- A331410(k): number of iterations of `step` needed to reach a power of 2, starting at k. -/
noncomputable def A331410 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ m : ℕ, step^[n] k = 2 ^ m}

/-- A329662(n): the least k ≥ 1 with A331410(k) = n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ A331410 k = n}

theorem main : ∀ n : ℕ, a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a329662
