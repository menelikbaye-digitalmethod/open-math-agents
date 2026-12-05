import Mathlib

/-!
# OEIS A369272: least unused multiple of the least prime not dividing n * a(n-1)

Source: https://oeis.org/A369272
Credit: Sudharsan Rajendiran

A369272: a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that
is a multiple of the smallest prime that does not divide n * a(n-1). The entry conjectures that
the sequence is a permutation of the positive integers (the terms are distinct by construction).

Conventions: lpnd v is the least prime not dividing v (v > 0 here). The list terms k holds
a(1), ..., a(k+1) in order; the step that appends a(n) for n = k + 2 uses n and the last entry
a(n-1). a n reads position n - 1 of terms n (a 0 = 0 is junk). We checked the definition against
the first 5000 terms of the b-file.
-/

namespace OMA.S_oeis_a369272

/-- The least prime that does not divide v. -/
noncomputable def lpnd (v : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ v}

/-- a(n) from n and the list L = [a(1), ..., a(n-1)]: the least positive m not in L that is a
multiple of lpnd (n * a(n-1)). -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ lpnd (n * L.getLastD 0) ∣ m}

/-- terms k = [a(1), ..., a(k+1)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (k + 2) (terms k)]

/-- A369272(n) for n ≥ 1 (a 0 = 0 is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: A369272 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a369272
