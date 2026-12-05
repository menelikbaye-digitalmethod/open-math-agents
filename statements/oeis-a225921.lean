import Mathlib

/-!
# OEIS A225921: linear recurrence conjecture

Source: https://oeis.org/A225921

Credit: @max-otc

Claim: a(n) is linearly recurrent, i.e. it satisfies a linear recurrence with constant coefficients (taken rational here) from some index on.
Conventions: offset 1, a(1) = 1, and a(2) = 14 is fixed from the listed data (the defining rule needs a(0), which is not given). For n ≥ 3, a(n) is the least k with f(a(n-1)+1)+...+f(k) > f(a(n-2)+1)+...+f(a(n-1)), where f(m) = 1/(m+6). The recurrence is required for all sufficiently large n, with some order d and some rational coefficients.
Not stated here: the comment that no recurrence of order below 50 exists.
-/

namespace OMA.S_oeis_a225921

/-- Step of the pair (a(n-1), a(n)) to (a(n), a(n+1)). -/
noncomputable def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sInf {k : ℕ | (∑ i ∈ Finset.Ioc p.1 p.2, (1 : ℚ) / ((i : ℚ) + 6)) <
      ∑ i ∈ Finset.Ioc p.2 k, (1 : ℚ) / ((i : ℚ) + 6)})

/-- Pairs (a(n+1), a(n+2)) starting from (1, 14). -/
noncomputable def pairSeq : ℕ → ℕ × ℕ
  | 0 => (1, 14)
  | n + 1 => step (pairSeq n)

/-- The sequence A225921 with offset 1 (the value at 0 is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (pairSeq (n - 1)).1

theorem main : ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n + d) : ℚ) = ∑ i : Fin d, c i * (a (n + i) : ℚ) := by
  sorry

end OMA.S_oeis_a225921
