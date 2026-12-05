import Mathlib

/-!
# OEIS A089781: successive differences conjecture

Source: https://oeis.org/A089781

Credit: @max-otc

Claim: there is a constant C such that whenever a(k+1) - a(k) = n, then k < C * n.
Conventions: offset 1, a(1) = 1, and a(n+1) = a(n) + d, where d is the smallest positive integer
coprime to a(n) that has not already been used as a difference. C is taken in ℕ, which loses nothing
because any real bound can be replaced by a larger natural number. k ranges over k ≥ 1.
Not stated here: the request to find an estimate for C.
-/

namespace OMA.S_oeis_a089781

/-- One step: the current term and the set of used differences. Add the least unused positive
difference coprime to the current term. -/
noncomputable def step (p : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let d := sInf {d : ℕ | 0 < d ∧ Nat.Coprime d p.1 ∧ d ∉ p.2}
  (p.1 + d, insert d p.2)

/-- State after m steps, starting from the term 1 with no differences used. -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (1, ∅)
  | m + 1 => step (state m)

/-- A089781 with offset 1: a 1 = 1, a 2 = 2, a 3 = 5, a 4 = 7, ... -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1

theorem main : ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, a (k + 1) - a k = n → k < C * n := by
  sorry

end OMA.S_oeis_a089781
