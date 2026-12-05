import Mathlib

/-!
# OEIS A379810: composite runs in A381019

Source: https://oeis.org/A379810

Credit: @max-otc

Claim: for every k ≥ 1, the sequence A381019 contains k consecutive composite terms.
Conventions: A381019 has offset 1. a(n) is the least positive integer not already used that is coprime to a(n-i) for all 1 ≤ i ≤ min(a(n), n-1). The history is stored newest first.
Composite means greater than 1 and not prime, so a(1) = 1 is not composite. The run starts at an index n ≥ 1.
Not stated here: the question of when the first run of three consecutive composites occurs.
-/

namespace OMA.S_oeis_a379810

/-- Next term of A381019 given the earlier terms, newest first. -/
noncomputable def step (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ min m l.length → Nat.Coprime m (l.getD (i - 1) 0)}

/-- The first k terms of A381019, newest first. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | k + 1 => step (seqList k) :: seqList k

/-- A381019 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := step (seqList (n - 1))

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧
    ∀ i : ℕ, i < k → 1 < a (n + i) ∧ ¬ (a (n + i)).Prime := by
  sorry

end OMA.S_oeis_a379810
