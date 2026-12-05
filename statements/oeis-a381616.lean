import Mathlib

/-!
# OEIS A381616: existence of every run length in A381019

Source: https://oeis.org/A381616
Credit: @max-otc

Conjecture: a(n) always exists, i.e. for every n ≥ 1 the sequence A381019 contains a maximal block of exactly n
consecutive terms that are consecutive primes (each term the next prime after the previous one).
Conventions: A381019 has offset 1; `build k` lists its first k terms, most recent first. A block of length n
starting at index j ≥ 1 must be preceded by a non-link (or j = 1) and followed by a non-link.
Not stated here: the value of a(n) (the first term of the earliest such block) is not defined, only existence.
-/

namespace OMA.S_oeis_a381616

/-- The first k terms of A381019, most recent first. The next term is the least positive integer not yet
present and coprime to each of the previous min(m, n-1) terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)} :: build k

/-- A381019 (offset 1). -/
noncomputable def A (n : ℕ) : ℕ := (build n).headD 0

/-- Terms j and j+1 are primes, the second being the next prime after the first. -/
def Link (j : ℕ) : Prop :=
  Nat.Prime (A j) ∧ Nat.Prime (A (j + 1)) ∧ A j < A (j + 1) ∧
    ∀ q, A j < q → q < A (j + 1) → ¬ q.Prime

/-- A maximal block of exactly n consecutive primes starts at index j. -/
def IsRunStart (n j : ℕ) : Prop :=
  Nat.Prime (A j) ∧ (2 ≤ j → ¬ Link (j - 1)) ∧
    (∀ i, i + 1 < n → Link (j + i)) ∧ ¬ Link (j + n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j := by
  sorry

end OMA.S_oeis_a381616
