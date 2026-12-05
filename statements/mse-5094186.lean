import Mathlib

/-!
# Differences between successive record prime gaps

Source: https://math.stackexchange.com/questions/5094186
Author: Adam Rubinson

A record is a gap that exceeds every earlier gap. The conjectures ask
whether the sequence of record sizes cannot eventually increase by exactly
two, and whether the increases between successive records are unbounded.
The first question's request for an elementary proof is methodological.
-/

namespace OMA.S_mse_5094186

noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

def IsRecord (n : ℕ) : Prop :=
  ∀ m < n, primeGap m < primeGap n

noncomputable def recordSize (n : ℕ) : ℕ :=
  primeGap (Nat.nth IsRecord n)

theorem main :
    (¬ ∃ N : ℕ, ∀ k : ℕ, recordSize (N + k) = recordSize N + 2 * k) ∧
    (∀ B N : ℕ, ∃ n ≥ N, B < recordSize (n + 1) - recordSize n) := by
  sorry

end OMA.S_mse_5094186
