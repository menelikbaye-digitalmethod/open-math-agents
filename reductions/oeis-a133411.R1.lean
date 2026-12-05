import OMAStatements.S_oeis_a133411
import Mathlib

namespace OMA.R_oeis_a133411_R1

open OMA.S_oeis_a133411

/-- Base case: the first term of A133411 is the first term of A019505. -/
def H1 : Prop := b 1 = a 1

/-- Induction step: if a(n) occurs in A019505, so does a(n+1). -/
def H2 : Prop := ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → b m = a n →
  ∃ m' : ℕ, 1 ≤ m' ∧ b m' = a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133411.main := by
  intro h1 h2 n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, le_refl 1, h1⟩
  | succ k hk ih =>
    obtain ⟨m, hm, hbm⟩ := ih
    exact h2 k m hk hm hbm

end OMA.R_oeis_a133411_R1
