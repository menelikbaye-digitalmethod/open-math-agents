import Mathlib

/-!
# The missing index 542 in a semiprime partition sequence

Source: https://oeis.org/A395477
Conjecture: Hoang Nguyen

A partition is counted once by selecting its smaller summand. Both
summands are semiprime and must be coprime. The conjecture that the
index 542 has no value means no semiprime has exactly 542 partitions.
-/

namespace OMA.S_oeis_a395477

open Finset

def Semiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

noncomputable def partitionCount (n : ℕ) : ℕ := by
  classical
  exact ((range (n / 2 + 1)).filter fun a =>
    Semiprime a ∧ Semiprime (n - a) ∧ a.Coprime (n - a)).card

theorem main :
    ¬ ∃ n : ℕ, Semiprime n ∧ partitionCount n = 542 := by
  sorry

end OMA.S_oeis_a395477
