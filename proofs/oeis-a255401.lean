import OMAStatements.S_oeis_a255401
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

open OMA.S_oeis_a255401
open scoped Pointwise

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255401.main) := by
  intro h
  let m := 3 * 13 * 241 * 4194559
  have hd : m.divisors = ({1,3} : Finset ℕ) * {1,13} * {1,241} * {1,4194559} := by
    change Nat.divisors (3 * 13 * 241 * 4194559) = _
    rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, (by norm_num : Nat.Prime 3).divisors,
      (by norm_num : Nat.Prime 13).divisors, (by norm_num : Nat.Prime 241).divisors,
      (by norm_num : Nat.Prime 4194559).divisors]
  exact (by decide : ¬ 16 ≤ 8) (h.2.2 ⟨m, by unfold HasDivisorDigitProperty; rw [hd]; decide⟩)
