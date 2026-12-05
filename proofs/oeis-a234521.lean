import OMAStatements.S_oeis_a234521
import Mathlib

/-!
OEIS A234521 as stated fails at `n = 1`. The number `1` is highly abundant (there is no smaller
positive integer), but `k 1 = 1 < 3 ^ (1 / 2) = k 2` while `2 < 1` is false, so `1` is not a
record term.
-/

open OMA.S_oeis_a234521 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234521.main) := by
  intro h
  have h1 : HighlyAbundant 1 := ⟨le_refl 1, fun m hm hlt => by omega⟩
  have h2 := (h 1 h1).2 2 (by norm_num) ?_
  · omega
  · unfold k
    have e1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    have e2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
    rw [e1, e2, Nat.cast_one, Real.one_rpow]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
