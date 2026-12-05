import OMAStatements.S_oeis_a067016
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Ring.Commute

-- Original Lean proof by @ivillar.

open OMA.S_oeis_a067016 PowerSeries

private def c (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 4 else if n = 3 then 2 else 2 * n - 1 - n % 2

private theorem e (n : ℕ) : a n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [a, c]
    | k + 4, ih =>
      rw [a]
      refine le_antisymm (Finset.sup_le fun i _ => ?_) (le_trans ?_ (Finset.le_sup
        (f := fun i : Fin (k + 4) => a i + a (k + 3 - i)) (Finset.mem_univ ⟨(k + 3) % 2, by omega⟩)))
      all_goals
        first | have := i.isLt | simp only
        rw [ih _ (by omega), ih _ (by omega)]
        simp (disch := omega) [c] <;> split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a067016.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [e, c, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> split_ifs <;> omega
  · rw [show ((1 - X) ^ 2 * (1 + X) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 + X ^ 3 by ring]
    ext n
    simp only [map_add, map_sub, coeff_one, coeff_X_pow_mul', coeff_X_pow, coeff_X, ← map_ofNat C,
      coeff_C_mul, coeff_mk, sub_mul, add_mul, one_mul, e, c]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp
      omega
