import OMAStatements.S_oeis_a289260
import Mathlib.Tactic.IntervalCases

-- Original proof by @eliayousf.

namespace OMA.S_oeis_a289260

open PowerSeries
open scoped PowerSeries

noncomputable def Z1 : ℤ⟦X⟧ := 1 + X + X ^ 5 + X ^ 6

noncomputable def Z2 : ℤ⟦X⟧ := 1 - X - X ^ 3 - X ^ 3

noncomputable def Z3 : ℤ⟦X⟧ := (1 - X) * generatingSeries
theorem Z4 (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' f 1 n
theorem Z5 (n : ℕ) :
    signedFloor (n + 5) + signedFloor n = 8 * (-1 : ℤ) ^ (n + 5) := by
  have hd : 8 * (n + 5 + 1) / 5 = 8 * (n + 1) / 5 + 8 := by omega
  simp only [signedFloor, hd, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring
theorem Z6 (n : ℕ) :
    signedFloor (n + 6) + signedFloor (n + 5) + signedFloor (n + 1) + signedFloor n = 0 := by
  have h := Z5 (n + 1)
  have h' := Z5 n
  simp only [pow_add] at h h'
  linear_combination h + h'
theorem Z7 : Z1 * denominator = (1 - X) * Z2 := by
  have hexpand : (1 - X) * Z2 =
      (1 : ℤ⟦X⟧) - X - X + X ^ 2 - X ^ 3 - X ^ 3 + X ^ 4 + X ^ 4 := by
    unfold Z2
    ring
  rw [hexpand]
  apply PowerSeries.ext
  intro n
  simp only [Z1, add_mul, one_mul, map_add, map_sub, Z4,
    coeff_X_pow_mul', denominator, coeff_mk, coeff_one, coeff_X, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [signedFloor]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub,
      Nat.add_zero, zero_sub, neg_zero, zero_add]
    exact Z6 k
theorem Z8 : Z2 * Z3 = Z1 := by
  have hinverse : denominator * generatingSeries = 1 := by
    unfold generatingSeries
    apply mul_invOfUnit
    norm_num [denominator, signedFloor]
  unfold Z3
  linear_combination Z1 * hinverse - generatingSeries * Z7
theorem Z9 (n : ℕ) : 0 ≤ coeff n Z1 := by
  simp only [Z1, map_add, coeff_one, coeff_X, coeff_X_pow]
  split_ifs <;> norm_num
theorem Z10 (n : ℕ) : 0 < coeff n Z3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hr := congrArg (coeff n) Z8
    simp only [Z2, sub_mul, one_mul, map_sub, Z4, coeff_X_pow_mul'] at hr
    cases n with
    | zero =>
      have hzero : coeff 0 Z3 = 1 := by simpa [Z1] using hr
      omega
    | succ n =>
      have hprev := ih n n.lt_succ_self
      have hnum := Z9 (n + 1)
      rw [if_pos (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel] at hr
      split_ifs at hr with h3
      · have hthird := ih (n + 1 - 3) (by omega)
        omega
      · omega

end OMA.S_oeis_a289260

open PowerSeries OMA.S_oeis_a289260 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289260.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := Z10 (n + 1)
  simp only [Z3, sub_mul, one_mul, map_sub, Z4, Nat.add_sub_cancel] at h
  exact sub_pos.mp h
