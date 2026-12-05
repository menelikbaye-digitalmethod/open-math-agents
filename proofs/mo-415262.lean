import OMAStatements.S_mo_415262
import Mathlib

open OMA.S_mo_415262

namespace M2A

theorem sol : type_of% @OMA.S_mo_415262.main := by
  intro 𝔸 _ _ _ A B a hAB hs
  set x := A + B with hx
  have hsq : x ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hx, sq, sq, sq, add_mul, mul_add, mul_add]
    have : A * A + A * B + (B * A + B * B) = A * A + B * B + (A * B + B * A) := by abel
    rw [this, hAB, add_zero]
  have hev : ∀ k, (A ^ 2 + B ^ 2) ^ k = x ^ (2 * k) := by
    intro k; rw [← hsq, ← pow_mul]
  -- absolute summability of the terms, with the first term removed
  have hF : Summable (fun k => ‖a k • x ^ k‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_nat_add_iff 1).mpr hs)
    calc ‖a (k + 1) • x ^ (k + 1)‖ ≤ ‖a (k + 1)‖ * ‖x ^ (k + 1)‖ := norm_smul_le _ _
      _ ≤ ‖a (k + 1)‖ * ‖x‖ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos k)) (norm_nonneg _)
  have hFe : Summable (fun k => a (2 * k) • x ^ (2 * k)) :=
    Summable.of_norm (hF.comp_injective (fun i j h => by simpa using h))
  have hFo : Summable (fun k => a (2 * k + 1) • x ^ (2 * k + 1)) :=
    Summable.of_norm (hF.comp_injective (fun i j h => by simpa using h))
  -- summability of the odd series for h
  have hG : Summable (fun k => a (2 * k + 1) • (A ^ 2 + B ^ 2) ^ k) := by
    simp only [hev]
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
    · have hx0 : x = 0 := norm_eq_zero.mp h0.symm
      rw [hx0]
      apply summable_of_ne_finset_zero (s := {0})
      intro k hk
      have : k ≠ 0 := by simpa using hk
      rw [zero_pow (by omega), smul_zero]
    · have hs' : Summable (fun k => ‖a (2 * k + 1)‖ * ‖x‖ ^ (2 * k + 1)) :=
        hs.comp_injective (fun i j h => by simpa using h)
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (hs'.div_const ‖x‖)) (fun k => ?_)
      calc ‖a (2 * (k + 1) + 1) • x ^ (2 * (k + 1))‖
          ≤ ‖a (2 * (k + 1) + 1)‖ * ‖x ^ (2 * (k + 1))‖ := norm_smul_le _ _
        _ ≤ ‖a (2 * (k + 1) + 1)‖ * ‖x‖ ^ (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (norm_nonneg _)
        _ = ‖a (2 * (k + 1) + 1)‖ * ‖x‖ ^ (2 * (k + 1) + 1) / ‖x‖ := by
            rw [pow_succ]; field_simp
  have e1 : (fun k => a (2 * k) • x ^ (2 * k)) = fun k => a (2 * k) • (A ^ 2 + B ^ 2) ^ k := by
    funext k; rw [hev]
  have e2 : (fun k => a (2 * k + 1) • x ^ (2 * k + 1)) =
      fun k => x * (a (2 * k + 1) • (A ^ 2 + B ^ 2) ^ k) := by
    funext k; rw [hev, mul_smul_comm, ← pow_succ']
  have hsplit := HasSum.even_add_odd (f := fun k => a k • x ^ k) hFe.hasSum hFo.hasSum
  rw [e1, e2] at hsplit
  rw [hsplit.tsum_eq, hG.tsum_mul_left]

end M2A

theorem OMA.solution : type_of% @OMA.S_mo_415262.main := M2A.sol
