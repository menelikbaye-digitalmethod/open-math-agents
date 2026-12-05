import OMAStatements.S_oeis_a004642
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
The last seven ternary positions eliminate 1330 exponent classes modulo 1458.
All seven positions are actual digits for n ≥ 16, and 2^1458 is 1 modulo 2187.
The remaining 128 classes are separated by parity.
-/

namespace OMA.R_oeis_a004642_R1

private theorem zeroDigit (i : ℕ) : ∀ N : ℕ, 3^i ≤ N → N/3^i%3=0 → 0 ∈ Nat.digits 3 N := by
  induction i with
  | zero =>
    intro N hN hz
    rw [Nat.digits_def' (by decide) (by simp only [pow_zero] at hN; omega)]
    simp only [pow_zero, Nat.div_one] at hz
    rw [hz]
    exact List.mem_cons_self
  | succ i ih =>
    intro N hN hz
    have hn : 0 < N := (Nat.pow_pos (by decide) : 0 < (3:ℕ)^(i+1)).trans_le hN
    rw [pow_succ] at hN hz
    rw [Nat.mul_comm (3^i) 3, ← Nat.div_div_eq_div_mul] at hz
    rw [Nat.digits_def' (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (N/3)
      ((Nat.le_div_iff_mul_le (by decide)).mpr hN) hz)

private theorem storedDigit (N i : ℕ) (hi : i < 7) :
    N%2187/3^i%3 = N/3^i%3 := by
  interval_cases i <;> norm_num <;> omega

private theorem periodic (n : ℕ) : 2^n % 2187 = 2^(n%1458) % 2187 := by
  have hp : (2:ℕ)^1458 ≡ 1 [MOD 2187] := by decide +kernel
  have hk : 2^(1458*(n/1458)) ≡ 1 [MOD 2187] := by
    rw [pow_mul]
    simpa only [one_pow] using hp.pow (n/1458)
  have h := (Nat.ModEq.refl (2^(n%1458))).mul hk
  rw [mul_one,← pow_add,Nat.mod_add_div] at h
  exact h


set_option maxRecDepth 24000 in
private theorem classify :
  ∀ r < 1458, (∃ j : Fin 7, 2^r%2187/3^j.val%3=0) ∨ r ∈ [22, 32, 40, 50, 86, 98, 104, 148, 190, 194, 212, 244, 248, 266, 280, 296, 364, 422, 442, 458, 472, 476, 518, 550, 562, 568, 572, 584, 638, 670, 680, 728, 730, 734, 766, 838, 874, 886, 890, 962, 994, 1012, 1022, 1036, 1048, 1054, 1076, 1120, 1124, 1156, 1162, 1184, 1214, 1238, 1268, 1324, 1336, 1360, 1372, 1376, 1394, 1414, 1430, 1444] ∨ r ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393, 405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753, 755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125, 1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] := by
  decide +kernel

def H1 : Prop := ∀ n : ℕ, 15 < n → n%1458 ∈ [22, 32, 40, 50, 86, 98, 104, 148, 190, 194, 212, 244, 248, 266, 280, 296, 364, 422, 442, 458, 472, 476, 518, 550, 562, 568, 572, 584, 638, 670, 680, 728, 730, 734, 766, 838, 874, 886, 890, 962, 994, 1012, 1022, 1036, 1048, 1054, 1076, 1120, 1124, 1156, 1162, 1184, 1214, 1238, 1268, 1324, 1336, 1360, 1372, 1376, 1394, 1414, 1430, 1444] → 0 ∈ Nat.digits 3 (2^n)

def H2 : Prop := ∀ n : ℕ, 15 < n → n%1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393, 405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753, 755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125, 1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] → 0 ∈ Nat.digits 3 (2^n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004642.main := by
  intro h1 h2 n hn
  rcases classify (n%1458) (by omega) with ⟨j,hj⟩ | h | h
  · apply zeroDigit j.val (2^n)
    · calc
        3^j.val ≤ 3^6 := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 2^16 := by decide
        _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [← storedDigit (2^n) j.val j.isLt, periodic n]
      exact hj
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a004642_R1
