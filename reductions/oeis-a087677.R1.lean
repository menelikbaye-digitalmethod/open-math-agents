import OMAStatements.S_oeis_a087677
import Mathlib

-- Reduction oeis-a087677.R1 of A087677: b(0) = n/3, b(k) = b(0) * floor(b(k-1)); an integer is always reached.
-- Credit: @PieLord757
-- Proved here: the orbit is b(m) = n * e(m) / 3 with e(0) = 1, e(m+1) = floor(n * e(m) / 3), so b(m) is an
-- integer as soon as 3 divides n * e(m); e(m) mod 3^j depends only on n mod 3^(j+m). A kernel check over all
-- 729 residues mod 3^6 then shows an integer is reached within 5 steps in 665 of the 729 classes.
-- What is left is the 64 remaining classes mod 729: 32 with n = 1 mod 3 (H1) and 32 with n = 2 mod 3 (H2).
-- Checked by computer: every n from 6 to 10^5 reaches an integer, within 28 steps.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a087677_R1

/-- The open residue classes mod 729 with n = 1 mod 3. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
    439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

/-- The open residue classes mod 729 with n = 2 mod 3. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
    428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

/-- The rational orbit is n * e_m / 3, where e_0 = 1 and e_(m+1) = n * e_m / 3 (floor). -/
theorem orbit_eq (n m : ℕ) :
    (fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3) =
      ((n * (fun x : ℕ => n * x / 3)^[m] 1 : ℕ) : ℚ) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hf : ⌊((n * (fun x : ℕ => n * x / 3)^[m] 1 : ℕ) : ℚ) / 3⌋ =
        (((n * (fun x : ℕ => n * x / 3)^[m] 1) / 3 : ℕ) : ℤ) := by
      rw [show ((3 : ℚ)) = ((3 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
      push_cast
      rfl
    beta_reduce
    rw [hf]
    simp only [Int.cast_natCast, Nat.cast_mul]
    ring

theorem den_one (k : ℕ) (h : 3 ∣ k) : ((k : ℚ) / 3).den = 1 := by
  obtain ⟨j, rfl⟩ := h
  rw [show ((3 * j : ℕ) : ℚ) / 3 = ((j : ℕ) : ℚ) by push_cast; ring]
  exact Rat.den_natCast j

theorem div3_modEq (x y M : ℕ) (h : x ≡ y [MOD 3 * M]) : x / 3 ≡ y / 3 [MOD M] := by
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]

/-- e_m(n) mod 3^j only depends on n mod 3^(j+m). -/
theorem e_modEq (m : ℕ) : ∀ (j n n' : ℕ), n ≡ n' [MOD 3 ^ (j + m)] →
    (fun x : ℕ => n * x / 3)^[m] 1 ≡ (fun x : ℕ => n' * x / 3)^[m] 1 [MOD 3 ^ j] := by
  induction m with
  | zero => intro j n n' _; rfl
  | succ m ih =>
    intro j n n' h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : n ≡ n' [MOD 3 ^ ((j + 1) + m)] := by
      rw [show (j + 1) + m = j + (m + 1) by omega]; exact h
    have ih' := ih (j + 1) n n' h1
    have hn : n ≡ n' [MOD 3 ^ (j + 1)] :=
      Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h
    have hp := Nat.ModEq.mul hn ih'
    apply div3_modEq
    rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    exact hp

theorem table : ∀ r < 729, r % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[1] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[2] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[3] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[4] 1) % 3 = 0 ∨
    ((fun x : ℕ => r * x / 3)^[5] 1) % 3 = 0 ∨
    r ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
      439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] ∨
    r ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
      428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] := by
  decide +kernel

theorem reach (n m : ℕ) (hm : m ≤ 5) (h : ((fun x : ℕ => (n % 729) * x / 3)^[m] 1) % 3 = 0) :
    ∃ k : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[k] ((n : ℚ) / 3)).den = 1 := by
  refine ⟨m, ?_⟩
  rw [orbit_eq]
  apply den_one
  have hmod : n ≡ n % 729 [MOD 3 ^ (1 + m)] := by
    have h729 : 3 ^ (1 + m) ∣ 729 := by
      rw [show (729 : ℕ) = 3 ^ 6 by norm_num]; exact pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.of_dvd h729 (Nat.mod_modEq n 729).symm
  have he := e_modEq m 1 n (n % 729) hmod
  unfold Nat.ModEq at he
  rw [pow_one] at he
  apply Dvd.dvd.mul_left
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087677.main := by
  intro h1 h2 n hn
  have hg : ∀ k : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[k] ((n : ℚ) / 3)) =
      (OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[k] ((n : ℚ) / 3) := fun k => rfl
  simp only [← hg]
  rcases table (n % 729) (Nat.mod_lt n (by norm_num)) with
    h | h | h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    rw [orbit_eq]
    apply den_one
    simp only [Function.iterate_zero, id, mul_one]
    omega
  · exact reach n 1 (by norm_num) h
  · exact reach n 2 (by norm_num) h
  · exact reach n 3 (by norm_num) h
  · exact reach n 4 (by norm_num) h
  · exact reach n 5 (by norm_num) h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a087677_R1
