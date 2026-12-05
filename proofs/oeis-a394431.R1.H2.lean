import OMAReductions.R_oeis_a394431_R1
import Mathlib

-- Credit: @eltociear
-- At b = n/2 + 1 the digits are [n - b, 1], so ds = n - n/2. For 2 <= b <= n/2, write n = q*b + r
-- (q >= 2, r < b): ds b n = r + ds b q <= r + q < n - n/2 (b = 2: unfold one more digit; b = 3: n >= 9;
-- b >= 4: r + 2q < qb). So no base <= n/2 can be a maximizer.

namespace EltQ_oeis_a394431_R1_H2

open OMA.S_oeis_a394431

theorem ds_step (c n : ℕ) (hc : 1 < c) (hn : 0 < n) : ds c n = n % c + ds c (n / c) := by
  unfold ds; rw [Nat.digits_def' hc hn]; simp

theorem ds_big (n c : ℕ) (h1 : n / 2 + 1 ≤ c) (h2 : c < n) : ds c n = n - c + 1 := by
  have hc : 1 < c := by omega
  have hq : n / c = 1 := by
    rw [Nat.div_eq_iff (by omega)]; omega
  have hr : n % c = n - c := by
    have := Nat.div_add_mod n c; rw [hq] at this; omega
  rw [ds_step c n hc (by omega), hq, hr]
  unfold ds; rw [Nat.digits_of_lt c 1 (by omega) hc]; simp

theorem ds_small (n c : ℕ) (hn : 8 < n) (h1 : 1 < c) (h2 : c ≤ n / 2) : ds c n < n - n / 2 := by
  have hstep := ds_step c n h1 (by omega)
  have hle : ds c (n / c) ≤ n / c := Nat.digit_sum_le c (n / c)
  have hdm := Nat.div_add_mod n c
  have hrlt := Nat.mod_lt n (by omega : c > 0)
  have hq2 : 2 ≤ n / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hc2 : c = 2
  · subst hc2
    have h2' := ds_step 2 (n / 2) (by norm_num) (by omega)
    have hle2 : ds 2 (n / 2 / 2) ≤ n / 2 / 2 := Nat.digit_sum_le 2 (n / 2 / 2)
    have := Nat.mod_lt (n / 2) (by norm_num : 2 > 0)
    omega
  · by_cases hc3 : c = 3
    · subst hc3
      omega
    · have hc4 : 4 ≤ c := by omega
      have : n % c + 2 * (n / c) + 1 ≤ c * (n / c) := by nlinarith
      omega

theorem key : ∀ n : ℕ, 8 < n → ∀ m ∈ {b | maximizer n b}, (n/2+1) ≤ m := by
  intro n hn m ⟨h1, h2, hmax⟩
  by_contra hlt
  have a := hmax (n / 2 + 1) (by omega) (by omega)
  rw [ds_big n (n / 2 + 1) le_rfl (by omega)] at a
  have b := ds_small n m hn h1 (by omega)
  omega

end EltQ_oeis_a394431_R1_H2

theorem OMA.solution : OMA.R_oeis_a394431_R1.H2 := EltQ_oeis_a394431_R1_H2.key
