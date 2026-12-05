import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1
import Mathlib

/-!
Reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1 of step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2
(`2^n` has a ternary digit `2` for `n > 8` with `n ≡ 0, 54 (mod 162)` and the `3`-free part of
`n / 2` congruent to `4` or `7` mod `9`).
-- Credit: @loopstudioapp

Write `n = 2 j`, so `2^n = 4^j`. The order of `4` mod `3^10` is `19683 = 3^9`, so the last 10 ternary
digits of `2^n` depend only on `j mod 19683`, that is on `n mod 39366`. When the `3`-adic valuation of `n`
is at most `6`, this residue also fixes the valuation and the `3`-free part mod `9`. Of the 240 such
classes, a kernel computation shows that all but 60 already have a ternary digit `2` among the
last 10 digits. H1 lists the 60 remaining classes mod 39366; H2 is the case `3^7 ∣ n`.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1

/-- The 60 classes mod 39366 (valuation at most 6) not settled by the last 10 ternary digits. -/
def H1 : Prop := ∀ n : ℕ, 8 < n → n % 39366 ∈ ({864, 1134, 2322, 3132, 3294, 3402, 3564, 4752, 5562, 5832, 6966, 7506, 7776, 9396, 9612, 9936, 10206, 10422, 10692, 12042, 12852, 14256, 14796, 15066, 15444, 15714, 16686, 17226, 17874, 18144, 19818, 20628, 20898, 22248, 22734, 23004, 23058, 23328, 25164, 25434, 27108, 27918, 28188, 28836, 29376, 29538, 29646, 30348, 31266, 31806, 32076, 32940, 33210, 35370, 35640, 36126, 36666, 36936, 38556, 39096} : Finset ℕ) →
  2 ∈ Nat.digits 3 (2 ^ n)

/-- Exponents divisible by `3^7`. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → (n % 162 = 0 ∨ n % 162 = 54) → 3 ^ 7 ∣ n →
    (n / 2 / 3 ^ padicValNat 3 (n / 2) % 9 = 4 ∨ n / 2 / 3 ^ padicValNat 3 (n / 2) % 9 = 7) →
    2 ∈ Nat.digits 3 (2 ^ n)

lemma two_digit (i : ℕ) : ∀ x : ℕ, x / 3 ^ i % 3 = 2 → 2 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x h
    simp only [pow_zero, Nat.div_one] at h
    have hx0 : 0 < x := by omega
    rw [Nat.digits_def' (by norm_num) hx0, h]
    exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 3)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma digit_mod (x i : ℕ) (hi : i < 10) : x / 3 ^ i % 3 = x % 59049 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 59049 := by
    rw [← pow_succ, show (59049 : ℕ) = 3 ^ 10 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 59049),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 4 ^ 19683 % 59049 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 4 ^ n % 59049 = 4 ^ (n % 19683) % 59049 := by
  conv_lhs => rw [← Nat.div_add_mod n 19683, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 100000 in
lemma chk : (List.range 19683).all (fun c =>
    !(2 * c % 162 == 0 || 2 * c % 162 == 54) ||
    (List.range 7).all (fun v => v == 0 || !(c % 3 ^ v == 0 && (c / 3 ^ v % 9 == 4 || c / 3 ^ v % 9 == 7))) ||
    (List.range 10).any (fun i => 4 ^ c % 59049 / 3 ^ i % 3 == 2) ||
    decide (2 * c ∈ ({864, 1134, 2322, 3132, 3294, 3402, 3564, 4752, 5562, 5832, 6966, 7506, 7776, 9396, 9612, 9936, 10206, 10422, 10692, 12042, 12852, 14256, 14796, 15066, 15444, 15714, 16686, 17226, 17874, 18144, 19818, 20628, 20898, 22248, 22734, 23004, 23058, 23328, 25164, 25434, 27108, 27918, 28188, 28836, 29376, 29538, 29646, 30348, 31266, 31806, 32076, 32940, 33210, 35370, 35640, 36126, 36666, 36936, 38556, 39096} : Finset ℕ))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1.H2 := by
  intro h1 h2 n hn h162 hu
  by_cases c1 : n % 39366 ∈ ({864, 1134, 2322, 3132, 3294, 3402, 3564, 4752, 5562, 5832, 6966, 7506, 7776, 9396, 9612, 9936, 10206, 10422, 10692, 12042, 12852, 14256, 14796, 15066, 15444, 15714, 16686, 17226, 17874, 18144, 19818, 20628, 20898, 22248, 22734, 23004, 23058, 23328, 25164, 25434, 27108, 27918, 28188, 28836, 29376, 29538, 29646, 30348, 31266, 31806, 32076, 32940, 33210, 35370, 35640, 36126, 36666, 36936, 38556, 39096} : Finset ℕ)
  · exact h1 n hn c1
  by_cases h7 : 3 ^ 7 ∣ n
  · exact h2 n hn h162 h7 hu
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
  have hj2 : 2 * j / 2 = j := by omega
  rw [hj2] at hu
  have h3j : 3 ∣ j := by omega
  have hpow : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  rw [hpow]
  have h7j : ¬ 3 ^ 7 ∣ j := fun h => h7 (h.trans (Dvd.intro_left 2 rfl))
  have hc1 : (2 * (j % 19683) ∈ ({864, 1134, 2322, 3132, 3294, 3402, 3564, 4752, 5562, 5832, 6966, 7506, 7776, 9396, 9612, 9936, 10206, 10422, 10692, 12042, 12852, 14256, 14796, 15066, 15444, 15714, 16686, 17226, 17874, 18144, 19818, 20628, 20898, 22248, 22734, 23004, 23058, 23328, 25164, 25434, 27108, 27918, 28188, 28836, 29376, 29538, 29646, 30348, 31266, 31806, 32076, 32940, 33210, 35370, 35640, 36126, 36666, 36936, 38556, 39096} : Finset ℕ)) = False := by
    rw [show 2 * (j % 19683) = 2 * j % 39366 by omega]
    exact eq_false c1
  have hj0 : j ≠ 0 := by omega
  have hv0 : 0 < padicValNat 3 j := one_le_padicValNat_of_dvd hj0 h3j
  have hv1 : 3 ^ padicValNat 3 j ∣ j := pow_padicValNat_dvd
  have hv7 : padicValNat 3 j < 7 := by
    by_contra hc
    exact h7j ((Nat.pow_dvd_pow 3 (by omega)).trans hv1)
  have hdv : 3 ^ padicValNat 3 j ∣ 19683 := by
    rw [show (19683 : ℕ) = 3 ^ 9 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hcdiv : j % 19683 % 3 ^ padicValNat 3 j = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdv).2 hv1)
  have hd9 : 3 ^ padicValNat 3 j * 9 ∣ 19683 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, show (19683 : ℕ) = 3 ^ 9 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hq : j % 19683 / 3 ^ padicValNat 3 j % 9 = j / 3 ^ padicValNat 3 j % 9 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self j, Nat.mod_mod_of_dvd j hd9]
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (j % 19683) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hf : ((List.range 7).all (fun v => v == 0 || !(j % 19683 % 3 ^ v == 0 &&
      (j % 19683 / 3 ^ v % 9 == 4 || j % 19683 / 3 ^ v % 9 == 7)))) = false := by
    rw [List.all_eq_false]
    refine ⟨padicValNat 3 j, List.mem_range.mpr hv7, ?_⟩
    rw [hcdiv, hq]
    have hne : (padicValNat 3 j == 0) = false := by simp; omega
    rcases hu with e | e <;> simp [e, hne]
  have hm : 2 * (j % 19683) % 162 = 2 * j % 162 := by omega
  have h162' : (2 * (j % 19683) % 162 == 0 || 2 * (j % 19683) % 162 == 54) = true := by
    rw [hm]; rcases h162 with e | e <;> simp [e]
  simp only [h162', Bool.not_true, hf, Bool.false_or, hc1, decide_false, Bool.or_false,
    List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hz⟩ := h
  apply two_digit i (4 ^ j)
  rw [digit_mod _ i hi, pow_mod_red]
  exact hz

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1
