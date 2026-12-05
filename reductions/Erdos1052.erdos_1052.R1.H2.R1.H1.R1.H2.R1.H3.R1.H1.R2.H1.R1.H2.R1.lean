import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1

/-! When 823 is the simple supplier of 103, all large suppliers of 157
force the binary exponent to be at most 19. When 313 supplies 157, a sharper
finite rectangle for the 5-leaf abundance rules out absence of 397 above
the same cutoff. The remaining source configurations both contain 397
and distinguish presence of 2539, the smallest supplier of 127.
The original tables are from @AllInStride's #62849. The forest and
telescoping bounds build on @DPS0340's #44600 and @hkvst's #50504. -/

/-! The large 157-supplier part of the case with 823 supplying 103.

The telescoping estimates and forest method are from @DPS0340's reduction
in PR #44600. The weight and short successor tables are adapted from
@AllInStride's accepted proof #62849, itself following @hkvst for the leaf
rectangle. The refined 103-supplier route uses the additional 823 row. -/

namespace FermatFiveFarSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith


theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_pow5_bound (J : ℕ) : ∀ (M : ℚ), 5 ≤ M →
    ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * M) / ((5 : ℚ) ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, ((5 : ℚ) ^ (j + 1) * M) / ((5 : ℚ) ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (5 * M) (by linarith)
    have hmul : (∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2)) *
        (M / (M - 2)) ≤ ((5 * M) / (5 * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((5 * M) / (5 * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((5 * M - 3) * (M - 2)) - 5 * M * M * (M - 3) = 2 * M * M + 6 * M := by ring
      have hpos : 0 ≤ 2 * M * M + 6 * M := by nlinarith
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem leaf5_box_bound {j0 : ℕ} (hj0 : 1 ≤ j0) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((5 : ℚ) ^ j0) / ((5 : ℚ) ^ j0 - 3) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - 1, padicValNat 5 (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q).1 * 2 * (5 ^ (key q).2 * 5 ^ j0) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv5 : padicValNat 5 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hv5]
    rw [show 2 ^ (k - 1) * 2 = 2 ^ k by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ],
      ← pow_add, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0)) /
      ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (5 ^ (key q).2 * 5 ^ j0)
    have hq2X : q + 1 = 2 * X := by rw [hqeq]; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 5 ^ (key q).2 := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 5 ^ (key q).2 * 5 ^ j0 := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (5 : ℚ) ^ ab.2 := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
      have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0 := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J, ((5 : ℚ) ^ b * (5 : ℚ) ^ j0) / ((5 : ℚ) ^ b * (5 : ℚ) ^ j0 - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (5 : ℚ) ^ b * (5 : ℚ) ^ j0 := by
        have hb : (1 : ℚ) ≤ (5 : ℚ) ^ b := one_le_pow₀ (by norm_num)
        have hj : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
          have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM5 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
    have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans (prod_range_pow5_bound J _ hM5))))

theorem leaf5_fixed_j_bound {k0 j : ℕ} (hk0 : 1 ≤ k0) (hj : 1 ≤ j) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j - 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * 5 ^ j := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * 5 ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 2 ^ (k0 - 1) * 5 ^ j := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

-- Section 2. Kept-parent lemmas (for z = 5, 3 closed).


theorem nx7_no3 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 139 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h49 (by decide))

theorem nx13_no37 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx103_no37 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx823_no3 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx31_no3 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx61_no37 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx487_no3 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx127_no3 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx19_no3 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx37_no3 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx73_no37 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    1459 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx79_no3 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 157 ∨ 631 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 79 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx157_no3 {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 313 ∨ 2511 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 157 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx313_no3 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    2503 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 313 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))



theorem smooth64 : ∀ k : Fin 64, k.val % 2 = 0 →
    (∀ f ∈ ([3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ¬ f ∣ k.val) →
    k.val ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ) := by decide

/-- A successor below 64 c of a prime c > 31 is c * k - 1 with k even and 5-smooth. -/
theorem kform {c p : ℕ} (hc : 31 < c) (hodd : c % 2 = 1) (hp : p.Prime) (hd : c ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → c ≤ f)
    (hlt : p + 1 < c * 64) :
    ∃ k ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ), p + 1 = c * k := by
  obtain ⟨k, hk⟩ := hd
  have hk64 : k < 64 := by
    by_contra h
    push Not at h
    have hmul : c * 64 ≤ c * k := Nat.mul_le_mul_left c h
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hc3 : c ∣ 3 := ⟨k, hk⟩
    have hle := Nat.le_of_dvd (by norm_num) hc3
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hkeven : k % 2 = 0 := by
    have h1 : (c * k) % 2 = 0 := by omega
    rw [Nat.mul_mod, hodd] at h1
    omega
  have hsm := smooth64 ⟨k, hk64⟩ hkeven (by
    intro f hf hfk
    have hfp : f.Prime ∧ f ≠ 2 ∧ f ≠ 5 ∧ f ≤ 31 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hdiv : f ∣ p + 1 := by rw [hk]; exact Dvd.dvd.mul_left hfk c
    have hle := least f hfp.1 hfp.2.1 (by simp [hfp.2.2.1]) hdiv
    omega)
  exact ⟨k, hsm, hk⟩

private def leafSet : Finset ℕ := {19, 79, 199, 1279, 5119, 12799, 51199, 499, 1999, 1249, 4999, 79999}

private def tailFactor : ℚ :=
  (10240/10238)*(51200/51198)*(256000/255998)*(1280000/1279998)*(3125/3122)

/-- The prime leaves 2^k 5^j - 1 in the rectangle k ≤ 11, j ≤ 4 lie in leafSet; the complement is
telescoped row by row (after @hkvst). -/
theorem five_leaves {S : Finset ℕ} {β : ℕ → ℚ}
    (pr : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*5^j)
    (hW : ∀ q ∈ leafSet, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ leafSet, β q) * tailFactor := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let k := fun q : ℕ => padicValNat 2 (q+1)
  let j := fun q : ℕ => padicValNat 5 (q+1)
  have coord (q : ℕ) (hq : q ∈ S) : 1 ≤ k q ∧ 1 ≤ j q ∧ q+1 = 2^(k q)*5^(j q) := by
    obtain ⟨a,b,ha,hb,e⟩ := form q hq
    have hk : k q = a := by
      dsimp only [k]
      rw [e, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_two.dvd_of_dvd_pow hd
          norm_num at this), add_zero]
    have hj : j q = b := by
      dsimp only [j]
      rw [e, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_five.dvd_of_dvd_pow hd
          norm_num at this), zero_add, padicValNat.prime_pow]
    exact ⟨hk ▸ ha, hj ▸ hb, by rwa [hk,hj]⟩
  let T := S.filter (fun q => j q ≤ 4)
  let A := T.filter (fun q => k q ≤ 11)
  let B := T.filter (fun q => ¬ k q ≤ 11)
  let C := S.filter (fun q => ¬ j q ≤ 4)
  have inT {q} (h : q ∈ T) : q ∈ S := (Finset.mem_filter.mp h).1
  have inA {q} (h : q ∈ A) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inB {q} (h : q ∈ B) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inC {q} (h : q ∈ C) : q ∈ S := (Finset.mem_filter.mp h).1
  have cells : ∀ a : Fin 12, ∀ b : Fin 5, 1 ≤ a.val → 1 ≤ b.val →
      let t := 2^a.val*5^b.val-1
      t ∈ leafSet ∨ ∃ d : Fin 32, 1 < d.val ∧ d.val < t ∧ d.val ∣ t := by decide +kernel
  have sub : A ⊆ leafSet := by
    intro q hq
    obtain ⟨x,lo⟩ := Finset.mem_filter.mp hq
    have hi : j q ≤ 4 := (Finset.mem_filter.mp x).2
    obtain ⟨hk,hj,eq⟩ := coord q (inA hq)
    have arg := cells ⟨k q,by omega⟩ ⟨j q,by omega⟩ hk hj
    dsimp only at arg
    rw [← eq,Nat.add_sub_cancel] at arg
    rcases arg with member | ⟨d, hd, hlt, hdvd⟩
    · exact member
    · rcases (pr q (inA hq)).eq_one_or_self_of_dvd d.val hdvd with one | same <;> omega
  have boundA : ∏ q ∈ A, β q ≤ ∏ q ∈ leafSet, β q :=
    prod_subset_one_le sub (fun q hq => (hβ q (inA hq)).1) hW
  let J : Finset ℕ := {1,2,3,4}
  let bound (d : ℕ) : ℚ := (2^11*5^d)/(2^11*5^d-2)
  have inJ : ∀ q ∈ B, j q ∈ J := by
    intro q hq
    have lo := (coord q (inB hq)).2.1
    have hi : j q ≤ 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    simp only [J,Finset.mem_insert,Finset.mem_singleton]
    omega
  have band (d : ℕ) (hd : d ∈ J) : ∏ q ∈ B.filter (fun q => j q = d), β q ≤ bound d := by
    have hd1 : 1 ≤ d := by
      simp only [J,Finset.mem_insert,Finset.mem_singleton] at hd
      omega
    apply leaf5_fixed_j_bound (k0:=12) (j:=d) (by decide) hd1
    · intro q hq; exact hβ q (inB (Finset.mem_filter.mp hq).1)
    · intro q hq
      obtain ⟨qb,eq⟩ := Finset.mem_filter.mp hq
      have large : ¬ k q ≤ 11 := (Finset.mem_filter.mp qb).2
      exact ⟨k q,by omega,by simpa [eq] using (coord q (inB qb)).2.2⟩
  have boundB : ∏ q ∈ B, β q ≤ (10240/10238)*(51200/51198)*(256000/255998)*(1280000/1279998) := by
    rw [← Finset.prod_fiberwise_of_maps_to inJ β]
    calc
      _ ≤ ∏ d ∈ J, bound d := Finset.prod_le_prod
        (fun d _ => Finset.prod_nonneg fun q hq => (hβ q (inB (Finset.mem_filter.mp hq).1)).1) band
      _ = _ := by norm_num [J,bound,Finset.prod_insert]
  have boundC : ∏ q ∈ C, β q ≤ 3125/3122 := by
    have h := leaf5_box_bound (j0:=5) (by decide) C β
      (fun q hq => hβ q (inC hq)) (fun q hq => by
        obtain ⟨hk,_,eq⟩ := coord q (inC hq)
        have high : ¬ j q ≤ 4 := (Finset.mem_filter.mp hq).2
        exact ⟨k q,j q,hk,by omega,eq⟩)
    convert h using 1 <;> norm_num
  have hB0 := Finset.prod_nonneg (fun q (hq : q ∈ B) => (hβ q (inB hq)).1)
  have hC0 := Finset.prod_nonneg (fun q (hq : q ∈ C) => (hβ q (inC hq)).1)
  have hW0 : (0:ℚ) ≤ ∏ q ∈ leafSet, β q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have hAB := mul_le_mul boundA boundB hB0 hW0
  have hABC := mul_le_mul hAB boundC hC0 (mul_nonneg hW0 (by norm_num))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => j q ≤ 4) β,
      ← Finset.prod_filter_mul_prod_filter_not T (fun q => k q ≤ 11) β]
  exact hABC.trans_eq (by dsimp [tailFactor]; ring)

theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 61 ≤ f) :
    p = 487 ∨ p = 1951 ∨ p = 3049 ∨ 3903 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 61) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 121 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 243 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 609 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 975 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1219 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 2439 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 73 ≤ f) :
    p = 1459 ∨ 4671 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 73) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 145 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 291 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 729 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1167 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 2335 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2919 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127 ≤ f) :
    p = 2539 ∨ 8127 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 127) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 253 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 507 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1015 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1269 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2031 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 4063 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5079 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx199 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199 ≤ f) :
    p = 397 ∨ p = 6367 ∨ p = 9949 ∨ 12735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 199) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3979 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 7959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 397 ≤ f) :
    p = 12703 ∨ 25407 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 397) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 793 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1587 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3175 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6351 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7939 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 15879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 487 ≤ f) :
    p = 9739 ∨ p = 15583 ∨ 31167 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 487) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 973 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1947 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3895 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4869 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7791 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 19479 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx499 {p : ℕ} (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 499 ≤ f) :
    p = 997 ∨ 31935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 499) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 1995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 997 ≤ f) :
    p = 1993 ∨ 63807 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 997) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 3987 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7975 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15951 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19939 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31903 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1249 ≤ f) :
    p = 24979 ∨ 79935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1249) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 2497 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19983 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 39967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1279 ≤ f) :
    p = 2557 ∨ p = 25579 ∨ p = 40927 ∨ p = 63949 ∨ 81855 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1279) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 5115 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20463 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 51159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1459 ≤ f) :
    p = 2917 ∨ p = 29179 ∨ p = 46687 ∨ p = 72949 ∨ 93375 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1459) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 5835 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 11671 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 14589 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 23343 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 58359 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1951 ≤ f) :
    p = 15607 ∨ p = 39019 ∨ p = 97549 ∨ 124863 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1951) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3901 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7803 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 19509 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31215 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 62431 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 78039 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1993 ≤ f) :
    127551 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1993) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3985 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7971 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15943 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19929 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31887 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39859 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63775 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79719 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1999 ≤ f) :
    p = 15991 ∨ p = 39979 ∨ 127935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7995 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 19989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31983 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 63967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2539 ≤ f) :
    p = 5077 ∨ p = 126949 ∨ 162495 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2539) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 10155 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20311 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25389 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50779 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81247 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101559 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2557 ≤ f) :
    p = 5113 ∨ p = 127849 ∨ 163647 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2557) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 10227 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20455 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40911 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81823 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102279 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2917 ≤ f) :
    186687 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2917) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 5833 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 11667 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 23335 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 29169 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 46671 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 58339 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 93343 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 116679 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 145849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3049 ≤ f) :
    p = 24391 ∨ 195135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3049) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 6097 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12195 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 30489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 48783 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 60979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 97567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 121959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 152449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 4999 ≤ f) :
    319935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 4999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 9997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5077 ≤ f) :
    324927 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5077) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10153 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20307 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40615 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50769 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81231 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101539 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 162463 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203079 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 253849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5113 ≤ f) :
    p = 40903 ∨ p = 102259 ∨ p = 255649 ∨ 327231 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5113) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10225 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20451 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 51129 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81807 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 163615 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204519 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5119 ≤ f) :
    327615 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5119) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10237 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20475 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40951 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51189 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81903 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102379 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 163807 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204759 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 6367 ≤ f) :
    p = 318349 ∨ 407487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 6367) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 12733 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25467 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50935 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63669 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101871 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127339 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203743 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 254679 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 9949 ≤ f) :
    p = 497449 ∨ 636735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 9949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 19897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 198979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 318367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 397959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12703 ≤ f) :
    p = 635149 ∨ 812991 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12703) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25405 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50811 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127029 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203247 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 254059 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 406495 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 508119 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12799 ≤ f) :
    p = 639949 ∨ 819135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12799) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25597 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51195 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102391 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204783 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15583 ≤ f) :
    p = 311659 ∨ 997311 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15583) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 31165 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62331 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 124663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 155829 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249327 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 498655 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 623319 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 779149 := by omega
    rw [h] at hp; norm_num at hp

theorem nx15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15607 ≤ f) :
    p = 499423 ∨ 998847 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15607) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 31213 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62427 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 124855 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 156069 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249711 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 312139 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 624279 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 780349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15991 ≤ f) :
    p = 31981 ∨ p = 319819 ∨ p = 511711 ∨ 1023423 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15991) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 63963 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127927 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159909 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255855 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 639639 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 24979 ≤ f) :
    p = 49957 ∨ p = 199831 ∨ 1598655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 24979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 99915 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 249789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 399663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 499579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 999159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1248949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 25579 ≤ f) :
    p = 51157 ∨ p = 511579 ∨ 1637055 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 25579) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 102315 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204631 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409263 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 818527 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 29179 ≤ f) :
    1867455 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 29179) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 58357 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 116715 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 233431 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 291789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 466863 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 583579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 933727 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1167159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1458949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 31981 ≤ f) :
    p = 255847 ∨ p = 1023391 ∨ 2046783 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 31981) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 63961 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127923 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 319809 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511695 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639619 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1279239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599049 := by omega
    rw [h] at hp; norm_num at hp

theorem nx39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39019 ≤ f) :
    p = 780379 ∨ 2497215 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 39019) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 78037 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 156075 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 312151 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 390189 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 624303 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1248607 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1560759 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1950949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39979 ≤ f) :
    p = 319831 ∨ p = 1998949 ∨ 2558655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 39979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 79957 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159915 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 399789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 40927 ≤ f) :
    p = 81853 ∨ p = 2046349 ∨ 2619327 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 40927) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 163707 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 327415 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409269 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 654831 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818539 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1309663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637079 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 46687 ≤ f) :
    p = 933739 ∨ 2987967 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 46687) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 93373 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 186747 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 373495 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 466869 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 746991 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1493983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1867479 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2334349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 49957 ≤ f) :
    p = 2497849 ∨ 3197247 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 49957) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 99913 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199827 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 399655 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 499569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799311 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 999139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1598623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1998279 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51157 ≤ f) :
    3274047 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 51157) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 102313 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204627 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409255 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818511 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637023 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046279 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2557849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51199 ≤ f) :
    p = 102397 ∨ 3276735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 51199) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 204795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 63949 ≤ f) :
    p = 511591 ∨ p = 3197449 ∨ 4092735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 63949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 127897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255795 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 639489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2557959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 79999 ≤ f) :
    p = 3999949 ∨ 5119935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 79999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 159997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 319995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3199959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 81853 ≤ f) :
    5238591 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 81853) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 163705 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 327411 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 654823 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818529 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1309647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637059 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2619295 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3274119 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4092649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 97549 ≤ f) :
    p = 1950979 ∨ 6243135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 97549) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 195097 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 390195 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 780391 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 975489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1560783 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 3121567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3901959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4877449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 102397 ≤ f) :
    p = 204793 ∨ 6553407 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 102397) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 409587 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819175 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638351 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047939 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3276703 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4095879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5119849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 126949 ≤ f) :
    8124735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 126949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 253897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 507795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1015591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1269489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2031183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2538979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4062367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5077959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6347449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127849 ≤ f) :
    8182335 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 127849) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 255697 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511395 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1022791 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2045583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2556979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4091167 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5113959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6392449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199831 ≤ f) :
    12789183 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 199831) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 399661 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799323 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1598647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1998309 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3197295 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3996619 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6394591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7993239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9991549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 204793 ≤ f) :
    13106751 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 204793) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 409585 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819171 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638343 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047929 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3276687 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4095859 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6553375 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8191719 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10239649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 319831 ≤ f) :
    p = 6396619 ∨ 20469183 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 319831) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 639661 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279323 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2558647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3198309 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5117295 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 10234591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12793239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15991549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 497449 ≤ f) :
    p = 9948979 ∨ 31836735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 497449) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 994897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1989795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3979591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4974489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7959183 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 15918367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19897959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24872449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511579 ≤ f) :
    p = 16370527 ∨ 32741055 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511579) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023157 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046315 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4092631 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5115789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185263 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231579 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20463159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25578949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511591 ≤ f) :
    p = 4092727 ∨ 32741823 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511591) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023181 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046363 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 5115909 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185455 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231819 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 16370911 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20463639 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25579549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511711 ≤ f) :
    32749503 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511711) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023421 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046843 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4093687 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5117109 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8187375 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10234219 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 16374751 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20468439 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25585549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 639949 ≤ f) :
    p = 12798979 ∨ 40956735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 639949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1279897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5119591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6399489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10239183 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20478367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25597959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31997449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2046349 ≤ f) :
    p = 16370791 ∨ 130966335 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2046349) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 4092697 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185395 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20463489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 32741583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40926979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 65483167 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81853959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102317449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3197449 ≤ f) :
    p = 25579591 ∨ 204636735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3197449) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 6394897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12789795 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 31974489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51159183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63948979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102318367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127897959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159872449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3999949 ≤ f) :
    255996735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3999949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 7999897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15999795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31999591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39999489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63999183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79998979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127998367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159997959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199997449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12798979 ≤ f) :
    p = 639948949 ∨ 819134655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12798979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25597957 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51195915 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102391831 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127989789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204783663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255979579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409567327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511959159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx823_tight {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 823 ≤ f) :
    41149 ≤ p := by
  by_contra! small
  obtain ⟨k, hk, hpk⟩ := kform (c := 823) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : p = 1645 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 3291 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 6583 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 8229 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 13167 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 16459 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 26335 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 32919 := by omega
    rw [heq] at hp; norm_num at hp
  · omega

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 4/3 else
  if p = 7 then 12800/10287 else
  if p = 13 then 11200/10287 else
  if p = 19 then 54851461813/50000000000 else
  if p = 31 then 1051550626413/1000000000000 else
  if p = 37 then 1042177774447/1000000000000 else
  if p = 61 then 1018689669337/1000000000000 else
  if p = 73 then 50737602177/50000000000 else
  if p = 79 then 203902827559/200000000000 else
  if p = 103 then 10400/10287 else
  if p = 127 then 40339031041/40000000000 else
  if p = 157 then 3932696137/3906250000 else
  if p = 199 then 503819582209/500000000000 else
  if p = 397 then 200520193719/200000000000 else
  if p = 487 then 1002259190799/1000000000000 else
  if p = 823 then 10300/10287 else
  if p = 499 then 501764014113/500000000000 else
  if p = 997 then 1001520972169/1000000000000 else
  if p = 1249 then 1000861541617/1000000000000 else
  if p = 1279 then 100141802357/100000000000 else
  if p = 1459 then 500519589043/500000000000 else
  if p = 1951 then 125072583907/125000000000 else
  if p = 1993 then 50025872207/50000000000 else
  if p = 1999 then 1000601924597/1000000000000 else
  if p = 2539 then 62537316189/62500000000 else
  if p = 2557 then 1000635665739/1000000000000 else
  if p = 2917 then 1000353534813/1000000000000 else
  if p = 3049 then 1000410004101/1000000000000 else
  if p = 4999 then 250051573137/250000000000 else
  if p = 5077 then 1000203123173/1000000000000 else
  if p = 5113 then 1000244486823/1000000000000 else
  if p = 5119 then 1000201456593/1000000000000 else
  if p = 6367 then 50008167163/50000000000 else
  if p = 9949 then 25002591349/25000000000 else
  if p = 12703 then 1000081870683/1000000000000 else
  if p = 12799 then 500040286449/500000000000 else
  if p = 15583 then 1000070590199/1000000000000 else
  if p = 15607 then 1000068078699/1000000000000 else
  if p = 15991 then 500050811817/500000000000 else
  if p = 24979 then 1000060852383/1000000000000 else
  if p = 25579 then 500029626951/500000000000 else
  if p = 29179 then 1000035342237/1000000000000 else
  if p = 31981 then 1000039086013/1000000000000 else
  if p = 39019 then 1000028191467/1000000000000 else
  if p = 39979 then 125003556567/125000000000 else
  if p = 40927 then 500018516433/500000000000 else
  if p = 46687 then 500011780607/500000000000 else
  if p = 49957 then 1000020817921/1000000000000 else
  if p = 51157 then 62501259909/62500000000 else
  if p = 51199 then 62502145841/62500000000 else
  if p = 63949 then 50000904043/50000000000 else
  if p = 79999 then 125001611349/125000000000 else
  if p = 81853 then 100001259881/100000000000 else
  if p = 97549 then 250002819099/250000000000 else
  if p = 102397 then 200002960307/200000000000 else
  if p = 126949 then 1000008123343/1000000000000 else
  if p = 127849 then 1000008066159/1000000000000 else
  if p = 199831 then 250001290153/250000000000 else
  if p = 204793 then 500002517787/500000000000 else
  if p = 319831 then 500001719659/500000000000 else
  if p = 497449 then 1000002211283/1000000000000 else
  if p = 511579 then 125000259613/125000000000 else
  if p = 511591 then 6250015271/6250000000 else
  if p = 511711 then 500001007649/500000000000 else
  if p = 639949 then 500000821941/500000000000 else
  if p = 2046349 then 200000122169/200000000000 else
  if p = 3197449 then 1000000390937/1000000000000 else
  if p = 3999949 then 125000032227/125000000000 else
  if p = 12798979 then 1000000081257/1000000000000 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxHeartbeats 2000000 in
theorem shape {p : ℕ} (hp : p.Prime) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases special : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨ p = 103 ∨ p = 127 ∨ p = 157 ∨ p = 199 ∨ p = 397 ∨ p = 487 ∨ p = 823 ∨ p = 499 ∨ p = 997 ∨ p = 1249 ∨ p = 1279 ∨ p = 1459 ∨ p = 1951 ∨ p = 1993 ∨ p = 1999 ∨ p = 2539 ∨ p = 2557 ∨ p = 2917 ∨ p = 3049 ∨ p = 4999 ∨ p = 5077 ∨ p = 5113 ∨ p = 5119 ∨ p = 6367 ∨ p = 9949 ∨ p = 12703 ∨ p = 12799 ∨ p = 15583 ∨ p = 15607 ∨ p = 15991 ∨ p = 24979 ∨ p = 25579 ∨ p = 29179 ∨ p = 31981 ∨ p = 39019 ∨ p = 39979 ∨ p = 40927 ∨ p = 46687 ∨ p = 49957 ∨ p = 51157 ∨ p = 51199 ∨ p = 63949 ∨ p = 79999 ∨ p = 81853 ∨ p = 97549 ∨ p = 102397 ∨ p = 126949 ∨ p = 127849 ∨ p = 199831 ∨ p = 204793 ∨ p = 319831 ∨ p = 497449 ∨ p = 511579 ∨ p = 511591 ∨ p = 511711 ∨ p = 639949 ∨ p = 2046349 ∨ p = 3197449 ∨ p = 3999949 ∨ p = 12798979
  · rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · push Not at special
    obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := special
    simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979]
    exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxHeartbeats 2000000 in
theorem special_of_ne {c : ℕ} (different : weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1)) :
    c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 19 ∨ c = 31 ∨ c = 37 ∨ c = 61 ∨ c = 73 ∨ c = 79 ∨ c = 103 ∨ c = 127 ∨ c = 157 ∨ c = 199 ∨ c = 397 ∨ c = 487 ∨ c = 823 ∨ c = 499 ∨ c = 997 ∨ c = 1249 ∨ c = 1279 ∨ c = 1459 ∨ c = 1951 ∨ c = 1993 ∨ c = 1999 ∨ c = 2539 ∨ c = 2557 ∨ c = 2917 ∨ c = 3049 ∨ c = 4999 ∨ c = 5077 ∨ c = 5113 ∨ c = 5119 ∨ c = 6367 ∨ c = 9949 ∨ c = 12703 ∨ c = 12799 ∨ c = 15583 ∨ c = 15607 ∨ c = 15991 ∨ c = 24979 ∨ c = 25579 ∨ c = 29179 ∨ c = 31981 ∨ c = 39019 ∨ c = 39979 ∨ c = 40927 ∨ c = 46687 ∨ c = 49957 ∨ c = 51157 ∨ c = 51199 ∨ c = 63949 ∨ c = 79999 ∨ c = 81853 ∨ c = 97549 ∨ c = 102397 ∨ c = 126949 ∨ c = 127849 ∨ c = 199831 ∨ c = 204793 ∨ c = 319831 ∨ c = 497449 ∨ c = 511579 ∨ c = 511591 ∨ c = 511711 ∨ c = 639949 ∨ c = 2046349 ∨ c = 3197449 ∨ c = 3999949 ∨ c = 12798979 := by
  by_contra h
  push Not at h
  obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := h
  exact different (by simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979])

theorem adv61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 61 ≤ f) :
    (1 + 1/((61 : ℕ) : ℚ)) * weight p ≤ weight 61 := by
  have upper := (shape hp).2
  rcases nx61 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=61) (N:=3903) (by norm_num) far upper (by norm_num [weight])

theorem adv73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 73 ≤ f) :
    (1 + 1/((73 : ℕ) : ℚ)) * weight p ≤ weight 73 := by
  have upper := (shape hp).2
  rcases nx73 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=73) (N:=4671) (by norm_num) far upper (by norm_num [weight])

theorem adv127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127 ≤ f) :
    (1 + 1/((127 : ℕ) : ℚ)) * weight p ≤ weight 127 := by
  have upper := (shape hp).2
  rcases nx127 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=127) (N:=8127) (by norm_num) far upper (by norm_num [weight])

theorem adv199 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199 ≤ f) :
    (1 + 1/((199 : ℕ) : ℚ)) * weight p ≤ weight 199 := by
  have upper := (shape hp).2
  rcases nx199 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=199) (N:=12735) (by norm_num) far upper (by norm_num [weight])

theorem adv397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 397 ≤ f) :
    (1 + 1/((397 : ℕ) : ℚ)) * weight p ≤ weight 397 := by
  have upper := (shape hp).2
  rcases nx397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=397) (N:=25407) (by norm_num) far upper (by norm_num [weight])

theorem adv487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 487 ≤ f) :
    (1 + 1/((487 : ℕ) : ℚ)) * weight p ≤ weight 487 := by
  have upper := (shape hp).2
  rcases nx487 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=487) (N:=31167) (by norm_num) far upper (by norm_num [weight])

theorem adv499 {p : ℕ} (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 499 ≤ f) :
    (1 + 1/((499 : ℕ) : ℚ)) * weight p ≤ weight 499 := by
  have upper := (shape hp).2
  rcases nx499 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=499) (N:=31935) (by norm_num) far upper (by norm_num [weight])

theorem adv997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 997 ≤ f) :
    (1 + 1/((997 : ℕ) : ℚ)) * weight p ≤ weight 997 := by
  have upper := (shape hp).2
  rcases nx997 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=997) (N:=63807) (by norm_num) far upper (by norm_num [weight])

theorem adv1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1249 ≤ f) :
    (1 + 1/((1249 : ℕ) : ℚ)) * weight p ≤ weight 1249 := by
  have upper := (shape hp).2
  rcases nx1249 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=1249) (N:=79935) (by norm_num) far upper (by norm_num [weight])

theorem adv1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1279 ≤ f) :
    (1 + 1/((1279 : ℕ) : ℚ)) * weight p ≤ weight 1279 := by
  have upper := (shape hp).2
  rcases nx1279 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1279) (N:=81855) (by norm_num) far upper (by norm_num [weight])

theorem adv1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1459 ≤ f) :
    (1 + 1/((1459 : ℕ) : ℚ)) * weight p ≤ weight 1459 := by
  have upper := (shape hp).2
  rcases nx1459 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1459) (N:=93375) (by norm_num) far upper (by norm_num [weight])

theorem adv1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1951 ≤ f) :
    (1 + 1/((1951 : ℕ) : ℚ)) * weight p ≤ weight 1951 := by
  have upper := (shape hp).2
  rcases nx1951 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1951) (N:=124863) (by norm_num) far upper (by norm_num [weight])

theorem adv1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1993 ≤ f) :
    (1 + 1/((1993 : ℕ) : ℚ)) * weight p ≤ weight 1993 := by
  have upper := (shape hp).2
  rcases nx1993 hp hd least with far
  · exact far_step (c:=1993) (N:=127551) (by norm_num) far upper (by norm_num [weight])

theorem adv1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1999 ≤ f) :
    (1 + 1/((1999 : ℕ) : ℚ)) * weight p ≤ weight 1999 := by
  have upper := (shape hp).2
  rcases nx1999 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1999) (N:=127935) (by norm_num) far upper (by norm_num [weight])

theorem adv2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2539 ≤ f) :
    (1 + 1/((2539 : ℕ) : ℚ)) * weight p ≤ weight 2539 := by
  have upper := (shape hp).2
  rcases nx2539 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2539) (N:=162495) (by norm_num) far upper (by norm_num [weight])

theorem adv2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2557 ≤ f) :
    (1 + 1/((2557 : ℕ) : ℚ)) * weight p ≤ weight 2557 := by
  have upper := (shape hp).2
  rcases nx2557 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2557) (N:=163647) (by norm_num) far upper (by norm_num [weight])

theorem adv2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2917 ≤ f) :
    (1 + 1/((2917 : ℕ) : ℚ)) * weight p ≤ weight 2917 := by
  have upper := (shape hp).2
  rcases nx2917 hp hd least with far
  · exact far_step (c:=2917) (N:=186687) (by norm_num) far upper (by norm_num [weight])

theorem adv3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3049 ≤ f) :
    (1 + 1/((3049 : ℕ) : ℚ)) * weight p ≤ weight 3049 := by
  have upper := (shape hp).2
  rcases nx3049 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3049) (N:=195135) (by norm_num) far upper (by norm_num [weight])

theorem adv4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 4999 ≤ f) :
    (1 + 1/((4999 : ℕ) : ℚ)) * weight p ≤ weight 4999 := by
  have upper := (shape hp).2
  rcases nx4999 hp hd least with far
  · exact far_step (c:=4999) (N:=319935) (by norm_num) far upper (by norm_num [weight])

theorem adv5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5077 ≤ f) :
    (1 + 1/((5077 : ℕ) : ℚ)) * weight p ≤ weight 5077 := by
  have upper := (shape hp).2
  rcases nx5077 hp hd least with far
  · exact far_step (c:=5077) (N:=324927) (by norm_num) far upper (by norm_num [weight])

theorem adv5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5113 ≤ f) :
    (1 + 1/((5113 : ℕ) : ℚ)) * weight p ≤ weight 5113 := by
  have upper := (shape hp).2
  rcases nx5113 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=5113) (N:=327231) (by norm_num) far upper (by norm_num [weight])

theorem adv5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5119 ≤ f) :
    (1 + 1/((5119 : ℕ) : ℚ)) * weight p ≤ weight 5119 := by
  have upper := (shape hp).2
  rcases nx5119 hp hd least with far
  · exact far_step (c:=5119) (N:=327615) (by norm_num) far upper (by norm_num [weight])

theorem adv6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 6367 ≤ f) :
    (1 + 1/((6367 : ℕ) : ℚ)) * weight p ≤ weight 6367 := by
  have upper := (shape hp).2
  rcases nx6367 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=6367) (N:=407487) (by norm_num) far upper (by norm_num [weight])

theorem adv9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 9949 ≤ f) :
    (1 + 1/((9949 : ℕ) : ℚ)) * weight p ≤ weight 9949 := by
  have upper := (shape hp).2
  rcases nx9949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=9949) (N:=636735) (by norm_num) far upper (by norm_num [weight])

theorem adv12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12703 ≤ f) :
    (1 + 1/((12703 : ℕ) : ℚ)) * weight p ≤ weight 12703 := by
  have upper := (shape hp).2
  rcases nx12703 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12703) (N:=812991) (by norm_num) far upper (by norm_num [weight])

theorem adv12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12799 ≤ f) :
    (1 + 1/((12799 : ℕ) : ℚ)) * weight p ≤ weight 12799 := by
  have upper := (shape hp).2
  rcases nx12799 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12799) (N:=819135) (by norm_num) far upper (by norm_num [weight])

theorem adv15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15583 ≤ f) :
    (1 + 1/((15583 : ℕ) : ℚ)) * weight p ≤ weight 15583 := by
  have upper := (shape hp).2
  rcases nx15583 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15583) (N:=997311) (by norm_num) far upper (by norm_num [weight])

theorem adv15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15607 ≤ f) :
    (1 + 1/((15607 : ℕ) : ℚ)) * weight p ≤ weight 15607 := by
  have upper := (shape hp).2
  rcases nx15607 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15607) (N:=998847) (by norm_num) far upper (by norm_num [weight])

theorem adv15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15991 ≤ f) :
    (1 + 1/((15991 : ℕ) : ℚ)) * weight p ≤ weight 15991 := by
  have upper := (shape hp).2
  rcases nx15991 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=15991) (N:=1023423) (by norm_num) far upper (by norm_num [weight])

theorem adv24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 24979 ≤ f) :
    (1 + 1/((24979 : ℕ) : ℚ)) * weight p ≤ weight 24979 := by
  have upper := (shape hp).2
  rcases nx24979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=24979) (N:=1598655) (by norm_num) far upper (by norm_num [weight])

theorem adv25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 25579 ≤ f) :
    (1 + 1/((25579 : ℕ) : ℚ)) * weight p ≤ weight 25579 := by
  have upper := (shape hp).2
  rcases nx25579 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=25579) (N:=1637055) (by norm_num) far upper (by norm_num [weight])

theorem adv29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 29179 ≤ f) :
    (1 + 1/((29179 : ℕ) : ℚ)) * weight p ≤ weight 29179 := by
  have upper := (shape hp).2
  rcases nx29179 hp hd least with far
  · exact far_step (c:=29179) (N:=1867455) (by norm_num) far upper (by norm_num [weight])

theorem adv31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 31981 ≤ f) :
    (1 + 1/((31981 : ℕ) : ℚ)) * weight p ≤ weight 31981 := by
  have upper := (shape hp).2
  rcases nx31981 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=31981) (N:=2046783) (by norm_num) far upper (by norm_num [weight])

theorem adv39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39019 ≤ f) :
    (1 + 1/((39019 : ℕ) : ℚ)) * weight p ≤ weight 39019 := by
  have upper := (shape hp).2
  rcases nx39019 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=39019) (N:=2497215) (by norm_num) far upper (by norm_num [weight])

theorem adv39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39979 ≤ f) :
    (1 + 1/((39979 : ℕ) : ℚ)) * weight p ≤ weight 39979 := by
  have upper := (shape hp).2
  rcases nx39979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=39979) (N:=2558655) (by norm_num) far upper (by norm_num [weight])

theorem adv40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 40927 ≤ f) :
    (1 + 1/((40927 : ℕ) : ℚ)) * weight p ≤ weight 40927 := by
  have upper := (shape hp).2
  rcases nx40927 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=40927) (N:=2619327) (by norm_num) far upper (by norm_num [weight])

theorem adv46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 46687 ≤ f) :
    (1 + 1/((46687 : ℕ) : ℚ)) * weight p ≤ weight 46687 := by
  have upper := (shape hp).2
  rcases nx46687 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=46687) (N:=2987967) (by norm_num) far upper (by norm_num [weight])

theorem adv49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 49957 ≤ f) :
    (1 + 1/((49957 : ℕ) : ℚ)) * weight p ≤ weight 49957 := by
  have upper := (shape hp).2
  rcases nx49957 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=49957) (N:=3197247) (by norm_num) far upper (by norm_num [weight])

theorem adv51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51157 ≤ f) :
    (1 + 1/((51157 : ℕ) : ℚ)) * weight p ≤ weight 51157 := by
  have upper := (shape hp).2
  rcases nx51157 hp hd least with far
  · exact far_step (c:=51157) (N:=3274047) (by norm_num) far upper (by norm_num [weight])

theorem adv51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51199 ≤ f) :
    (1 + 1/((51199 : ℕ) : ℚ)) * weight p ≤ weight 51199 := by
  have upper := (shape hp).2
  rcases nx51199 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=51199) (N:=3276735) (by norm_num) far upper (by norm_num [weight])

theorem adv63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 63949 ≤ f) :
    (1 + 1/((63949 : ℕ) : ℚ)) * weight p ≤ weight 63949 := by
  have upper := (shape hp).2
  rcases nx63949 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=63949) (N:=4092735) (by norm_num) far upper (by norm_num [weight])

theorem adv79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 79999 ≤ f) :
    (1 + 1/((79999 : ℕ) : ℚ)) * weight p ≤ weight 79999 := by
  have upper := (shape hp).2
  rcases nx79999 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=79999) (N:=5119935) (by norm_num) far upper (by norm_num [weight])

theorem adv81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 81853 ≤ f) :
    (1 + 1/((81853 : ℕ) : ℚ)) * weight p ≤ weight 81853 := by
  have upper := (shape hp).2
  rcases nx81853 hp hd least with far
  · exact far_step (c:=81853) (N:=5238591) (by norm_num) far upper (by norm_num [weight])

theorem adv97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 97549 ≤ f) :
    (1 + 1/((97549 : ℕ) : ℚ)) * weight p ≤ weight 97549 := by
  have upper := (shape hp).2
  rcases nx97549 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=97549) (N:=6243135) (by norm_num) far upper (by norm_num [weight])

theorem adv102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 102397 ≤ f) :
    (1 + 1/((102397 : ℕ) : ℚ)) * weight p ≤ weight 102397 := by
  have upper := (shape hp).2
  rcases nx102397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=102397) (N:=6553407) (by norm_num) far upper (by norm_num [weight])

theorem adv126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 126949 ≤ f) :
    (1 + 1/((126949 : ℕ) : ℚ)) * weight p ≤ weight 126949 := by
  have upper := (shape hp).2
  rcases nx126949 hp hd least with far
  · exact far_step (c:=126949) (N:=8124735) (by norm_num) far upper (by norm_num [weight])

theorem adv127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127849 ≤ f) :
    (1 + 1/((127849 : ℕ) : ℚ)) * weight p ≤ weight 127849 := by
  have upper := (shape hp).2
  rcases nx127849 hp hd least with far
  · exact far_step (c:=127849) (N:=8182335) (by norm_num) far upper (by norm_num [weight])

theorem adv199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199831 ≤ f) :
    (1 + 1/((199831 : ℕ) : ℚ)) * weight p ≤ weight 199831 := by
  have upper := (shape hp).2
  rcases nx199831 hp hd least with far
  · exact far_step (c:=199831) (N:=12789183) (by norm_num) far upper (by norm_num [weight])

theorem adv204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 204793 ≤ f) :
    (1 + 1/((204793 : ℕ) : ℚ)) * weight p ≤ weight 204793 := by
  have upper := (shape hp).2
  rcases nx204793 hp hd least with far
  · exact far_step (c:=204793) (N:=13106751) (by norm_num) far upper (by norm_num [weight])

theorem adv319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 319831 ≤ f) :
    (1 + 1/((319831 : ℕ) : ℚ)) * weight p ≤ weight 319831 := by
  have upper := (shape hp).2
  rcases nx319831 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=319831) (N:=20469183) (by norm_num) far upper (by norm_num [weight])

theorem adv497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 497449 ≤ f) :
    (1 + 1/((497449 : ℕ) : ℚ)) * weight p ≤ weight 497449 := by
  have upper := (shape hp).2
  rcases nx497449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=497449) (N:=31836735) (by norm_num) far upper (by norm_num [weight])

theorem adv511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511579 ≤ f) :
    (1 + 1/((511579 : ℕ) : ℚ)) * weight p ≤ weight 511579 := by
  have upper := (shape hp).2
  rcases nx511579 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511579) (N:=32741055) (by norm_num) far upper (by norm_num [weight])

theorem adv511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511591 ≤ f) :
    (1 + 1/((511591 : ℕ) : ℚ)) * weight p ≤ weight 511591 := by
  have upper := (shape hp).2
  rcases nx511591 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511591) (N:=32741823) (by norm_num) far upper (by norm_num [weight])

theorem adv511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511711 ≤ f) :
    (1 + 1/((511711 : ℕ) : ℚ)) * weight p ≤ weight 511711 := by
  have upper := (shape hp).2
  rcases nx511711 hp hd least with far
  · exact far_step (c:=511711) (N:=32749503) (by norm_num) far upper (by norm_num [weight])

theorem adv639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 639949 ≤ f) :
    (1 + 1/((639949 : ℕ) : ℚ)) * weight p ≤ weight 639949 := by
  have upper := (shape hp).2
  rcases nx639949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=639949) (N:=40956735) (by norm_num) far upper (by norm_num [weight])

theorem adv2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2046349 ≤ f) :
    (1 + 1/((2046349 : ℕ) : ℚ)) * weight p ≤ weight 2046349 := by
  have upper := (shape hp).2
  rcases nx2046349 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=2046349) (N:=130966335) (by norm_num) far upper (by norm_num [weight])

theorem adv3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3197449 ≤ f) :
    (1 + 1/((3197449 : ℕ) : ℚ)) * weight p ≤ weight 3197449 := by
  have upper := (shape hp).2
  rcases nx3197449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3197449) (N:=204636735) (by norm_num) far upper (by norm_num [weight])

theorem adv3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3999949 ≤ f) :
    (1 + 1/((3999949 : ℕ) : ℚ)) * weight p ≤ weight 3999949 := by
  have upper := (shape hp).2
  rcases nx3999949 hp hd least with far
  · exact far_step (c:=3999949) (N:=255996735) (by norm_num) far upper (by norm_num [weight])

theorem adv12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12798979 ≤ f) :
    (1 + 1/((12798979 : ℕ) : ℚ)) * weight p ≤ weight 12798979 := by
  have upper := (shape hp).2
  rcases nx12798979 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12798979) (N:=819134655) (by norm_num) far upper (by norm_num [weight])

set_option maxHeartbeats 2000000 in
theorem advance {P : Finset ℕ} {p c : ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (different : weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1))
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → v = 823)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → 5023 ≤ v) :
    (1 + 1/(c : ℚ)) * weight p ≤ weight c := by
  have upper := (shape hp).2
  rcases special_of_ne different with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 hd).elim
  · rcases nx7_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=7) (N:=97) (by norm_num) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by norm_num) (by norm_num) (by decide) h
      omega
    rcases nx13_no37 hp hd h3 no7 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=13) (N:=337) (by norm_num) far upper (by norm_num [weight])
  · rcases nx19_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=19) (N:=151) (by norm_num) far upper (by norm_num [weight])
  · rcases nx31_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=31) (N:=433) (by norm_num) far upper (by norm_num [weight])
  · rcases nx37_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=37) (N:=739) (by norm_num) far upper (by norm_num [weight])
  · exact adv61 hp hd least
  · exact adv73 hp hd least
  · rcases nx79_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=79) (N:=631) (by norm_num) far upper (by norm_num [weight])
  · rw [h103 p present hd]; norm_num [weight]
  · exact adv127 hp hd least
  · exact far_step (c:=157) (N:=5023) (by norm_num) (h157 p present hd) upper (by norm_num [weight])
  · exact adv199 hp hd least
  · exact adv397 hp hd least
  · exact adv487 hp hd least
  · exact far_step (c:=823) (N:=41149) (by norm_num)
      (nx823_tight hp hd least) upper (by norm_num [weight])
  · exact adv499 hp hd least
  · exact adv997 hp hd least
  · exact adv1249 hp hd least
  · exact adv1279 hp hd least
  · exact adv1459 hp hd least
  · exact adv1951 hp hd least
  · exact adv1993 hp hd least
  · exact adv1999 hp hd least
  · exact adv2539 hp hd least
  · exact adv2557 hp hd least
  · exact adv2917 hp hd least
  · exact adv3049 hp hd least
  · exact adv4999 hp hd least
  · exact adv5077 hp hd least
  · exact adv5113 hp hd least
  · exact adv5119 hp hd least
  · exact adv6367 hp hd least
  · exact adv9949 hp hd least
  · exact adv12703 hp hd least
  · exact adv12799 hp hd least
  · exact adv15583 hp hd least
  · exact adv15607 hp hd least
  · exact adv15991 hp hd least
  · exact adv24979 hp hd least
  · exact adv25579 hp hd least
  · exact adv29179 hp hd least
  · exact adv31981 hp hd least
  · exact adv39019 hp hd least
  · exact adv39979 hp hd least
  · exact adv40927 hp hd least
  · exact adv46687 hp hd least
  · exact adv49957 hp hd least
  · exact adv51157 hp hd least
  · exact adv51199 hp hd least
  · exact adv63949 hp hd least
  · exact adv79999 hp hd least
  · exact adv81853 hp hd least
  · exact adv97549 hp hd least
  · exact adv102397 hp hd least
  · exact adv126949 hp hd least
  · exact adv127849 hp hd least
  · exact adv199831 hp hd least
  · exact adv204793 hp hd least
  · exact adv319831 hp hd least
  · exact adv497449 hp hd least
  · exact adv511579 hp hd least
  · exact adv511591 hp hd least
  · exact adv511711 hp hd least
  · exact adv639949 hp hd least
  · exact adv2046349 hp hd least
  · exact adv3197449 hp hd least
  · exact adv3999949 hp hd least
  · exact adv12798979 hp hd least

theorem impossible {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h103 : ∀ v ∈ P, 103 ∣ v+1 → v = 823)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → 5023 ≤ v) : False := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  obtain ⟨L,hLP,leaf,main⟩ := master_gen hP (hK5 e) hK0 E weight
    (fun p hp => shape (hP p hp).1)
    (fun p hp c _ hd least different => advance (hP p hp).1 hd (h3cl p hp)
      least different hp h103 h157)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5 :=
    fun q hq c prime n2 dvd => Finset.mem_singleton.mp (leaf q hq c prime n2 dvd)
  have pos (p : ℕ) (hp : p ∈ P) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (shape (hP p hp).1).1
  have hm := mersenne_bound weight (L.filter (fun q => ¬5 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf5 q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨pos q (hLP (Finset.mem_filter.mp hq).1),
      (shape (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩) (by norm_num [weight])
  set S := L.filter (fun x => 5 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
    intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (hleaf5 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
      have h5o : Odd (5 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
      rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
        (Nat.prime_five.dvd_of_dvd_pow (hkj ▸ hq5)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hW : ∀ q ∈ leafSet, 1 ≤ weight q := by
    intro q hq
    simp only [leafSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [weight]
  have hz := five_leaves (S:=S) (β:=weight)
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform hW
  have hprodW : (0:ℚ) ≤ ∏ q ∈ leafSet, weight q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by norm_num [weight])
  have product : (∏ q ∈ L, weight q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), weight q) *
      ∏ q ∈ S, weight q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) weight, mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
      ((weight 3 * weight 7 * weight 31 * weight 127) * (2048 / 2047) *
        ((∏ q ∈ leafSet, weight q) * tailFactor)) < 2 := by
    norm_num [weight, tailFactor, leafSet, Finset.prod_insert]
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (mul_nonneg (by norm_num [weight]) (mul_nonneg hprodW (by norm_num [tailFactor]))) hnum


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (largeExp : 283 < n.factorization 5)
    (h103 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)),
      103 ∣ p + 1 → p = 823)
    (h157 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)),
      157 ∣ p + 1 → 5023 ≤ p) : padicValNat 2 n ≤ 19 := by
  by_contra! large
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨hP, _, balance⟩ := setup hn onlyFive
  obtain ⟨_, _, _, _, _, _, _, coreSupplies⟩ := facts hP (hK5 (n.factorization 5)) balance
  have h3 : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + (5 : ℕ) ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (by simpa using Nat.odd_iff.mp oddExp))
  exact impossible largeExp hm20 hP balance
    (coreSupplies 3 (by decide) (by decide) (by decide) h3) h103 h157

end FermatFiveFarSupplier

/-! Two bounded supplier configurations with 313 supplying 157.

The telescoping estimates and forest method are from @DPS0340's reduction
in PR #44600. The weight and short successor tables are adapted from
@AllInStride's accepted proof #62849, itself following @hkvst for the leaf
rectangle. The refined 103-supplier route uses the additional 823 row. -/

namespace FermatFiveTightSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen B_anti one_add_le_B tail_bound mersenne_small
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith


theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_pow5_bound (J : ℕ) : ∀ (M : ℚ), 5 ≤ M →
    ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * M) / ((5 : ℚ) ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, ((5 : ℚ) ^ (j + 1) * M) / ((5 : ℚ) ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (5 * M) (by linarith)
    have hmul : (∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2)) *
        (M / (M - 2)) ≤ ((5 * M) / (5 * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((5 * M) / (5 * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((5 * M - 3) * (M - 2)) - 5 * M * M * (M - 3) = 2 * M * M + 6 * M := by ring
      have hpos : 0 ≤ 2 * M * M + 6 * M := by nlinarith
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem leaf5_box_bound {j0 : ℕ} (hj0 : 1 ≤ j0) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((5 : ℚ) ^ j0) / ((5 : ℚ) ^ j0 - 3) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - 1, padicValNat 5 (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q).1 * 2 * (5 ^ (key q).2 * 5 ^ j0) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv5 : padicValNat 5 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hv5]
    rw [show 2 ^ (k - 1) * 2 = 2 ^ k by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ],
      ← pow_add, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0)) /
      ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (5 ^ (key q).2 * 5 ^ j0)
    have hq2X : q + 1 = 2 * X := by rw [hqeq]; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 5 ^ (key q).2 := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 5 ^ (key q).2 * 5 ^ j0 := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (5 : ℚ) ^ ab.2 := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
      have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0 := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J, ((5 : ℚ) ^ b * (5 : ℚ) ^ j0) / ((5 : ℚ) ^ b * (5 : ℚ) ^ j0 - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (5 : ℚ) ^ b * (5 : ℚ) ^ j0 := by
        have hb : (1 : ℚ) ≤ (5 : ℚ) ^ b := one_le_pow₀ (by norm_num)
        have hj : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
          have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM5 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
    have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans (prod_range_pow5_bound J _ hM5))))

theorem leaf5_fixed_j_bound {k0 j : ℕ} (hk0 : 1 ≤ k0) (hj : 1 ≤ j) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j - 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * 5 ^ j := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * 5 ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 2 ^ (k0 - 1) * 5 ^ j := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

-- Section 2. Kept-parent lemmas (for z = 5, 3 closed).


theorem nx7_no3 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 139 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h49 (by decide))

theorem nx13_no37 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx103_no37 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx823_no3 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx31_no3 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx61_no37 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx487_no3 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx127_no3 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx19_no3 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx37_no3 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx73_no37 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    1459 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx79_no3 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 157 ∨ 631 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 79 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx157_no3 {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 313 ∨ 2511 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 157 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx313_no3 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    2503 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 313 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))



theorem smooth64 : ∀ k : Fin 64, k.val % 2 = 0 →
    (∀ f ∈ ([3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ¬ f ∣ k.val) →
    k.val ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ) := by decide

/-- A successor below 64 c of a prime c > 31 is c * k - 1 with k even and 5-smooth. -/
theorem kform {c p : ℕ} (hc : 31 < c) (hodd : c % 2 = 1) (hp : p.Prime) (hd : c ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → c ≤ f)
    (hlt : p + 1 < c * 64) :
    ∃ k ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ), p + 1 = c * k := by
  obtain ⟨k, hk⟩ := hd
  have hk64 : k < 64 := by
    by_contra h
    push Not at h
    have hmul : c * 64 ≤ c * k := Nat.mul_le_mul_left c h
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hc3 : c ∣ 3 := ⟨k, hk⟩
    have hle := Nat.le_of_dvd (by norm_num) hc3
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hkeven : k % 2 = 0 := by
    have h1 : (c * k) % 2 = 0 := by omega
    rw [Nat.mul_mod, hodd] at h1
    omega
  have hsm := smooth64 ⟨k, hk64⟩ hkeven (by
    intro f hf hfk
    have hfp : f.Prime ∧ f ≠ 2 ∧ f ≠ 5 ∧ f ≤ 31 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hdiv : f ∣ p + 1 := by rw [hk]; exact Dvd.dvd.mul_left hfk c
    have hle := least f hfp.1 hfp.2.1 (by simp [hfp.2.2.1]) hdiv
    omega)
  exact ⟨k, hsm, hk⟩

theorem mersenne_refined (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hsmall : q < 8191
      · rcases mersenne_small (hLp q hqL) hk hsmall with rfl | rfl | rfl | rfl <;> decide
      · have hk13 : 13 ≤ k := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 12 by omega)
          norm_num at this
          omega
        have hk17 : k < 17 := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          norm_num at this
          omega
        have qp := hLp q hqL
        interval_cases k
        · right; right; right; right; norm_num at hk; omega
        · have heq : q = 16383 := by norm_num at hk; omega
          rw [heq] at qp; norm_num at qp
        · have heq : q = 32767 := by norm_num at hk; omega
          rw [heq] at qp; norm_num at qp
        · have heq : q = 65535 := by norm_num at hk; omega
          rw [heq] at qp; norm_num at qp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private def leafSet : Finset ℕ := {19, 79, 199, 1279, 5119, 12799, 51199, 499, 1999, 1249, 4999, 79999, 20479, 81919, 49999, 199999, 799999, 31249}

private def tailFactor : ℚ :=
  (81920/81918)*(409600/409598)*(2048000/2047998)*(10240000/10239998)*(51200000/51199998)*(256000000/255999998)*(78125/78122)

/-- The prime leaves 2^k 5^j - 1 in the rectangle k ≤ 14, j ≤ 6 lie in leafSet; the complement is
telescoped row by row (after @hkvst). -/
theorem five_leaves {S : Finset ℕ} {β : ℕ → ℚ}
    (pr : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*5^j)
    (hW : ∀ q ∈ leafSet, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ leafSet, β q) * tailFactor := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let k := fun q : ℕ => padicValNat 2 (q+1)
  let j := fun q : ℕ => padicValNat 5 (q+1)
  have coord (q : ℕ) (hq : q ∈ S) : 1 ≤ k q ∧ 1 ≤ j q ∧ q+1 = 2^(k q)*5^(j q) := by
    obtain ⟨a,b,ha,hb,e⟩ := form q hq
    have hk : k q = a := by
      dsimp only [k]
      rw [e, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_two.dvd_of_dvd_pow hd
          norm_num at this), add_zero]
    have hj : j q = b := by
      dsimp only [j]
      rw [e, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_five.dvd_of_dvd_pow hd
          norm_num at this), zero_add, padicValNat.prime_pow]
    exact ⟨hk ▸ ha, hj ▸ hb, by rwa [hk,hj]⟩
  let T := S.filter (fun q => j q ≤ 6)
  let A := T.filter (fun q => k q ≤ 14)
  let B := T.filter (fun q => ¬ k q ≤ 14)
  let C := S.filter (fun q => ¬ j q ≤ 6)
  have inT {q} (h : q ∈ T) : q ∈ S := (Finset.mem_filter.mp h).1
  have inA {q} (h : q ∈ A) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inB {q} (h : q ∈ B) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inC {q} (h : q ∈ C) : q ∈ S := (Finset.mem_filter.mp h).1
  let divisors : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29, 31, 79, 263, 719, 839, 2411, 3251, 7937]
  have cells : ∀ a : Fin 15, ∀ b : Fin 7, 1 ≤ a.val → 1 ≤ b.val →
      let t := 2^a.val*5^b.val-1
      t ∈ leafSet ∨ ∃ d ∈ divisors, 1 < d ∧ d < t ∧ d ∣ t := by decide +kernel
  have sub : A ⊆ leafSet := by
    intro q hq
    obtain ⟨x,lo⟩ := Finset.mem_filter.mp hq
    have hi : j q ≤ 6 := (Finset.mem_filter.mp x).2
    obtain ⟨hk,hj,eq⟩ := coord q (inA hq)
    have arg := cells ⟨k q,by omega⟩ ⟨j q,by omega⟩ hk hj
    dsimp only at arg
    rw [← eq,Nat.add_sub_cancel] at arg
    rcases arg with member | ⟨d, _, hd, hlt, hdvd⟩
    · exact member
    · rcases (pr q (inA hq)).eq_one_or_self_of_dvd d hdvd with one | same <;> omega
  have boundA : ∏ q ∈ A, β q ≤ ∏ q ∈ leafSet, β q :=
    prod_subset_one_le sub (fun q hq => (hβ q (inA hq)).1) hW
  let J : Finset ℕ := {1,2,3,4,5,6}
  let bound (d : ℕ) : ℚ := (2^14*5^d)/(2^14*5^d-2)
  have inJ : ∀ q ∈ B, j q ∈ J := by
    intro q hq
    have lo := (coord q (inB hq)).2.1
    have hi : j q ≤ 6 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    simp only [J,Finset.mem_insert,Finset.mem_singleton]
    omega
  have band (d : ℕ) (hd : d ∈ J) : ∏ q ∈ B.filter (fun q => j q = d), β q ≤ bound d := by
    have hd1 : 1 ≤ d := by
      simp only [J,Finset.mem_insert,Finset.mem_singleton] at hd
      omega
    apply leaf5_fixed_j_bound (k0:=15) (j:=d) (by decide) hd1
    · intro q hq; exact hβ q (inB (Finset.mem_filter.mp hq).1)
    · intro q hq
      obtain ⟨qb,eq⟩ := Finset.mem_filter.mp hq
      have large : ¬ k q ≤ 14 := (Finset.mem_filter.mp qb).2
      exact ⟨k q,by omega,by simpa [eq] using (coord q (inB qb)).2.2⟩
  have boundB : ∏ q ∈ B, β q ≤ (81920/81918)*(409600/409598)*(2048000/2047998)*(10240000/10239998)*(51200000/51199998)*(256000000/255999998) := by
    rw [← Finset.prod_fiberwise_of_maps_to inJ β]
    calc
      _ ≤ ∏ d ∈ J, bound d := Finset.prod_le_prod
        (fun d _ => Finset.prod_nonneg fun q hq => (hβ q (inB (Finset.mem_filter.mp hq).1)).1) band
      _ = _ := by norm_num [J,bound,Finset.prod_insert]
  have boundC : ∏ q ∈ C, β q ≤ 78125 / 78122 := by
    have h := leaf5_box_bound (j0 := 7) (by decide) C β
      (fun q hq => hβ q (inC hq)) (fun q hq => by
        obtain ⟨hk, _, hprod⟩ := coord q (inC hq)
        have high := (Finset.mem_filter.mp hq).2
        exact ⟨k q, j q, hk, by omega, hprod⟩)
    convert h using 1 <;> norm_num
  have hB0 := Finset.prod_nonneg (fun q (hq : q ∈ B) => (hβ q (inB hq)).1)
  have hC0 := Finset.prod_nonneg (fun q (hq : q ∈ C) => (hβ q (inC hq)).1)
  have hW0 : (0:ℚ) ≤ ∏ q ∈ leafSet, β q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have hAB := mul_le_mul boundA boundB hB0 hW0
  have hABC := mul_le_mul hAB boundC hC0 (mul_nonneg hW0 (by norm_num))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => j q ≤ 6) β,
      ← Finset.prod_filter_mul_prod_filter_not T (fun q => k q ≤ 14) β]
  exact hABC.trans_eq (by dsimp [tailFactor]; ring)

theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 61 ≤ f) :
    p = 487 ∨ p = 1951 ∨ p = 3049 ∨ 3903 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 61) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 121 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 243 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 609 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 975 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1219 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 2439 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 73 ≤ f) :
    p = 1459 ∨ 4671 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 73) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 145 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 291 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 729 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1167 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 2335 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2919 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127 ≤ f) :
    p = 2539 ∨ 8127 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 127) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 253 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 507 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1015 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1269 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2031 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 4063 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5079 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx199 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199 ≤ f) :
    p = 397 ∨ p = 6367 ∨ p = 9949 ∨ 12735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 199) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3979 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 7959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 397 ≤ f) :
    p = 12703 ∨ 25407 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 397) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 793 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1587 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3175 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6351 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7939 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 15879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 487 ≤ f) :
    p = 9739 ∨ p = 15583 ∨ 31167 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 487) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 973 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1947 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3895 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4869 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7791 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 19479 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx499 {p : ℕ} (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 499 ≤ f) :
    p = 997 ∨ 31935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 499) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 1995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 997 ≤ f) :
    p = 1993 ∨ 63807 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 997) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 3987 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7975 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15951 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19939 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31903 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1249 ≤ f) :
    p = 24979 ∨ 79935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1249) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 2497 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19983 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 39967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1279 ≤ f) :
    p = 2557 ∨ p = 25579 ∨ p = 40927 ∨ p = 63949 ∨ 81855 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1279) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 5115 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20463 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 51159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1459 ≤ f) :
    p = 2917 ∨ p = 29179 ∨ p = 46687 ∨ p = 72949 ∨ 93375 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1459) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 5835 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 11671 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 14589 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 23343 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 58359 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1951 ≤ f) :
    p = 15607 ∨ p = 39019 ∨ p = 97549 ∨ 124863 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1951) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3901 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7803 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 19509 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31215 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 62431 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 78039 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1993 ≤ f) :
    127551 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1993) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3985 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7971 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15943 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19929 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31887 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39859 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63775 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79719 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1999 ≤ f) :
    p = 15991 ∨ p = 39979 ∨ 127935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 1999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 3997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7995 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 19989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31983 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 63967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2539 ≤ f) :
    p = 5077 ∨ p = 126949 ∨ 162495 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2539) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 10155 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20311 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25389 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50779 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81247 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101559 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2557 ≤ f) :
    p = 5113 ∨ p = 127849 ∨ 163647 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2557) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 10227 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20455 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40911 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81823 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102279 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2917 ≤ f) :
    186687 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2917) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 5833 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 11667 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 23335 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 29169 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 46671 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 58339 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 93343 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 116679 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 145849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3049 ≤ f) :
    p = 24391 ∨ 195135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3049) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 6097 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12195 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 30489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 48783 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 60979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 97567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 121959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 152449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 4999 ≤ f) :
    319935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 4999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 9997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 49989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5077 ≤ f) :
    324927 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5077) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10153 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20307 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40615 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50769 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81231 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101539 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 162463 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203079 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 253849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5113 ≤ f) :
    p = 40903 ∨ p = 102259 ∨ p = 255649 ∨ 327231 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5113) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10225 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20451 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 51129 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81807 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 163615 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204519 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5119 ≤ f) :
    327615 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 5119) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 10237 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20475 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40951 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51189 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81903 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102379 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 163807 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204759 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 6367 ≤ f) :
    p = 318349 ∨ 407487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 6367) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 12733 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25467 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50935 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63669 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101871 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127339 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203743 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 254679 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 9949 ≤ f) :
    p = 497449 ∨ 636735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 9949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 19897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 99489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 198979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 318367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 397959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12703 ≤ f) :
    p = 635149 ∨ 812991 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12703) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25405 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 50811 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 101623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127029 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 203247 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 254059 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 406495 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 508119 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12799 ≤ f) :
    p = 639949 ∨ 819135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12799) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25597 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51195 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102391 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204783 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15583 ≤ f) :
    p = 311659 ∨ 997311 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15583) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 31165 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62331 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 124663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 155829 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249327 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 498655 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 623319 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 779149 := by omega
    rw [h] at hp; norm_num at hp

theorem nx15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15607 ≤ f) :
    p = 499423 ∨ 998847 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15607) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 31213 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 62427 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 124855 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 156069 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 249711 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 312139 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 624279 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 780349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15991 ≤ f) :
    p = 31981 ∨ p = 319819 ∨ p = 511711 ∨ 1023423 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 15991) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 63963 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127927 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159909 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255855 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · omega
  · have h : p = 639639 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 24979 ≤ f) :
    p = 49957 ∨ p = 199831 ∨ 1598655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 24979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 99915 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 249789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 399663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 499579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 999159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1248949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 25579 ≤ f) :
    p = 51157 ∨ p = 511579 ∨ 1637055 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 25579) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 102315 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204631 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409263 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 818527 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 29179 ≤ f) :
    1867455 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 29179) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 58357 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 116715 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 233431 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 291789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 466863 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 583579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 933727 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1167159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1458949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 31981 ≤ f) :
    p = 255847 ∨ p = 1023391 ∨ 2046783 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 31981) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 63961 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127923 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 319809 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511695 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639619 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1279239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599049 := by omega
    rw [h] at hp; norm_num at hp

theorem nx39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39019 ≤ f) :
    p = 780379 ∨ 2497215 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 39019) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 78037 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 156075 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 312151 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 390189 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 624303 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1248607 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1560759 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1950949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39979 ≤ f) :
    p = 319831 ∨ p = 1998949 ∨ 2558655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 39979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 79957 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159915 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 399789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 40927 ≤ f) :
    p = 81853 ∨ p = 2046349 ∨ 2619327 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 40927) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 163707 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 327415 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409269 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 654831 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818539 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1309663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637079 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 46687 ≤ f) :
    p = 933739 ∨ 2987967 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 46687) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 93373 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 186747 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 373495 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 466869 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 746991 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 1493983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1867479 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2334349 := by omega
    rw [h] at hp; norm_num at hp

theorem nx49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 49957 ≤ f) :
    p = 2497849 ∨ 3197247 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 49957) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 99913 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199827 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 399655 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 499569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799311 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 999139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1598623 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1998279 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51157 ≤ f) :
    3274047 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 51157) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 102313 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204627 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409255 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511569 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818511 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023139 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637023 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046279 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2557849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51199 ≤ f) :
    p = 102397 ∨ 3276735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 51199) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 204795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 63949 ≤ f) :
    p = 511591 ∨ p = 3197449 ∨ 4092735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 63949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 127897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255795 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 639489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2557959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 79999 ≤ f) :
    p = 3999949 ∨ 5119935 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 79999) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 159997 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 319995 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 639991 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799989 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279983 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1599979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559967 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3199959 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 81853 ≤ f) :
    5238591 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 81853) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 163705 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 327411 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 654823 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 818529 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1309647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1637059 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2619295 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3274119 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4092649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 97549 ≤ f) :
    p = 1950979 ∨ 6243135 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 97549) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 195097 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 390195 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 780391 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 975489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1560783 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 3121567 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3901959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4877449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 102397 ≤ f) :
    p = 204793 ∨ 6553407 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 102397) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h : p = 409587 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819175 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1023969 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638351 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047939 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3276703 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4095879 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5119849 := by omega
    rw [h] at hp; norm_num at hp

theorem nx126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 126949 ≤ f) :
    8124735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 126949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 253897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 507795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1015591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1269489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2031183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2538979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4062367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5077959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6347449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127849 ≤ f) :
    8182335 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 127849) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 255697 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511395 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1022791 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1278489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2045583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2556979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4091167 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5113959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6392449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199831 ≤ f) :
    12789183 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 199831) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 399661 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 799323 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1598647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1998309 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3197295 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3996619 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6394591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7993239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 9991549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 204793 ≤ f) :
    13106751 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 204793) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 409585 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 819171 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1638343 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2047929 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3276687 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4095859 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6553375 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8191719 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10239649 := by omega
    rw [h] at hp; norm_num at hp

theorem nx319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 319831 ≤ f) :
    p = 6396619 ∨ 20469183 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 319831) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 639661 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1279323 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2558647 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3198309 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5117295 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 10234591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12793239 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15991549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 497449 ≤ f) :
    p = 9948979 ∨ 31836735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 497449) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 994897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 1989795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 3979591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4974489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 7959183 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 15918367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 19897959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 24872449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511579 ≤ f) :
    p = 16370527 ∨ 32741055 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511579) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023157 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046315 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4092631 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5115789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185263 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231579 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20463159 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25578949 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511591 ≤ f) :
    p = 4092727 ∨ 32741823 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511591) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023181 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046363 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 5115909 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185455 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10231819 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 16370911 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20463639 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25579549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511711 ≤ f) :
    32749503 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 511711) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1023421 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2046843 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 4093687 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5117109 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8187375 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10234219 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 16374751 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 20468439 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25585549 := by omega
    rw [h] at hp; norm_num at hp

theorem nx639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 639949 ≤ f) :
    p = 12798979 ∨ 40956735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 639949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 1279897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 2559795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 5119591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 6399489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 10239183 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20478367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 25597959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31997449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2046349 ≤ f) :
    p = 16370791 ∨ 130966335 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 2046349) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 4092697 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 8185395 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 20463489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 32741583 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 40926979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 65483167 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 81853959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102317449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3197449 ≤ f) :
    p = 25579591 ∨ 204636735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3197449) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 6394897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 12789795 := by omega
    rw [h] at hp; norm_num at hp
  · omega
  · have h : p = 31974489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51159183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63948979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102318367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127897959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159872449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3999949 ≤ f) :
    255996735 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 3999949) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 7999897 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 15999795 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 31999591 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 39999489 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 63999183 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 79998979 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127998367 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 159997959 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 199997449 := by omega
    rw [h] at hp; norm_num at hp

theorem nx12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12798979 ≤ f) :
    p = 639948949 ∨ 819134655 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk, hpk⟩ := kform (c := 12798979) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : p = 25597957 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 51195915 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 102391831 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 127989789 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 204783663 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 255979579 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 409567327 := by omega
    rw [h] at hp; norm_num at hp
  · have h : p = 511959159 := by omega
    rw [h] at hp; norm_num at hp
  · omega

theorem nx823_tight {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 823 ≤ f) :
    41149 ≤ p := by
  by_contra! small
  obtain ⟨k, hk, hpk⟩ := kform (c := 823) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : p = 1645 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 3291 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 6583 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 8229 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 13167 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 16459 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 26335 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 32919 := by omega
    rw [heq] at hp; norm_num at hp
  · omega

theorem nx313_tight {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 313 ≤ f) :
    p = 2503 ∨ 15649 ≤ p := by
  by_contra! small
  obtain ⟨k, hk, hpk⟩ := kform (c := 313) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : p = 625 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 1251 := by omega
    rw [heq] at hp; norm_num at hp
  · omega
  · have heq : p = 3129 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 5007 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 6259 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 10015 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 12519 := by omega
    rw [heq] at hp; norm_num at hp
  · omega

theorem nx2503_tight {p : ℕ} (hp : p.Prime) (hd : 2503 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2503 ≤ f) :
    20023 ≤ p := by
  by_contra! small
  obtain ⟨k, hk, hpk⟩ := kform (c := 2503) (by norm_num) (by norm_num) hp hd least (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : p = 5005 := by omega
    rw [heq] at hp; norm_num at hp
  · have heq : p = 10011 := by omega
    rw [heq] at hp; norm_num at hp
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- The other two suppliers are either common or both beyond their first listed possibilities. -/
private def SupplierCondition (common : Bool) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, 127 ∣ p + 1 → if common then 50545 ≤ p else True) ∧
  (∀ p ∈ P, 199 ∣ p + 1 → if common then 50545 ≤ p else p ≠ 397)

private def weight (common : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 4/3 else
  if p = 7 then 12800/10287 else
  if p = 13 then 11200/10287 else
  if p = 19 then 54851461813/50000000000 else
  if p = 31 then 1051550626413/1000000000000 else
  if p = 37 then 1042177774447/1000000000000 else
  if p = 61 then 1018689669337/1000000000000 else
  if p = 73 then 50737602177/50000000000 else
  if p = 79 then 10240/10011 else
  if p = 103 then 10400/10287 else
  if p = 127 then (if common then 3184/3159 else (128/127)*(62537316189/62500000000)) else
  if p = 157 then 10112/10011 else
  if p = 313 then 10048/10011 else
  if p = 199 then (if common then 3175/3159 else 3200/3183) else
  if p = 397 then 200520193719/200000000000 else
  if p = 487 then 1002259190799/1000000000000 else
  if p = 823 then 10300/10287 else
  if p = 499 then 501764014113/500000000000 else
  if p = 997 then 1001520972169/1000000000000 else
  if p = 1249 then 1000861541617/1000000000000 else
  if p = 1279 then 100141802357/100000000000 else
  if p = 1459 then 500519589043/500000000000 else
  if p = 1951 then 125072583907/125000000000 else
  if p = 1993 then 50025872207/50000000000 else
  if p = 1999 then 1000601924597/1000000000000 else
  if p = 2539 then 62537316189/62500000000 else
  if p = 2557 then 1000635665739/1000000000000 else
  if p = 2917 then 1000353534813/1000000000000 else
  if p = 3049 then 1000410004101/1000000000000 else
  if p = 4999 then 250051573137/250000000000 else
  if p = 2503 then 10016/10011 else
  if p = 5077 then 1000203123173/1000000000000 else
  if p = 5113 then 1000244486823/1000000000000 else
  if p = 5119 then 1000201456593/1000000000000 else
  if p = 6367 then 50008167163/50000000000 else
  if p = 9949 then 25002591349/25000000000 else
  if p = 12703 then 1000081870683/1000000000000 else
  if p = 12799 then 500040286449/500000000000 else
  if p = 15583 then 1000070590199/1000000000000 else
  if p = 15607 then 1000068078699/1000000000000 else
  if p = 15991 then 500050811817/500000000000 else
  if p = 24979 then 1000060852383/1000000000000 else
  if p = 25579 then 500029626951/500000000000 else
  if p = 29179 then 1000035342237/1000000000000 else
  if p = 31981 then 1000039086013/1000000000000 else
  if p = 39019 then 1000028191467/1000000000000 else
  if p = 39979 then 125003556567/125000000000 else
  if p = 40927 then 500018516433/500000000000 else
  if p = 46687 then 500011780607/500000000000 else
  if p = 49957 then 1000020817921/1000000000000 else
  if p = 51157 then 62501259909/62500000000 else
  if p = 51199 then 62502145841/62500000000 else
  if p = 63949 then 50000904043/50000000000 else
  if p = 79999 then 125001611349/125000000000 else
  if p = 81853 then 100001259881/100000000000 else
  if p = 97549 then 250002819099/250000000000 else
  if p = 102397 then 200002960307/200000000000 else
  if p = 126949 then 1000008123343/1000000000000 else
  if p = 127849 then 1000008066159/1000000000000 else
  if p = 199831 then 250001290153/250000000000 else
  if p = 204793 then 500002517787/500000000000 else
  if p = 319831 then 500001719659/500000000000 else
  if p = 497449 then 1000002211283/1000000000000 else
  if p = 511579 then 125000259613/125000000000 else
  if p = 511591 then 6250015271/6250000000 else
  if p = 511711 then 500001007649/500000000000 else
  if p = 639949 then 500000821941/500000000000 else
  if p = 2046349 then 200000122169/200000000000 else
  if p = 3197449 then 1000000390937/1000000000000 else
  if p = 3999949 then 125000032227/125000000000 else
  if p = 12798979 then 1000000081257/1000000000000 else
  ((p : ℚ)+1)/((p : ℚ)-1)

variable {common : Bool}

set_option maxHeartbeats 2000000 in
theorem shape {p : ℕ} (hp : p.Prime) :
    1 + 1/(p : ℚ) ≤ weight common p ∧ weight common p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases special : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨ p = 103 ∨ p = 127 ∨ p = 157 ∨ p = 313 ∨ p = 199 ∨ p = 397 ∨ p = 487 ∨ p = 823 ∨ p = 499 ∨ p = 997 ∨ p = 1249 ∨ p = 1279 ∨ p = 1459 ∨ p = 1951 ∨ p = 1993 ∨ p = 1999 ∨ p = 2539 ∨ p = 2557 ∨ p = 2917 ∨ p = 3049 ∨ p = 4999 ∨ p = 2503 ∨ p = 5077 ∨ p = 5113 ∨ p = 5119 ∨ p = 6367 ∨ p = 9949 ∨ p = 12703 ∨ p = 12799 ∨ p = 15583 ∨ p = 15607 ∨ p = 15991 ∨ p = 24979 ∨ p = 25579 ∨ p = 29179 ∨ p = 31981 ∨ p = 39019 ∨ p = 39979 ∨ p = 40927 ∨ p = 46687 ∨ p = 49957 ∨ p = 51157 ∨ p = 51199 ∨ p = 63949 ∨ p = 79999 ∨ p = 81853 ∨ p = 97549 ∨ p = 102397 ∨ p = 126949 ∨ p = 127849 ∨ p = 199831 ∨ p = 204793 ∨ p = 319831 ∨ p = 497449 ∨ p = 511579 ∨ p = 511591 ∨ p = 511711 ∨ p = 639949 ∨ p = 2046349 ∨ p = 3197449 ∨ p = 3999949 ∨ p = 12798979
  · rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases common <;> norm_num [weight]
  · push Not at special
    obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h313, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h2503, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := special
    simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h313, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h2503, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979]
    exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxHeartbeats 2000000 in
theorem special_of_ne {c : ℕ} (different : weight common c ≠ ((c:ℚ)+1)/((c:ℚ)-1)) :
    c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 19 ∨ c = 31 ∨ c = 37 ∨ c = 61 ∨ c = 73 ∨ c = 79 ∨ c = 103 ∨ c = 127 ∨ c = 157 ∨ c = 313 ∨ c = 199 ∨ c = 397 ∨ c = 487 ∨ c = 823 ∨ c = 499 ∨ c = 997 ∨ c = 1249 ∨ c = 1279 ∨ c = 1459 ∨ c = 1951 ∨ c = 1993 ∨ c = 1999 ∨ c = 2539 ∨ c = 2557 ∨ c = 2917 ∨ c = 3049 ∨ c = 4999 ∨ c = 2503 ∨ c = 5077 ∨ c = 5113 ∨ c = 5119 ∨ c = 6367 ∨ c = 9949 ∨ c = 12703 ∨ c = 12799 ∨ c = 15583 ∨ c = 15607 ∨ c = 15991 ∨ c = 24979 ∨ c = 25579 ∨ c = 29179 ∨ c = 31981 ∨ c = 39019 ∨ c = 39979 ∨ c = 40927 ∨ c = 46687 ∨ c = 49957 ∨ c = 51157 ∨ c = 51199 ∨ c = 63949 ∨ c = 79999 ∨ c = 81853 ∨ c = 97549 ∨ c = 102397 ∨ c = 126949 ∨ c = 127849 ∨ c = 199831 ∨ c = 204793 ∨ c = 319831 ∨ c = 497449 ∨ c = 511579 ∨ c = 511591 ∨ c = 511711 ∨ c = 639949 ∨ c = 2046349 ∨ c = 3197449 ∨ c = 3999949 ∨ c = 12798979 := by
  by_contra h
  push Not at h
  obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h313, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h2503, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := h
  exact different (by simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h313, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h2503, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979])

theorem adv61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 61 ≤ f) :
    (1 + 1/((61 : ℕ) : ℚ)) * weight common p ≤ weight common 61 := by
  have upper := (shape (common := common) hp).2
  rcases nx61 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=61) (N:=3903) (by norm_num) far upper (by norm_num [weight])

theorem adv73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 73 ≤ f) :
    (1 + 1/((73 : ℕ) : ℚ)) * weight common p ≤ weight common 73 := by
  have upper := (shape (common := common) hp).2
  rcases nx73 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=73) (N:=4671) (by norm_num) far upper (by norm_num [weight])

theorem adv397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 397 ≤ f) :
    (1 + 1/((397 : ℕ) : ℚ)) * weight common p ≤ weight common 397 := by
  have upper := (shape (common := common) hp).2
  rcases nx397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=397) (N:=25407) (by norm_num) far upper (by norm_num [weight])

theorem adv487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 487 ≤ f) :
    (1 + 1/((487 : ℕ) : ℚ)) * weight common p ≤ weight common 487 := by
  have upper := (shape (common := common) hp).2
  rcases nx487 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=487) (N:=31167) (by norm_num) far upper (by norm_num [weight])

theorem adv499 {p : ℕ} (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 499 ≤ f) :
    (1 + 1/((499 : ℕ) : ℚ)) * weight common p ≤ weight common 499 := by
  have upper := (shape (common := common) hp).2
  rcases nx499 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=499) (N:=31935) (by norm_num) far upper (by norm_num [weight])

theorem adv997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 997 ≤ f) :
    (1 + 1/((997 : ℕ) : ℚ)) * weight common p ≤ weight common 997 := by
  have upper := (shape (common := common) hp).2
  rcases nx997 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=997) (N:=63807) (by norm_num) far upper (by norm_num [weight])

theorem adv1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1249 ≤ f) :
    (1 + 1/((1249 : ℕ) : ℚ)) * weight common p ≤ weight common 1249 := by
  have upper := (shape (common := common) hp).2
  rcases nx1249 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=1249) (N:=79935) (by norm_num) far upper (by norm_num [weight])

theorem adv1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1279 ≤ f) :
    (1 + 1/((1279 : ℕ) : ℚ)) * weight common p ≤ weight common 1279 := by
  have upper := (shape (common := common) hp).2
  rcases nx1279 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1279) (N:=81855) (by norm_num) far upper (by norm_num [weight])

theorem adv1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1459 ≤ f) :
    (1 + 1/((1459 : ℕ) : ℚ)) * weight common p ≤ weight common 1459 := by
  have upper := (shape (common := common) hp).2
  rcases nx1459 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1459) (N:=93375) (by norm_num) far upper (by norm_num [weight])

theorem adv1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1951 ≤ f) :
    (1 + 1/((1951 : ℕ) : ℚ)) * weight common p ≤ weight common 1951 := by
  have upper := (shape (common := common) hp).2
  rcases nx1951 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1951) (N:=124863) (by norm_num) far upper (by norm_num [weight])

theorem adv1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1993 ≤ f) :
    (1 + 1/((1993 : ℕ) : ℚ)) * weight common p ≤ weight common 1993 := by
  have upper := (shape (common := common) hp).2
  rcases nx1993 hp hd least with far
  · exact far_step (c:=1993) (N:=127551) (by norm_num) far upper (by norm_num [weight])

theorem adv1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1999 ≤ f) :
    (1 + 1/((1999 : ℕ) : ℚ)) * weight common p ≤ weight common 1999 := by
  have upper := (shape (common := common) hp).2
  rcases nx1999 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1999) (N:=127935) (by norm_num) far upper (by norm_num [weight])

theorem adv2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2539 ≤ f) :
    (1 + 1/((2539 : ℕ) : ℚ)) * weight common p ≤ weight common 2539 := by
  have upper := (shape (common := common) hp).2
  rcases nx2539 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2539) (N:=162495) (by norm_num) far upper (by norm_num [weight])

theorem adv2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2557 ≤ f) :
    (1 + 1/((2557 : ℕ) : ℚ)) * weight common p ≤ weight common 2557 := by
  have upper := (shape (common := common) hp).2
  rcases nx2557 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2557) (N:=163647) (by norm_num) far upper (by norm_num [weight])

theorem adv2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2917 ≤ f) :
    (1 + 1/((2917 : ℕ) : ℚ)) * weight common p ≤ weight common 2917 := by
  have upper := (shape (common := common) hp).2
  rcases nx2917 hp hd least with far
  · exact far_step (c:=2917) (N:=186687) (by norm_num) far upper (by norm_num [weight])

theorem adv3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3049 ≤ f) :
    (1 + 1/((3049 : ℕ) : ℚ)) * weight common p ≤ weight common 3049 := by
  have upper := (shape (common := common) hp).2
  rcases nx3049 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3049) (N:=195135) (by norm_num) far upper (by norm_num [weight])

theorem adv4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 4999 ≤ f) :
    (1 + 1/((4999 : ℕ) : ℚ)) * weight common p ≤ weight common 4999 := by
  have upper := (shape (common := common) hp).2
  rcases nx4999 hp hd least with far
  · exact far_step (c:=4999) (N:=319935) (by norm_num) far upper (by norm_num [weight])

theorem adv5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5077 ≤ f) :
    (1 + 1/((5077 : ℕ) : ℚ)) * weight common p ≤ weight common 5077 := by
  have upper := (shape (common := common) hp).2
  rcases nx5077 hp hd least with far
  · exact far_step (c:=5077) (N:=324927) (by norm_num) far upper (by norm_num [weight])

theorem adv5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5113 ≤ f) :
    (1 + 1/((5113 : ℕ) : ℚ)) * weight common p ≤ weight common 5113 := by
  have upper := (shape (common := common) hp).2
  rcases nx5113 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=5113) (N:=327231) (by norm_num) far upper (by norm_num [weight])

theorem adv5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5119 ≤ f) :
    (1 + 1/((5119 : ℕ) : ℚ)) * weight common p ≤ weight common 5119 := by
  have upper := (shape (common := common) hp).2
  rcases nx5119 hp hd least with far
  · exact far_step (c:=5119) (N:=327615) (by norm_num) far upper (by norm_num [weight])

theorem adv6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 6367 ≤ f) :
    (1 + 1/((6367 : ℕ) : ℚ)) * weight common p ≤ weight common 6367 := by
  have upper := (shape (common := common) hp).2
  rcases nx6367 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=6367) (N:=407487) (by norm_num) far upper (by norm_num [weight])

theorem adv9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 9949 ≤ f) :
    (1 + 1/((9949 : ℕ) : ℚ)) * weight common p ≤ weight common 9949 := by
  have upper := (shape (common := common) hp).2
  rcases nx9949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=9949) (N:=636735) (by norm_num) far upper (by norm_num [weight])

theorem adv12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12703 ≤ f) :
    (1 + 1/((12703 : ℕ) : ℚ)) * weight common p ≤ weight common 12703 := by
  have upper := (shape (common := common) hp).2
  rcases nx12703 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12703) (N:=812991) (by norm_num) far upper (by norm_num [weight])

theorem adv12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12799 ≤ f) :
    (1 + 1/((12799 : ℕ) : ℚ)) * weight common p ≤ weight common 12799 := by
  have upper := (shape (common := common) hp).2
  rcases nx12799 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12799) (N:=819135) (by norm_num) far upper (by norm_num [weight])

theorem adv15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15583 ≤ f) :
    (1 + 1/((15583 : ℕ) : ℚ)) * weight common p ≤ weight common 15583 := by
  have upper := (shape (common := common) hp).2
  rcases nx15583 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15583) (N:=997311) (by norm_num) far upper (by norm_num [weight])

theorem adv15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15607 ≤ f) :
    (1 + 1/((15607 : ℕ) : ℚ)) * weight common p ≤ weight common 15607 := by
  have upper := (shape (common := common) hp).2
  rcases nx15607 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15607) (N:=998847) (by norm_num) far upper (by norm_num [weight])

theorem adv15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15991 ≤ f) :
    (1 + 1/((15991 : ℕ) : ℚ)) * weight common p ≤ weight common 15991 := by
  have upper := (shape (common := common) hp).2
  rcases nx15991 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=15991) (N:=1023423) (by norm_num) far upper (by norm_num [weight])

theorem adv24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 24979 ≤ f) :
    (1 + 1/((24979 : ℕ) : ℚ)) * weight common p ≤ weight common 24979 := by
  have upper := (shape (common := common) hp).2
  rcases nx24979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=24979) (N:=1598655) (by norm_num) far upper (by norm_num [weight])

theorem adv25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 25579 ≤ f) :
    (1 + 1/((25579 : ℕ) : ℚ)) * weight common p ≤ weight common 25579 := by
  have upper := (shape (common := common) hp).2
  rcases nx25579 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=25579) (N:=1637055) (by norm_num) far upper (by norm_num [weight])

theorem adv29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 29179 ≤ f) :
    (1 + 1/((29179 : ℕ) : ℚ)) * weight common p ≤ weight common 29179 := by
  have upper := (shape (common := common) hp).2
  rcases nx29179 hp hd least with far
  · exact far_step (c:=29179) (N:=1867455) (by norm_num) far upper (by norm_num [weight])

theorem adv31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 31981 ≤ f) :
    (1 + 1/((31981 : ℕ) : ℚ)) * weight common p ≤ weight common 31981 := by
  have upper := (shape (common := common) hp).2
  rcases nx31981 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=31981) (N:=2046783) (by norm_num) far upper (by norm_num [weight])

theorem adv39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39019 ≤ f) :
    (1 + 1/((39019 : ℕ) : ℚ)) * weight common p ≤ weight common 39019 := by
  have upper := (shape (common := common) hp).2
  rcases nx39019 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=39019) (N:=2497215) (by norm_num) far upper (by norm_num [weight])

theorem adv39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39979 ≤ f) :
    (1 + 1/((39979 : ℕ) : ℚ)) * weight common p ≤ weight common 39979 := by
  have upper := (shape (common := common) hp).2
  rcases nx39979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=39979) (N:=2558655) (by norm_num) far upper (by norm_num [weight])

theorem adv40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 40927 ≤ f) :
    (1 + 1/((40927 : ℕ) : ℚ)) * weight common p ≤ weight common 40927 := by
  have upper := (shape (common := common) hp).2
  rcases nx40927 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=40927) (N:=2619327) (by norm_num) far upper (by norm_num [weight])

theorem adv46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 46687 ≤ f) :
    (1 + 1/((46687 : ℕ) : ℚ)) * weight common p ≤ weight common 46687 := by
  have upper := (shape (common := common) hp).2
  rcases nx46687 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=46687) (N:=2987967) (by norm_num) far upper (by norm_num [weight])

theorem adv49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 49957 ≤ f) :
    (1 + 1/((49957 : ℕ) : ℚ)) * weight common p ≤ weight common 49957 := by
  have upper := (shape (common := common) hp).2
  rcases nx49957 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=49957) (N:=3197247) (by norm_num) far upper (by norm_num [weight])

theorem adv51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51157 ≤ f) :
    (1 + 1/((51157 : ℕ) : ℚ)) * weight common p ≤ weight common 51157 := by
  have upper := (shape (common := common) hp).2
  rcases nx51157 hp hd least with far
  · exact far_step (c:=51157) (N:=3274047) (by norm_num) far upper (by norm_num [weight])

theorem adv51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51199 ≤ f) :
    (1 + 1/((51199 : ℕ) : ℚ)) * weight common p ≤ weight common 51199 := by
  have upper := (shape (common := common) hp).2
  rcases nx51199 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=51199) (N:=3276735) (by norm_num) far upper (by norm_num [weight])

theorem adv63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 63949 ≤ f) :
    (1 + 1/((63949 : ℕ) : ℚ)) * weight common p ≤ weight common 63949 := by
  have upper := (shape (common := common) hp).2
  rcases nx63949 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=63949) (N:=4092735) (by norm_num) far upper (by norm_num [weight])

theorem adv79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 79999 ≤ f) :
    (1 + 1/((79999 : ℕ) : ℚ)) * weight common p ≤ weight common 79999 := by
  have upper := (shape (common := common) hp).2
  rcases nx79999 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=79999) (N:=5119935) (by norm_num) far upper (by norm_num [weight])

theorem adv81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 81853 ≤ f) :
    (1 + 1/((81853 : ℕ) : ℚ)) * weight common p ≤ weight common 81853 := by
  have upper := (shape (common := common) hp).2
  rcases nx81853 hp hd least with far
  · exact far_step (c:=81853) (N:=5238591) (by norm_num) far upper (by norm_num [weight])

theorem adv97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 97549 ≤ f) :
    (1 + 1/((97549 : ℕ) : ℚ)) * weight common p ≤ weight common 97549 := by
  have upper := (shape (common := common) hp).2
  rcases nx97549 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=97549) (N:=6243135) (by norm_num) far upper (by norm_num [weight])

theorem adv102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 102397 ≤ f) :
    (1 + 1/((102397 : ℕ) : ℚ)) * weight common p ≤ weight common 102397 := by
  have upper := (shape (common := common) hp).2
  rcases nx102397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=102397) (N:=6553407) (by norm_num) far upper (by norm_num [weight])

theorem adv126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 126949 ≤ f) :
    (1 + 1/((126949 : ℕ) : ℚ)) * weight common p ≤ weight common 126949 := by
  have upper := (shape (common := common) hp).2
  rcases nx126949 hp hd least with far
  · exact far_step (c:=126949) (N:=8124735) (by norm_num) far upper (by norm_num [weight])

theorem adv127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127849 ≤ f) :
    (1 + 1/((127849 : ℕ) : ℚ)) * weight common p ≤ weight common 127849 := by
  have upper := (shape (common := common) hp).2
  rcases nx127849 hp hd least with far
  · exact far_step (c:=127849) (N:=8182335) (by norm_num) far upper (by norm_num [weight])

theorem adv199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199831 ≤ f) :
    (1 + 1/((199831 : ℕ) : ℚ)) * weight common p ≤ weight common 199831 := by
  have upper := (shape (common := common) hp).2
  rcases nx199831 hp hd least with far
  · exact far_step (c:=199831) (N:=12789183) (by norm_num) far upper (by norm_num [weight])

theorem adv204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 204793 ≤ f) :
    (1 + 1/((204793 : ℕ) : ℚ)) * weight common p ≤ weight common 204793 := by
  have upper := (shape (common := common) hp).2
  rcases nx204793 hp hd least with far
  · exact far_step (c:=204793) (N:=13106751) (by norm_num) far upper (by norm_num [weight])

theorem adv319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 319831 ≤ f) :
    (1 + 1/((319831 : ℕ) : ℚ)) * weight common p ≤ weight common 319831 := by
  have upper := (shape (common := common) hp).2
  rcases nx319831 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=319831) (N:=20469183) (by norm_num) far upper (by norm_num [weight])

theorem adv497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 497449 ≤ f) :
    (1 + 1/((497449 : ℕ) : ℚ)) * weight common p ≤ weight common 497449 := by
  have upper := (shape (common := common) hp).2
  rcases nx497449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=497449) (N:=31836735) (by norm_num) far upper (by norm_num [weight])

theorem adv511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511579 ≤ f) :
    (1 + 1/((511579 : ℕ) : ℚ)) * weight common p ≤ weight common 511579 := by
  have upper := (shape (common := common) hp).2
  rcases nx511579 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511579) (N:=32741055) (by norm_num) far upper (by norm_num [weight])

theorem adv511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511591 ≤ f) :
    (1 + 1/((511591 : ℕ) : ℚ)) * weight common p ≤ weight common 511591 := by
  have upper := (shape (common := common) hp).2
  rcases nx511591 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511591) (N:=32741823) (by norm_num) far upper (by norm_num [weight])

theorem adv511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511711 ≤ f) :
    (1 + 1/((511711 : ℕ) : ℚ)) * weight common p ≤ weight common 511711 := by
  have upper := (shape (common := common) hp).2
  rcases nx511711 hp hd least with far
  · exact far_step (c:=511711) (N:=32749503) (by norm_num) far upper (by norm_num [weight])

theorem adv639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 639949 ≤ f) :
    (1 + 1/((639949 : ℕ) : ℚ)) * weight common p ≤ weight common 639949 := by
  have upper := (shape (common := common) hp).2
  rcases nx639949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=639949) (N:=40956735) (by norm_num) far upper (by norm_num [weight])

theorem adv2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2046349 ≤ f) :
    (1 + 1/((2046349 : ℕ) : ℚ)) * weight common p ≤ weight common 2046349 := by
  have upper := (shape (common := common) hp).2
  rcases nx2046349 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=2046349) (N:=130966335) (by norm_num) far upper (by norm_num [weight])

theorem adv3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3197449 ≤ f) :
    (1 + 1/((3197449 : ℕ) : ℚ)) * weight common p ≤ weight common 3197449 := by
  have upper := (shape (common := common) hp).2
  rcases nx3197449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3197449) (N:=204636735) (by norm_num) far upper (by norm_num [weight])

theorem adv3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3999949 ≤ f) :
    (1 + 1/((3999949 : ℕ) : ℚ)) * weight common p ≤ weight common 3999949 := by
  have upper := (shape (common := common) hp).2
  rcases nx3999949 hp hd least with far
  · exact far_step (c:=3999949) (N:=255996735) (by norm_num) far upper (by norm_num [weight])

theorem adv12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12798979 ≤ f) :
    (1 + 1/((12798979 : ℕ) : ℚ)) * weight common p ≤ weight common 12798979 := by
  have upper := (shape (common := common) hp).2
  rcases nx12798979 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12798979) (N:=819134655) (by norm_num) far upper (by norm_num [weight])

set_option maxHeartbeats 2000000 in
theorem advance {P : Finset ℕ} {p c : ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (different : weight common c ≠ ((c:ℚ)+1)/((c:ℚ)-1))
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → v = 823)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v = 313) (hsupplier : SupplierCondition common P) :
    (1 + 1/(c : ℚ)) * weight common p ≤ weight common c := by
  have upper := (shape (common := common) hp).2
  rcases special_of_ne different with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 hd).elim
  · rcases nx7_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=7) (N:=97) (by norm_num) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by norm_num) (by norm_num) (by decide) h
      omega
    rcases nx13_no37 hp hd h3 no7 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=13) (N:=337) (by norm_num) far upper (by norm_num [weight])
  · rcases nx19_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=19) (N:=151) (by norm_num) far upper (by norm_num [weight])
  · rcases nx31_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=31) (N:=433) (by norm_num) far upper (by norm_num [weight])
  · rcases nx37_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=37) (N:=739) (by norm_num) far upper (by norm_num [weight])
  · exact adv61 hp hd least
  · exact adv73 hp hd least
  · rcases nx79_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=79) (N:=631) (by norm_num) far upper (by norm_num [weight])
  · rw [h103 p present hd]; norm_num [weight]
  · cases common
    · rcases nx127 hp hd least with heq | hfar
      · subst p; norm_num [weight]
      · exact far_step (c := 127) (N := 8127) (by decide) hfar upper (by norm_num [weight])
    · exact far_step (c := 127) (N := 50545) (by decide)
        (by simpa using hsupplier.1 p present hd) upper (by norm_num [weight])
  · rw [h157 p present hd]; norm_num [weight]
  · rcases nx313_tight hp hd least with heq | hfar
    · subst p; norm_num [weight]
    · exact far_step (c := 313) (N := 15649) (by decide) hfar upper (by norm_num [weight])
  · cases common
    · have far : 6367 ≤ p := by
        rcases nx199 hp hd least with heq | heq | heq | hfar
        · have hne : p ≠ 397 := by simpa using hsupplier.2 p present hd
          exact (hne heq).elim
        · omega
        · omega
        · omega
      exact far_step (c := 199) (N := 6367) (by decide) far upper (by norm_num [weight])
    · exact far_step (c := 199) (N := 50545) (by decide)
        (by simpa using hsupplier.2 p present hd) upper (by norm_num [weight])
  · exact adv397 hp hd least
  · exact adv487 hp hd least
  · exact far_step (c:=823) (N:=41149) (by norm_num)
      (nx823_tight hp hd least) upper (by norm_num [weight])
  · exact adv499 hp hd least
  · exact adv997 hp hd least
  · exact adv1249 hp hd least
  · exact adv1279 hp hd least
  · exact adv1459 hp hd least
  · exact adv1951 hp hd least
  · exact adv1993 hp hd least
  · exact adv1999 hp hd least
  · exact adv2539 hp hd least
  · exact adv2557 hp hd least
  · exact adv2917 hp hd least
  · exact adv3049 hp hd least
  · exact adv4999 hp hd least
  · exact far_step (c := 2503) (N := 20023) (by decide)
      (nx2503_tight hp hd least) upper (by norm_num [weight])
  · exact adv5077 hp hd least
  · exact adv5113 hp hd least
  · exact adv5119 hp hd least
  · exact adv6367 hp hd least
  · exact adv9949 hp hd least
  · exact adv12703 hp hd least
  · exact adv12799 hp hd least
  · exact adv15583 hp hd least
  · exact adv15607 hp hd least
  · exact adv15991 hp hd least
  · exact adv24979 hp hd least
  · exact adv25579 hp hd least
  · exact adv29179 hp hd least
  · exact adv31981 hp hd least
  · exact adv39019 hp hd least
  · exact adv39979 hp hd least
  · exact adv40927 hp hd least
  · exact adv46687 hp hd least
  · exact adv49957 hp hd least
  · exact adv51157 hp hd least
  · exact adv51199 hp hd least
  · exact adv63949 hp hd least
  · exact adv79999 hp hd least
  · exact adv81853 hp hd least
  · exact adv97549 hp hd least
  · exact adv102397 hp hd least
  · exact adv126949 hp hd least
  · exact adv127849 hp hd least
  · exact adv199831 hp hd least
  · exact adv204793 hp hd least
  · exact adv319831 hp hd least
  · exact adv497449 hp hd least
  · exact adv511579 hp hd least
  · exact adv511591 hp hd least
  · exact adv511711 hp hd least
  · exact adv639949 hp hd least
  · exact adv2046349 hp hd least
  · exact adv3197449 hp hd least
  · exact adv3999949 hp hd least
  · exact adv12798979 hp hd least

theorem impossible {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h103 : ∀ v ∈ P, 103 ∣ v+1 → v = 823)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v = 313) (hsupplier : SupplierCondition common P) : False := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  obtain ⟨L,hLP,leaf,main⟩ := master_gen hP (hK5 e) hK0 E (weight common)
    (fun p hp => shape (common := common) (hP p hp).1)
    (fun p hp c _ hd least different => advance (hP p hp).1 hd (h3cl p hp)
      least different hp h103 h157 hsupplier)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5 :=
    fun q hq c prime n2 dvd => Finset.mem_singleton.mp (leaf q hq c prime n2 dvd)
  have pos (p : ℕ) (hp : p ∈ P) : 0 < weight common p :=
    lt_of_lt_of_le (by positivity) (shape (common := common) (hP p hp).1).1
  have hm := mersenne_refined (weight common) (L.filter (fun q => ¬5 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf5 q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨pos q (hLP (Finset.mem_filter.mp hq).1),
      (shape (common := common) (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩) (by cases common <;> norm_num [weight])
  set S := L.filter (fun x => 5 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
    intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (hleaf5 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
      have h5o : Odd (5 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
      rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
        (Nat.prime_five.dvd_of_dvd_pow (hkj ▸ hq5)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hW : ∀ q ∈ leafSet, 1 ≤ weight common q := by
    intro q hq
    simp only [leafSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases common <;> norm_num [weight]
  have hz := five_leaves (S:=S) (β:=weight common)
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape (common := common) (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform hW
  have hprodW : (0:ℚ) ≤ ∏ q ∈ leafSet, (weight common) q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by cases common <;> norm_num [weight])
  have product : (∏ q ∈ L, (weight common) q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), (weight common) q) *
      ∏ q ∈ S, (weight common) q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) (weight common), mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
      ((weight common 3 * weight common 7 * weight common 31 * weight common 127 * weight common 8191) * (32768 / 32767) *
        ((∏ q ∈ leafSet, (weight common) q) * tailFactor)) < 2 := by
    cases common <;> norm_num [weight, tailFactor, leafSet, Finset.prod_insert]
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (mul_nonneg (by cases common <;> norm_num [weight]) (mul_nonneg hprodW (by norm_num [tailFactor]))) hnum


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (largeExp : 283 < n.factorization 5)
    (h103 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)),
      103 ∣ p + 1 → p = 823)
    (h157 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)),
      157 ∣ p + 1 → p = 313)
    (hsupplier : SupplierCondition common
      ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)))) : padicValNat 2 n ≤ 19 := by
  by_contra! large
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨hP, _, balance⟩ := setup hn onlyFive
  obtain ⟨_, _, _, _, _, _, _, coreSupplies⟩ := facts hP (hK5 (n.factorization 5)) balance
  have h3 : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + (5 : ℕ) ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (by simpa using Nat.odd_iff.mp oddExp))
  exact impossible largeExp hm20 hP balance
    (coreSupplies 3 (by decide) (by decide) (by decide) h3) h103 h157 hsupplier

end FermatFiveTightSupplier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1

open scoped Classical BigOperators

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ p=823 ∧ r=313) → 397 ∣ n → 2539 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ p=823 ∧ r=313) → 397 ∣ n → ¬2539 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2 P hsup
  obtain ⟨p, hp, r, hr, hp103, hr157, up, ur, hpne, hp823, hrCase⟩ := hsup
  have supplies103 : ∀ v ∈ P, 103 ∣ v + 1 → v = 823 := by
    intro v hv hd
    exact (up v hv hd).trans hp823
  rcases hrCase with near | far
  · by_cases present397 : 397 ∣ n
    · have exactSuppliers : ∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
          (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
          p≠r ∧ p=823 ∧ r=313 := ⟨p, hp, r, hr, hp103, hr157, up, ur, hpne, hp823, near⟩
      by_cases present2539 : 2539 ∣ n
      · exact (hA n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2
          exactSuppliers present397 present2539).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hB n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2
          exactSuppliers present397 present2539).trans ((le_max_right _ _).trans (le_max_right _ _))
    have otherSuppliers : FermatFiveTightSupplier.SupplierCondition false P := by
      refine ⟨fun _ _ _ => trivial, ?_⟩
      intro q hq _ hqeq
      subst q
      exact present397 (Nat.dvd_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
    exact (FermatFiveTightSupplier.bound hn hiff heodd he283 supplies103
      (fun q hq hd => (ur q hq hd).trans near) otherSuppliers).trans (le_max_left _ _)
  · exact (FermatFiveFarSupplier.bound hn hiff heodd he283 supplies103
      (fun q hq hd => (ur q hq hd) ▸ far)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1
