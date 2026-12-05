import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1

/-!
The large 103-supplier case is reduced to the configurations containing
397 and 997. The abundance estimates also exclude 15493. Its successor
supplies both 61 and 127, constraining the contribution along the chain
above 31. The remaining hypotheses distinguish the presence of 2539 and
record the supplier and seed restrictions proved here.
-/

/-! The large supplier of 103 and the supplier 313 of 157 constrain the support.

The telescoping estimates and forest method are from @DPS0340's reduction
in PR #44600. The weight and short successor tables are adapted from
@AllInStride's accepted proof #62849, itself following @hkvst for the leaf
rectangle. The refined 103-supplier route uses the additional 823 row. -/

namespace FermatFiveH3Abundance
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

private inductive Branch where
  | without397
  | without997
  | with15493
  deriving DecidableEq

@[simp] theorem without397_ne_without997 : Branch.without397 ≠ Branch.without997 := by decide
@[simp] theorem without397_ne_with15493 : Branch.without397 ≠ Branch.with15493 := by decide
@[simp] theorem without997_ne_without397 : Branch.without997 ≠ Branch.without397 := by decide
@[simp] theorem without997_ne_with15493 : Branch.without997 ≠ Branch.with15493 := by decide
@[simp] theorem with15493_ne_without397 : Branch.with15493 ≠ Branch.without397 := by decide
@[simp] theorem with15493_ne_without997 : Branch.with15493 ≠ Branch.without997 := by decide

private def Condition (mode : Branch) (P : Finset ℕ) : Prop :=
  match mode with
  | .without397 => 397 ∉ P
  | .without997 => 997 ∉ P
  | .with15493 =>
    (∀ p ∈ P, 31 ∣ p+1 → p = 61) ∧
    (∀ p ∈ P, 61 ∣ p+1 → p = 15493) ∧
    (∀ p ∈ P, 127 ∣ p+1 → p = 15493)

private def weight (mode : Branch) (p : ℕ) : ℚ :=
  if p = 3 then 4/3 else
  if p = 7 then 220/177 else
  if p = 13 then 385/354 else
  if p = 19 then 54851461813/50000000000 else
  if p = 31 then (if mode = .with15493 then (32/31)*(62/61)*(15494/15492) else 1051550626413/1000000000000) else
  if p = 37 then 1042177774447/1000000000000 else
  if p = 61 then (if mode = .with15493 then (62/61)*(15494/15492) else 1018689669337/1000000000000) else
  if p = 73 then 50737602177/50000000000 else
  if p = 79 then 10240/10011 else
  if p = 103 then 715/708 else
  if p = 127 then (if mode = .with15493 then 128/127 else (128/127)*(62537316189/62500000000)) else
  if p = 157 then 10112/10011 else
  if p = 313 then 10048/10011 else
  if p = 199 then (if mode = .without397 then 3200/3183 else (200/199)*(200520193719/200000000000)) else
  if p = 397 then 200520193719/200000000000 else
  if p = 487 then 1002259190799/1000000000000 else
  if p = 823 then 10300/10287 else
  if p = 499 then (if mode = .without997 then 16000/15967 else 501764014113/500000000000) else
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

variable {mode : Branch}

set_option maxHeartbeats 2000000 in
theorem shape {p : ℕ} (hp : p.Prime) :
    1 + 1/(p : ℚ) ≤ weight mode p ∧ weight mode p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases special : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨ p = 103 ∨ p = 127 ∨ p = 157 ∨ p = 313 ∨ p = 199 ∨ p = 397 ∨ p = 487 ∨ p = 823 ∨ p = 499 ∨ p = 997 ∨ p = 1249 ∨ p = 1279 ∨ p = 1459 ∨ p = 1951 ∨ p = 1993 ∨ p = 1999 ∨ p = 2539 ∨ p = 2557 ∨ p = 2917 ∨ p = 3049 ∨ p = 4999 ∨ p = 2503 ∨ p = 5077 ∨ p = 5113 ∨ p = 5119 ∨ p = 6367 ∨ p = 9949 ∨ p = 12703 ∨ p = 12799 ∨ p = 15583 ∨ p = 15607 ∨ p = 15991 ∨ p = 24979 ∨ p = 25579 ∨ p = 29179 ∨ p = 31981 ∨ p = 39019 ∨ p = 39979 ∨ p = 40927 ∨ p = 46687 ∨ p = 49957 ∨ p = 51157 ∨ p = 51199 ∨ p = 63949 ∨ p = 79999 ∨ p = 81853 ∨ p = 97549 ∨ p = 102397 ∨ p = 126949 ∨ p = 127849 ∨ p = 199831 ∨ p = 204793 ∨ p = 319831 ∨ p = 497449 ∨ p = 511579 ∨ p = 511591 ∨ p = 511711 ∨ p = 639949 ∨ p = 2046349 ∨ p = 3197449 ∨ p = 3999949 ∨ p = 12798979
  · rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases mode <;> norm_num [weight]
  · push Not at special
    obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h313, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h2503, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := special
    simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h313, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h2503, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979]
    exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxHeartbeats 2000000 in
theorem special_of_ne {c : ℕ} (different : weight mode c ≠ ((c:ℚ)+1)/((c:ℚ)-1)) :
    c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 19 ∨ c = 31 ∨ c = 37 ∨ c = 61 ∨ c = 73 ∨ c = 79 ∨ c = 103 ∨ c = 127 ∨ c = 157 ∨ c = 313 ∨ c = 199 ∨ c = 397 ∨ c = 487 ∨ c = 823 ∨ c = 499 ∨ c = 997 ∨ c = 1249 ∨ c = 1279 ∨ c = 1459 ∨ c = 1951 ∨ c = 1993 ∨ c = 1999 ∨ c = 2539 ∨ c = 2557 ∨ c = 2917 ∨ c = 3049 ∨ c = 4999 ∨ c = 2503 ∨ c = 5077 ∨ c = 5113 ∨ c = 5119 ∨ c = 6367 ∨ c = 9949 ∨ c = 12703 ∨ c = 12799 ∨ c = 15583 ∨ c = 15607 ∨ c = 15991 ∨ c = 24979 ∨ c = 25579 ∨ c = 29179 ∨ c = 31981 ∨ c = 39019 ∨ c = 39979 ∨ c = 40927 ∨ c = 46687 ∨ c = 49957 ∨ c = 51157 ∨ c = 51199 ∨ c = 63949 ∨ c = 79999 ∨ c = 81853 ∨ c = 97549 ∨ c = 102397 ∨ c = 126949 ∨ c = 127849 ∨ c = 199831 ∨ c = 204793 ∨ c = 319831 ∨ c = 497449 ∨ c = 511579 ∨ c = 511591 ∨ c = 511711 ∨ c = 639949 ∨ c = 2046349 ∨ c = 3197449 ∨ c = 3999949 ∨ c = 12798979 := by
  by_contra h
  push Not at h
  obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h313, h199, h397, h487, h823, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h2503, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := h
  exact different (by simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h313, if_neg h199, if_neg h397, if_neg h487, if_neg h823, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h2503, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979])

theorem adv61_default {p : ℕ} (normal : mode ≠ .with15493) (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 61 ≤ f) :
    (1 + 1/((61 : ℕ) : ℚ)) * weight mode p ≤ weight mode 61 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx61 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight, normal]
  · subst p; norm_num [weight, normal]
  · subst p; norm_num [weight, normal]
  · exact far_step (c:=61) (N:=3903) (by norm_num) far upper (by norm_num [weight, normal])

theorem adv73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 73 ≤ f) :
    (1 + 1/((73 : ℕ) : ℚ)) * weight mode p ≤ weight mode 73 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx73 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=73) (N:=4671) (by norm_num) far upper (by norm_num [weight])

theorem adv397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 397 ≤ f) :
    (1 + 1/((397 : ℕ) : ℚ)) * weight mode p ≤ weight mode 397 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=397) (N:=25407) (by norm_num) far upper (by norm_num [weight])

theorem adv487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 487 ≤ f) :
    (1 + 1/((487 : ℕ) : ℚ)) * weight mode p ≤ weight mode 487 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx487 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=487) (N:=31167) (by norm_num) far upper (by norm_num [weight])

theorem adv499_default {p : ℕ} (normal : mode ≠ .without997) (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 499 ≤ f) :
    (1 + 1/((499 : ℕ) : ℚ)) * weight mode p ≤ weight mode 499 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx499 hp hd least with eq | far
  · subst p; norm_num [weight, normal]
  · exact far_step (c:=499) (N:=31935) (by norm_num) far upper (by norm_num [weight, normal])

theorem adv997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 997 ≤ f) :
    (1 + 1/((997 : ℕ) : ℚ)) * weight mode p ≤ weight mode 997 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx997 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=997) (N:=63807) (by norm_num) far upper (by norm_num [weight])

theorem adv1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1249 ≤ f) :
    (1 + 1/((1249 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1249 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1249 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=1249) (N:=79935) (by norm_num) far upper (by norm_num [weight])

theorem adv1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1279 ≤ f) :
    (1 + 1/((1279 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1279 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1279 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1279) (N:=81855) (by norm_num) far upper (by norm_num [weight])

theorem adv1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1459 ≤ f) :
    (1 + 1/((1459 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1459 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1459 hp hd least with eq | eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1459) (N:=93375) (by norm_num) far upper (by norm_num [weight])

theorem adv1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1951 ≤ f) :
    (1 + 1/((1951 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1951 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1951 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1951) (N:=124863) (by norm_num) far upper (by norm_num [weight])

theorem adv1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1993 ≤ f) :
    (1 + 1/((1993 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1993 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1993 hp hd least with far
  · exact far_step (c:=1993) (N:=127551) (by norm_num) far upper (by norm_num [weight])

theorem adv1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 1999 ≤ f) :
    (1 + 1/((1999 : ℕ) : ℚ)) * weight mode p ≤ weight mode 1999 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx1999 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=1999) (N:=127935) (by norm_num) far upper (by norm_num [weight])

theorem adv2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2539 ≤ f) :
    (1 + 1/((2539 : ℕ) : ℚ)) * weight mode p ≤ weight mode 2539 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx2539 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2539) (N:=162495) (by norm_num) far upper (by norm_num [weight])

theorem adv2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2557 ≤ f) :
    (1 + 1/((2557 : ℕ) : ℚ)) * weight mode p ≤ weight mode 2557 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx2557 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=2557) (N:=163647) (by norm_num) far upper (by norm_num [weight])

theorem adv2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2917 ≤ f) :
    (1 + 1/((2917 : ℕ) : ℚ)) * weight mode p ≤ weight mode 2917 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx2917 hp hd least with far
  · exact far_step (c:=2917) (N:=186687) (by norm_num) far upper (by norm_num [weight])

theorem adv3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3049 ≤ f) :
    (1 + 1/((3049 : ℕ) : ℚ)) * weight mode p ≤ weight mode 3049 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx3049 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3049) (N:=195135) (by norm_num) far upper (by norm_num [weight])

theorem adv4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 4999 ≤ f) :
    (1 + 1/((4999 : ℕ) : ℚ)) * weight mode p ≤ weight mode 4999 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx4999 hp hd least with far
  · exact far_step (c:=4999) (N:=319935) (by norm_num) far upper (by norm_num [weight])

theorem adv5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5077 ≤ f) :
    (1 + 1/((5077 : ℕ) : ℚ)) * weight mode p ≤ weight mode 5077 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx5077 hp hd least with far
  · exact far_step (c:=5077) (N:=324927) (by norm_num) far upper (by norm_num [weight])

theorem adv5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5113 ≤ f) :
    (1 + 1/((5113 : ℕ) : ℚ)) * weight mode p ≤ weight mode 5113 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx5113 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=5113) (N:=327231) (by norm_num) far upper (by norm_num [weight])

theorem adv5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 5119 ≤ f) :
    (1 + 1/((5119 : ℕ) : ℚ)) * weight mode p ≤ weight mode 5119 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx5119 hp hd least with far
  · exact far_step (c:=5119) (N:=327615) (by norm_num) far upper (by norm_num [weight])

theorem adv6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 6367 ≤ f) :
    (1 + 1/((6367 : ℕ) : ℚ)) * weight mode p ≤ weight mode 6367 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx6367 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=6367) (N:=407487) (by norm_num) far upper (by norm_num [weight])

theorem adv9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 9949 ≤ f) :
    (1 + 1/((9949 : ℕ) : ℚ)) * weight mode p ≤ weight mode 9949 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx9949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=9949) (N:=636735) (by norm_num) far upper (by norm_num [weight])

theorem adv12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12703 ≤ f) :
    (1 + 1/((12703 : ℕ) : ℚ)) * weight mode p ≤ weight mode 12703 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx12703 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12703) (N:=812991) (by norm_num) far upper (by norm_num [weight])

theorem adv12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12799 ≤ f) :
    (1 + 1/((12799 : ℕ) : ℚ)) * weight mode p ≤ weight mode 12799 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx12799 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12799) (N:=819135) (by norm_num) far upper (by norm_num [weight])

theorem adv15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15583 ≤ f) :
    (1 + 1/((15583 : ℕ) : ℚ)) * weight mode p ≤ weight mode 15583 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx15583 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15583) (N:=997311) (by norm_num) far upper (by norm_num [weight])

theorem adv15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15607 ≤ f) :
    (1 + 1/((15607 : ℕ) : ℚ)) * weight mode p ≤ weight mode 15607 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx15607 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=15607) (N:=998847) (by norm_num) far upper (by norm_num [weight])

theorem adv15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 15991 ≤ f) :
    (1 + 1/((15991 : ℕ) : ℚ)) * weight mode p ≤ weight mode 15991 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx15991 hp hd least with eq | eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=15991) (N:=1023423) (by norm_num) far upper (by norm_num [weight])

theorem adv24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 24979 ≤ f) :
    (1 + 1/((24979 : ℕ) : ℚ)) * weight mode p ≤ weight mode 24979 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx24979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=24979) (N:=1598655) (by norm_num) far upper (by norm_num [weight])

theorem adv25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 25579 ≤ f) :
    (1 + 1/((25579 : ℕ) : ℚ)) * weight mode p ≤ weight mode 25579 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx25579 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=25579) (N:=1637055) (by norm_num) far upper (by norm_num [weight])

theorem adv29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 29179 ≤ f) :
    (1 + 1/((29179 : ℕ) : ℚ)) * weight mode p ≤ weight mode 29179 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx29179 hp hd least with far
  · exact far_step (c:=29179) (N:=1867455) (by norm_num) far upper (by norm_num [weight])

theorem adv31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 31981 ≤ f) :
    (1 + 1/((31981 : ℕ) : ℚ)) * weight mode p ≤ weight mode 31981 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx31981 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=31981) (N:=2046783) (by norm_num) far upper (by norm_num [weight])

theorem adv39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39019 ≤ f) :
    (1 + 1/((39019 : ℕ) : ℚ)) * weight mode p ≤ weight mode 39019 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx39019 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=39019) (N:=2497215) (by norm_num) far upper (by norm_num [weight])

theorem adv39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 39979 ≤ f) :
    (1 + 1/((39979 : ℕ) : ℚ)) * weight mode p ≤ weight mode 39979 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx39979 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=39979) (N:=2558655) (by norm_num) far upper (by norm_num [weight])

theorem adv40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 40927 ≤ f) :
    (1 + 1/((40927 : ℕ) : ℚ)) * weight mode p ≤ weight mode 40927 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx40927 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=40927) (N:=2619327) (by norm_num) far upper (by norm_num [weight])

theorem adv46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 46687 ≤ f) :
    (1 + 1/((46687 : ℕ) : ℚ)) * weight mode p ≤ weight mode 46687 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx46687 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=46687) (N:=2987967) (by norm_num) far upper (by norm_num [weight])

theorem adv49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 49957 ≤ f) :
    (1 + 1/((49957 : ℕ) : ℚ)) * weight mode p ≤ weight mode 49957 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx49957 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=49957) (N:=3197247) (by norm_num) far upper (by norm_num [weight])

theorem adv51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51157 ≤ f) :
    (1 + 1/((51157 : ℕ) : ℚ)) * weight mode p ≤ weight mode 51157 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx51157 hp hd least with far
  · exact far_step (c:=51157) (N:=3274047) (by norm_num) far upper (by norm_num [weight])

theorem adv51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 51199 ≤ f) :
    (1 + 1/((51199 : ℕ) : ℚ)) * weight mode p ≤ weight mode 51199 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx51199 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=51199) (N:=3276735) (by norm_num) far upper (by norm_num [weight])

theorem adv63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 63949 ≤ f) :
    (1 + 1/((63949 : ℕ) : ℚ)) * weight mode p ≤ weight mode 63949 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx63949 hp hd least with eq | eq | far
  · subst p; norm_num [weight]
  · subst p; norm_num [weight]
  · exact far_step (c:=63949) (N:=4092735) (by norm_num) far upper (by norm_num [weight])

theorem adv79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 79999 ≤ f) :
    (1 + 1/((79999 : ℕ) : ℚ)) * weight mode p ≤ weight mode 79999 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx79999 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=79999) (N:=5119935) (by norm_num) far upper (by norm_num [weight])

theorem adv81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 81853 ≤ f) :
    (1 + 1/((81853 : ℕ) : ℚ)) * weight mode p ≤ weight mode 81853 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx81853 hp hd least with far
  · exact far_step (c:=81853) (N:=5238591) (by norm_num) far upper (by norm_num [weight])

theorem adv97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 97549 ≤ f) :
    (1 + 1/((97549 : ℕ) : ℚ)) * weight mode p ≤ weight mode 97549 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx97549 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=97549) (N:=6243135) (by norm_num) far upper (by norm_num [weight])

theorem adv102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 102397 ≤ f) :
    (1 + 1/((102397 : ℕ) : ℚ)) * weight mode p ≤ weight mode 102397 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx102397 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=102397) (N:=6553407) (by norm_num) far upper (by norm_num [weight])

theorem adv126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 126949 ≤ f) :
    (1 + 1/((126949 : ℕ) : ℚ)) * weight mode p ≤ weight mode 126949 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx126949 hp hd least with far
  · exact far_step (c:=126949) (N:=8124735) (by norm_num) far upper (by norm_num [weight])

theorem adv127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 127849 ≤ f) :
    (1 + 1/((127849 : ℕ) : ℚ)) * weight mode p ≤ weight mode 127849 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx127849 hp hd least with far
  · exact far_step (c:=127849) (N:=8182335) (by norm_num) far upper (by norm_num [weight])

theorem adv199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 199831 ≤ f) :
    (1 + 1/((199831 : ℕ) : ℚ)) * weight mode p ≤ weight mode 199831 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx199831 hp hd least with far
  · exact far_step (c:=199831) (N:=12789183) (by norm_num) far upper (by norm_num [weight])

theorem adv204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 204793 ≤ f) :
    (1 + 1/((204793 : ℕ) : ℚ)) * weight mode p ≤ weight mode 204793 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx204793 hp hd least with far
  · exact far_step (c:=204793) (N:=13106751) (by norm_num) far upper (by norm_num [weight])

theorem adv319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 319831 ≤ f) :
    (1 + 1/((319831 : ℕ) : ℚ)) * weight mode p ≤ weight mode 319831 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx319831 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=319831) (N:=20469183) (by norm_num) far upper (by norm_num [weight])

theorem adv497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 497449 ≤ f) :
    (1 + 1/((497449 : ℕ) : ℚ)) * weight mode p ≤ weight mode 497449 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx497449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=497449) (N:=31836735) (by norm_num) far upper (by norm_num [weight])

theorem adv511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511579 ≤ f) :
    (1 + 1/((511579 : ℕ) : ℚ)) * weight mode p ≤ weight mode 511579 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx511579 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511579) (N:=32741055) (by norm_num) far upper (by norm_num [weight])

theorem adv511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511591 ≤ f) :
    (1 + 1/((511591 : ℕ) : ℚ)) * weight mode p ≤ weight mode 511591 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx511591 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=511591) (N:=32741823) (by norm_num) far upper (by norm_num [weight])

theorem adv511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 511711 ≤ f) :
    (1 + 1/((511711 : ℕ) : ℚ)) * weight mode p ≤ weight mode 511711 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx511711 hp hd least with far
  · exact far_step (c:=511711) (N:=32749503) (by norm_num) far upper (by norm_num [weight])

theorem adv639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 639949 ≤ f) :
    (1 + 1/((639949 : ℕ) : ℚ)) * weight mode p ≤ weight mode 639949 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx639949 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=639949) (N:=40956735) (by norm_num) far upper (by norm_num [weight])

theorem adv2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 2046349 ≤ f) :
    (1 + 1/((2046349 : ℕ) : ℚ)) * weight mode p ≤ weight mode 2046349 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx2046349 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=2046349) (N:=130966335) (by norm_num) far upper (by norm_num [weight])

theorem adv3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3197449 ≤ f) :
    (1 + 1/((3197449 : ℕ) : ℚ)) * weight mode p ≤ weight mode 3197449 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx3197449 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=3197449) (N:=204636735) (by norm_num) far upper (by norm_num [weight])

theorem adv3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 3999949 ≤ f) :
    (1 + 1/((3999949 : ℕ) : ℚ)) * weight mode p ≤ weight mode 3999949 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx3999949 hp hd least with far
  · exact far_step (c:=3999949) (N:=255996735) (by norm_num) far upper (by norm_num [weight])

theorem adv12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → 12798979 ≤ f) :
    (1 + 1/((12798979 : ℕ) : ℚ)) * weight mode p ≤ weight mode 12798979 := by
  have upper := (shape (mode := mode) hp).2
  rcases nx12798979 hp hd least with eq | far
  · subst p; norm_num [weight]
  · exact far_step (c:=12798979) (N:=819134655) (by norm_num) far upper (by norm_num [weight])

set_option maxHeartbeats 2000000 in
theorem advance {P : Finset ℕ} {p c : ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (different : weight mode c ≠ ((c:ℚ)+1)/((c:ℚ)-1))
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v = 313) (hsupplier : Condition mode P) :
    (1 + 1/(c : ℚ)) * weight mode p ≤ weight mode c := by
  have upper := (shape (mode := mode) hp).2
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
  · by_cases special : mode = .with15493
    · subst mode
      rw [hsupplier.1 p present hd]
      norm_num [weight]
    · rcases nx31_no3 hp hd h3 with eq | far
      · subst p; norm_num [weight, special]
      · exact far_step (c:=31) (N:=433) (by norm_num) far upper (by norm_num [weight, special])
  · rcases nx37_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=37) (N:=739) (by norm_num) far upper (by norm_num [weight])
  · by_cases special : mode = .with15493
    · subst mode
      rw [hsupplier.2.1 p present hd]
      norm_num [weight]
    · exact adv61_default special hp hd least
  · exact adv73 hp hd least
  · rcases nx79_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=79) (N:=631) (by norm_num) far upper (by norm_num [weight])
  · exact far_step (c := 103) (N := 11329) (by decide) (h103 p present hd) upper (by norm_num [weight])
  · by_cases special : mode = .with15493
    · subst mode
      have eq := hsupplier.2.2 p present hd
      subst p
      have bad := least 61 (by decide) (by decide) (by decide) (by decide)
      omega
    · rcases nx127 hp hd least with heq | hfar
      · subst p; norm_num [weight, special]
      · exact far_step (c := 127) (N := 8127) (by decide) hfar upper (by norm_num [weight, special])
  · rw [h157 p present hd]; norm_num [weight]
  · rcases nx313_tight hp hd least with heq | hfar
    · subst p; norm_num [weight]
    · exact far_step (c := 313) (N := 15649) (by decide) hfar upper (by norm_num [weight])
  · rcases nx199 hp hd least with eq | eq | eq | far
    · subst p
      by_cases special : mode = .without397
      · subst mode
        exact (hsupplier present).elim
      · norm_num [weight, special]
    · exact far_step (c := 199) (N := 6367) (by decide) (by omega) upper
        (by cases mode <;> norm_num [weight])
    · exact far_step (c := 199) (N := 6367) (by decide) (by omega) upper
        (by cases mode <;> norm_num [weight])
    · exact far_step (c := 199) (N := 6367) (by decide) (by omega) upper
        (by cases mode <;> norm_num [weight])
  · exact adv397 hp hd least
  · exact adv487 hp hd least
  · exact far_step (c:=823) (N:=41149) (by norm_num)
      (nx823_tight hp hd least) upper (by norm_num [weight])
  · by_cases special : mode = .without997
    · subst mode
      rcases nx499 hp hd least with eq | far
      · subst p
        exact (hsupplier present).elim
      · exact far_step (c := 499) (N := 31935) (by decide) far upper (by norm_num [weight])
    · exact adv499_default special hp hd least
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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem impossible {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v = 313) (hsupplier : Condition mode P) : False := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  obtain ⟨L,hLP,leaf,main⟩ := master_gen hP (hK5 e) hK0 E (weight mode)
    (fun p hp => shape (mode := mode) (hP p hp).1)
    (fun p hp c _ hd least different => advance (hP p hp).1 hd (h3cl p hp)
      least different hp h103 h157 hsupplier)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5 :=
    fun q hq c prime n2 dvd => Finset.mem_singleton.mp (leaf q hq c prime n2 dvd)
  have pos (p : ℕ) (hp : p ∈ P) : 0 < weight mode p :=
    lt_of_lt_of_le (by positivity) (shape (mode := mode) (hP p hp).1).1
  have hm := mersenne_refined (weight mode) (L.filter (fun q => ¬5 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf5 q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨pos q (hLP (Finset.mem_filter.mp hq).1),
      (shape (mode := mode) (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩) (by cases mode <;> norm_num [weight])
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
  have hW : ∀ q ∈ leafSet, 1 ≤ weight mode q := by
    intro q hq
    simp only [leafSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases mode <;> norm_num [weight]
  have hz := five_leaves (S:=S) (β:=weight mode)
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape (mode := mode) (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform hW
  have hprodW : (0:ℚ) ≤ ∏ q ∈ leafSet, (weight mode) q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by cases mode <;> norm_num [weight])
  have product : (∏ q ∈ L, (weight mode) q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), (weight mode) q) *
      ∏ q ∈ S, (weight mode) q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) (weight mode), mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
      ((weight mode 3 * weight mode 7 * weight mode 31 * weight mode 127 * weight mode 8191) * (32768 / 32767) *
        ((∏ q ∈ leafSet, (weight mode) q) * tailFactor)) < 2 := by
    cases mode <;> norm_num [weight, tailFactor, leafSet, Finset.prod_insert]
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (mul_nonneg (by cases mode <;> norm_num [weight]) (mul_nonneg hprodW (by norm_num [tailFactor]))) hnum


end FermatFiveH3Abundance

/-!
Auxiliary supplier facts for the large 103-supplier branch.
The 409 divisor bound reproduces @bdolan02's accepted argument using
@ayutaz's eight exclusions from desk note #211428 and the Cunningham
Project's Table 5+. The ledger and seed periods are from @adammcarter.
-/

open scoped BigOperators

namespace FermatFiveH3Exponent

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 (esieve odd_divisor_mod_six odd_of_dvd_odd)

/-- The Cunningham factor used at exponent 397 is prime. -/
theorem witness_prime : Nat.Prime 37372787 := by
  refine lucas_primality 37372787 (2 : ZMod 37372787) (by reduce_mod_char) (fun q hq divides => ?_)
  have factors : 37372787 - 1 = ([2, 11, 11, 389, 397] : List ℕ).prod := by decide
  rw [factors] at divides
  obtain ⟨r, mem, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  have hr : r.Prime := by rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- The contradiction uses the square of 3 in the successor of the forced prime. -/
theorem not_dvd_397 {a e : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    ¬ 397 ∣ e := by
  intro divides
  have lift : 1 + (5 : ℕ)^397 ∣ 1 + 5^e :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp))
  have witness : 37372787 ∣ 1 + (5 : ℕ)^397 := by decide +kernel
  obtain ⟨_, _, _, _, _, squareFreeSucc, inSupport, _⟩ := facts primes (hK5 e) balance
  have forced := inSupport 37372787 witness_prime (by decide) (by decide) (witness.trans lift)
  exact squareFreeSucc 3 Nat.prime_three (by decide) (by decide) 37372787 forced (by decide)

/-- An odd divisor congruent to 2 modulo 3 supplies a prime of that residue. -/
private theorem excluded_by_factor {a e d w : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    (residue : w % 6 = 5) (factor : w ∣ 1 + 5^d) : ¬ d ∣ e := by
  intro divides
  obtain ⟨r, hr, hrw, hr3⟩ := exists_prime_mod3 w (by omega)
  have hit : r ∣ 1 + 5^e := (hrw.trans factor).trans
    (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp)))
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hr5 : r ≠ 5 := by
    rintro rfl
    have he : e ≠ 0 := by rintro rfl; simp at oddExp
    exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left (dvd_pow_self 5 he)).mp hit)
  obtain ⟨_, _, _, _, _, _, inSupport, uniqueSource⟩ := facts primes (hK5 e) balance
  have mem := inSupport r hr hr2 (by simpa using hr5) hit
  have three : 3 ∣ 1 + 5^e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  exact uniqueSource 3 Nat.prime_three (by decide) (by decide) three r mem (by omega)

/-- Divisibility certificates for the eight smaller exclusions reported by ayutaz. -/
private theorem earlier_factors {p : ℕ} (lo : 283 < p) (hi : p < 409)
    (hp : p.Prime) (residue : p % 6 = 1) (ne : p ≠ 397) :
    ∃ w : ℕ, w % 6 = 5 ∧ w ∣ 1 + 5^p := by
  have table : ∀ i : Fin 409, 283 < i.val → i.val.Prime → i.val % 6 = 1 → i.val ≠ 397 →
      i.val ∈ ([307, 313, 331, 337, 349, 367, 373, 379] : List ℕ) := by decide +kernel
  have mem := table ⟨p, hi⟩ lo hp residue ne
  change p ∈ ([307, 313, 331, 337, 349, 367, 373, 379] : List ℕ) at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1229, by decide, by decide +kernel⟩
  · exact ⟨90107330782710173585723984396630473536745919968792358417711960610369521, by decide, by decide +kernel⟩
  · exact ⟨48989, by decide, by decide +kernel⟩
  · exact ⟨99347042703101, by decide, by decide +kernel⟩
  · exact ⟨8942070323, by decide, by decide +kernel⟩
  · exact ⟨73219364069, by decide, by decide +kernel⟩
  · exact ⟨11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201, by decide, by decide +kernel⟩
  · exact ⟨37850067509, by decide, by decide +kernel⟩

/-- Under the raw balance every prime divisor of the odd exponent is at least 409. -/
theorem prime_divisor_ge_409 {a e : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ e) : 409 ≤ p := by
  have parity := Nat.odd_iff.mp oddExp
  have mult := mod_of_dvd_odd hd parity
  have res := odd_divisor_mod_six primes balance (odd_of_dvd_odd hd parity)
    (one_add_pow_dvd_of_odd_mul mult)
  have lo : 283 < p := by
    by_contra! small
    have ntwo : p ≠ 2 := fun eq => oddExp.not_two_dvd_nat (eq ▸ hd)
    have := hp.two_le
    exact esieve primes balance p (by omega) small (by omega) mult
  by_contra! hi
  by_cases eq : p = 397
  · exact not_dvd_397 primes oddExp balance (eq ▸ hd)
  · obtain ⟨w, hm, hw⟩ := earlier_factors lo hi hp res eq
    exact excluded_by_factor primes oddExp balance hm hw hd


end FermatFiveH3Exponent

/-! Closed arithmetic certificates for small repeated-five seed primes. -/

namespace FermatFiveSeedFloorTable

private def candidatePrimes : List ℕ :=
  [2803, 3967, 4723, 4783, 5683, 5827, 7207, 8167, 8563, 8887, 9403, 10243,
    10567, 12487, 13309, 14143, 14563, 14683, 16603, 17167, 18223, 19087, 19507, 19843]

private def modPower (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel + 1, m =>
      let x := modPower p fuel (m/2)
      (x*x*5^(m%2)) % p

private theorem modPower_correct (p fuel m : ℕ) (hm : m < 2^fuel) :
    modPower p fuel m = 5^m % p := by
  induction fuel generalizing m with
  | zero =>
    have h : m = 0 := by simpa using hm
    subst m
    rfl
  | succ fuel ih =>
    have hhalf : m/2 < 2^fuel := by rw [pow_succ] at hm; omega
    simp only [modPower, ih _ hhalf]
    have key : (5^(m/2)%p * (5^(m/2)%p)) % p = (5^(m/2)*5^(m/2))%p := by
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [← Nat.mod_mul_mod, key, Nat.mod_mul_mod, ← pow_add, ← pow_add]
    rw [show m/2 + m/2 + m%2 = m by omega]

private def screened (multiplier m : ℕ) : Bool :=
  let p := 6 * m * multiplier + 1
  if 409 ≤ m ∧ 1 ≤ multiplier ∧ p < 20000 ∧ m.minFac = m ∧ p.minFac = p ∧
      (1 + modPower p 12 m) % p = 0 then
    decide (p ∈ candidatePrimes)
  else true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem screened_table :
    (List.range 9).all (fun j => (List.range 3400).all (screened j)) = true :=
  by decide +kernel

theorem candidates (multiplier : Fin 9) (high : Fin 34) (low : Fin 100) :
    let m := 100 * high.val + low.val
    let p := 6 * m * multiplier.val + 1
    409 ≤ m → 1 ≤ multiplier.val → p < 20000 → m.Prime → p.Prime →
      p ∣ 1 + 5 ^ m → p ∈ candidatePrimes := by
  let m := 100 * high.val + low.val
  let p := 6 * m * multiplier.val + 1
  change 409 ≤ m → 1 ≤ multiplier.val → p < 20000 → m.Prime → p.Prime →
    p ∣ 1 + 5 ^ m → p ∈ candidatePrimes
  intro h lo small primeM primeP hd
  have hm : m < 3400 := by dsimp [m]; have := high.isLt; have := low.isLt; omega
  have hmod : (1 + modPower p 12 m) % p = 0 := by
    rw [modPower_correct]
    · simpa only [Nat.add_mod_mod] using Nat.mod_eq_zero_of_dvd hd
    · omega
  have rows := List.all_eq_true.mp screened_table multiplier.val (List.mem_range.mpr multiplier.isLt)
  have hit := List.all_eq_true.mp rows m (List.mem_range.mpr hm)
  have good : 409 ≤ m ∧ 1 ≤ multiplier.val ∧ p < 20000 ∧ m.minFac = m ∧ p.minFac = p ∧
      (1 + modPower p 12 m) % p = 0 :=
    ⟨h, lo, small, primeM.minFac_eq, primeP.minFac_eq, hmod⟩
  simpa only [screened, show 6*m*multiplier.val+1 = p by rfl, if_pos good, decide_eq_true_eq] using hit

end FermatFiveSeedFloorTable

/-!
The fixed-five ledger excludes small repeated-five seed primes.
The underlying ledger facts follow @adammcarter's accepted reduction.
The exact application uses @bdolan02's published 409 lower bound.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

namespace FermatFiveSeedFloorCore

open FermatFiveSeedFloorTable (candidatePrimes)

private def CheckedRows : Prop := ∀ multiplier : Fin 9, ∀ high : Fin 34, ∀ low : Fin 100,
    let m := 100 * high.val + low.val
    let p := 6 * m * multiplier.val + 1
    409 ≤ m → 1 ≤ multiplier.val → p < 20000 → m.Prime → p.Prime →
      p ∣ 1 + 5 ^ m → p ∈ candidatePrimes

private theorem candidate_of_small (cert : CheckedRows) {p e : ℕ} (prime : p.Prime) (p6 : p % 6 = 1)
    (small : p < 20000) (div : p ∣ 1 + 5 ^ e)
    (floor : ∀ r : ℕ, r.Prime → r ∣ e → 409 ≤ r) : p ∈ candidatePrimes := by
  have p7 : 7 ≤ p := by have := prime.two_le; omega
  letI : Fact p.Prime := ⟨prime⟩
  have z5 : (5 : ZMod p) ≠ 0 := by
    intro hz
    have dvd := (ZMod.natCast_eq_zero_iff 5 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 5) dvd
    omega
  have hNeg : (5 : ZMod p) ^ e = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (1 + 5 ^ e) p).mpr div
    push_cast at z
    exact eq_neg_of_add_eq_zero_right z
  have hNe : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hh := congrArg (fun x : ZMod p => x + 1) h
    have hz : ((2 : ℕ) : ZMod p) = 0 := by simpa [one_add_one_eq_two] using hh.symm
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  let d := orderOf (5 : ZMod p)
  have hdP : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one z5
  have hd2E : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 e, pow_mul, hNeg]
    norm_num)
  have notE : ¬ d ∣ e := fun hd =>
    hNe (hNeg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have evenD : Even d := by
    by_contra! h
    have hc : d.Coprime 2 := (Nat.not_even_iff_odd.mp h).coprime_two_right
    exact notE (hc.dvd_mul_left.mp hd2E)
  obtain ⟨m, hm⟩ := evenD
  have hdEq : d = 2 * m := by omega
  have hmPos : 0 < m := by
    by_contra! h
    have m0 : m = 0 := by omega
    rw [hdEq, m0, mul_zero, zero_dvd_iff] at hdP
    omega
  have hmE : m ∣ e := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (hdEq ▸ hd2E)
  have sq : ((5 : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm m 2, ← hdEq]
    exact pow_orderOf_eq_one _
  have notOne : (5 : ZMod p) ^ m ≠ 1 := by
    intro h
    have hDiv : d ∣ m := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd hmPos hDiv
    omega
  have hmNeg : (5 : ZMod p) ^ m = -1 := (sq_eq_one_iff.mp sq).resolve_left notOne
  have hmSeed : p ∣ 1 + 5 ^ m := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    rw [hmNeg]
    simp)
  have hmTwo : 2 ≤ m := by
    by_contra! h
    have m1 : m = 1 := by omega
    have dvd : p ∣ 6 := by simpa [m1] using hmSeed
    have := Nat.le_of_dvd (by decide : 0 < 6) dvd
    omega
  have hMf := floor m.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd m).trans hmE)
  have hmLo : 409 ≤ m := hMf.trans (Nat.minFac_le (by omega))
  have hmP : m ∣ p - 1 := by
    have hd : m ∣ d := ⟨2, by rw [hdEq, mul_comm]⟩
    exact hd.trans hdP
  have hmPrime : m.Prime := by
    by_contra hComposite
    have cap := Nat.minFac_sq_le_self hmPos hComposite
    have floorSq := Nat.pow_le_pow_left hMf 2
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hmP
    change 409 ^ 2 ≤ m.minFac ^ 2 at floorSq
    omega
  let t := p / 6
  have hpT : p - 1 = 6 * t := by dsimp [t]; omega
  have cop : m.Coprime 6 := hmPrime.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 6) h
    omega
  have hMul : m ∣ 6*t := by rwa [← hpT]
  obtain ⟨k, hk⟩ := cop.dvd_mul_left.mp hMul
  have hpK : p = 6 * m * k + 1 := by
    have h := hpT.trans (congrArg (fun u : ℕ => 6*u) hk)
    rw [← Nat.mul_assoc] at h
    omega
  have hk1 : 1 ≤ k := by
    by_contra! h
    have k0 : k = 0 := by omega
    rw [k0, mul_zero] at hpK
    omega
  have hk9 : k < 9 := by
    by_contra! h
    have hl := Nat.mul_le_mul hmLo h
    have hm : 6 * (m*k) = 6*m*k := by omega
    omega
  have hm3400 : m < 3400 := by
    have hl := Nat.mul_le_mul_left (6*m) hk1
    rw [mul_one] at hl
    omega
  have digits : 100 * (m/100) + m%100 = m := by omega
  have lookup := cert ⟨k, hk9⟩ ⟨m/100, by omega⟩ ⟨m%100, by omega⟩
  dsimp only at lookup
  rw [digits, ← hpK] at lookup
  exact lookup hmLo hk1 small hmPrime prime hmSeed

private theorem repeated_three {e : ℕ} (he : Odd e) : 3 ∣ 1 + 5 ^ e :=
  (by decide : 3 ∣ 1 + 5 ^ (1 : ℕ)).trans
    (one_add_pow_dvd_of_odd_mul (by simpa using Nat.odd_iff.mp he))

private theorem reject_candidate {a e : ℕ} {P : Finset ℕ}
    (oddE : Odd e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h61 : 61 ∈ P) (h73 : 73 ∈ P)
    {p : ℕ} (cell : p ∈ candidatePrimes) (prime : p.Prime)
    (p2 : p ≠ 2) (p5 : p ≠ 5) (div : p ∣ 1 + 5 ^ e) : False := by
  obtain ⟨child, _, unique, _, _, _, seed, seedUnique⟩ := facts hP (hK5 e) balance
  have member := seed p prime p2 (by simpa using p5) div
  have down {c s : ℕ} (cp : c.Prime) (c2 : c ≠ 2) (c5 : c ≠ 5)
      (hs : s ∈ P) (hd : c ∣ s+1) : c ∈ P := child c cp c2 (by simpa using c5) s hs hd
  have closed {s : ℕ} (hs : s ∈ P) (hd : 3 ∣ s+1) : False :=
    seedUnique 3 (by decide) (by decide) (by decide) (repeated_three oddE) s hs hd
  have clash {c s v : ℕ} (cp : c.Prime) (c2 : c ≠ 2) (c5 : c ≠ 5)
      (hs : s ∈ P) (ds : c ∣ s+1) (hv : v ∈ P) (dv : c ∣ v+1) (hne : s ≠ v) : False :=
    hne (unique c cp c2 (by simpa using c5) s hs v hv ds dv)
  simp only [candidatePrimes, List.mem_cons, List.mem_nil_iff, or_false] at cell
  -- WITNESS_ROWS
  rcases cell with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hchild0 := down (by norm_num : Nat.Prime 701) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · exact clash (by norm_num : Nat.Prime 31) (by decide) (by decide) member (by decide) h61 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 1181) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · exact clash (by norm_num : Nat.Prime 13) (by decide) (by decide) member (by decide) h103 (by decide) (by decide)
  · exact clash (by norm_num : Nat.Prime 7) (by decide) (by decide) member (by decide) h13 (by decide) (by decide)
  · exact clash (by norm_num : Nat.Prime 31) (by decide) (by decide) member (by decide) h61 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 17) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 1021) (by decide) (by decide) member (by decide)
    exact clash (by norm_num : Nat.Prime 7) (by decide) (by decide) hchild0 (by decide) h13 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 2141) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 11) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 2351) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · exact clash (by norm_num : Nat.Prime 13) (by decide) (by decide) member (by decide) h103 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 1321) (by decide) (by decide) member (by decide)
    have hchild1 := down (by norm_num : Nat.Prime 661) (by decide) (by decide) hchild0 (by decide)
    have hchild2 := down (by norm_num : Nat.Prime 331) (by decide) (by decide) hchild1 (by decide)
    have hchild3 := down (by norm_num : Nat.Prime 83) (by decide) (by decide) hchild2 (by decide)
    exact closed hchild3 (by decide)
  · exact clash (by norm_num : Nat.Prime 7) (by decide) (by decide) member (by decide) h13 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 11) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · exact clash (by norm_num : Nat.Prime 13) (by decide) (by decide) member (by decide) h103 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 11) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 3671) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · exact clash (by norm_num : Nat.Prime 7) (by decide) (by decide) member (by decide) h13 (by decide) (by decide)
  · exact clash (by norm_num : Nat.Prime 37) (by decide) (by decide) member (by decide) h73 (by decide) (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 17) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 1193) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 4877) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)
  · have hchild0 := down (by norm_num : Nat.Prime 11) (by decide) (by decide) member (by decide)
    exact closed hchild0 (by decide)

theorem noSmall (cert : CheckedRows) {a e p : ℕ} {P : Finset ℕ}
    (oddE : Odd e) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h61 : 61 ∈ P) (h73 : 73 ∈ P)
    (floor : ∀ r : ℕ, r.Prime → r ∣ e → 409 ≤ r)
    (prime : p.Prime) (p3 : 3 < p) (div : p ∣ 1 + 5 ^ e) : 20000 ≤ p := by
  by_contra! small
  have p2 : p ≠ 2 := by omega
  have p5 : p ≠ 5 := by
    rintro rfl
    have e0 : e ≠ 0 := by have := Nat.odd_iff.mp oddE; omega
    exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self 5 e0)).mpr div)
  obtain ⟨_, _, _, _, _, _, seed, seedUnique⟩ := facts hP (hK5 e) balance
  have member := seed p prime p2 (by simpa using p5) div
  have hclosed := seedUnique 3 (by decide) (by decide) (by decide) (repeated_three oddE) p member
  have nd3 : ¬ 3 ∣ p := by
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp d
    omega
  have mod2 := Nat.odd_iff.mp (prime.odd_of_ne_two p2)
  have mod3 : p % 3 = 1 := by
    have below := Nat.mod_lt p (by decide : 0 < 3)
    have ne0 : p % 3 ≠ 0 := fun h => nd3 (Nat.dvd_of_mod_eq_zero h)
    have ne2 : p % 3 ≠ 2 := fun h => hclosed (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h]))
    omega
  have mod6 : p % 6 = 1 := by
    have below := Nat.mod_lt p (by decide : 0 < 6)
    have h2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans mod2
    have h3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).trans mod3
    omega
  exact reject_candidate oddE hP balance h13 h103 h61 h73
    (candidate_of_small cert prime mod6 small div floor) prime p2 p5 div

end FermatFiveSeedFloorCore

/-! The low primes 499, 997, and 1993 require simple suppliers. -/

namespace FermatFive499Seed


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 mod_of_dvd_two_mod_four)

private theorem neg_of_dvd {p b t : ℕ} (hd : p ∣ b ^ t + 1) : (b : ZMod p) ^ t = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (b ^ t + 1) p).2 hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noBinary499 {a : ℕ} (ha : Even a) : ¬ 499 ∣ 2 ^ a + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 499 => x ^ 83) (neg_of_dvd hd)
  change ((2 : ZMod 499) ^ a) ^ 83 = (-1 : ZMod 499) ^ 83 at h
  rw [← pow_mul, Nat.mul_comm a 83, pow_mul,
    show (2 : ZMod 499) ^ 83 = -1 by decide, ha.neg_one_pow] at h
  exact (by decide : (1 : ZMod 499) ≠ (-1) ^ 83) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noRepeated499 (e : ℕ) : ¬ 499 ∣ 5 ^ e + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 499 => x ^ 249) (neg_of_dvd hd)
  change ((5 : ZMod 499) ^ e) ^ 249 = (-1 : ZMod 499) ^ 249 at h
  rw [← pow_mul, Nat.mul_comm e 249, pow_mul,
    show (5 : ZMod 499) ^ 249 = 1 by decide, one_pow] at h
  exact (by decide : (1 : ZMod 499) ≠ (-1) ^ 249) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem no83 {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (he : Odd e)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) : ¬ 83 ∣ a := by
  intro hd
  obtain ⟨child, binary, _, _, _, _, _, seedUnique⟩ := facts hP (hK5 e) balance
  have ha' : a % (2 * (2 * 83)) = 2 * 83 := mod_of_dvd_two_mod_four hd (by decide) ha
  have seed : 13063537 ∣ 1 + 2 ^ a :=
    (by decide : 13063537 ∣ 1 + 2 ^ (2 * 83)).trans (one_add_pow_dvd_of_odd_mul ha')
  have root := binary 13063537 (by norm_num) (by decide) (by decide) (by simpa [add_comm] using seed)
  have near := child 6531769 (by norm_num) (by decide) (by decide) 13063537 root (by decide)
  have bad := child 23 (by decide) (by decide) (by decide) 6531769 near (by decide)
  have three : 3 ∣ 1 + 5 ^ e :=
    (by decide : 3 ∣ 1 + 5 ^ (1 : ℕ)).trans
      (one_add_pow_dvd_of_odd_mul (by simpa using Nat.odd_iff.mp he))
  exact seedUnique 3 (by decide) (by decide) (by decide) three 23 bad (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noBinary997 {a : ℕ} (h83 : ¬ 83 ∣ a) : ¬ 997 ∣ 2 ^ a + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 997 => x ^ 4) (neg_of_dvd hd)
  rw [← pow_mul, Nat.mul_comm a 4, pow_mul] at h
  have hOne : ((2 : ZMod 997) ^ 4) ^ a = 1 := h.trans (by decide)
  have hOrder : orderOf ((2 : ZMod 997) ^ 4) = 83 := by
    have div := orderOf_dvd_of_pow_eq_one (show ((2 : ZMod 997) ^ 4) ^ 83 = 1 by decide)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 83)).mp div with eq | eq
    · exact ((by decide : (2 : ZMod 997) ^ 4 ≠ 1) (orderOf_eq_one_iff.mp eq)).elim
    · exact eq
  exact h83 (hOrder ▸ orderOf_dvd_of_pow_eq_one hOne)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noRepeated997 {e : ℕ} (he : Odd e) : ¬ 997 ∣ 5 ^ e + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 997 => x ^ 166) (neg_of_dvd hd)
  change ((5 : ZMod 997) ^ e) ^ 166 = (-1 : ZMod 997) ^ 166 at h
  rw [← pow_mul, Nat.mul_comm e 166, pow_mul,
    show (5 : ZMod 997) ^ 166 = -1 by decide, he.neg_one_pow] at h
  exact (by decide : (-1 : ZMod 997) ≠ (-1) ^ 166) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noBinary1993 {a : ℕ} (h3 : ¬ 3 ∣ a) : ¬ 1993 ∣ 2 ^ a + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 1993 => x ^ 332) (neg_of_dvd hd)
  rw [← pow_mul, Nat.mul_comm a 332, pow_mul] at h
  have hOne : ((2 : ZMod 1993) ^ 332) ^ a = 1 := h.trans (by decide)
  have hOrder : orderOf ((2 : ZMod 1993) ^ 332) = 3 := by
    have div := orderOf_dvd_of_pow_eq_one (show ((2 : ZMod 1993) ^ 332) ^ 3 = 1 by decide)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp div with eq | eq
    · exact ((by decide : (2 : ZMod 1993) ^ 332 ≠ 1) (orderOf_eq_one_iff.mp eq)).elim
    · exact eq
  exact h3 (hOrder ▸ orderOf_dvd_of_pow_eq_one hOne)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem noRepeated1993 {e : ℕ} (he : Odd e) : ¬ 1993 ∣ 5 ^ e + 1 := by
  intro hd
  have h := congrArg (fun x : ZMod 1993 => x ^ 996) (neg_of_dvd hd)
  change ((5 : ZMod 1993) ^ e) ^ 996 = (-1 : ZMod 1993) ^ 996 at h
  rw [← pow_mul, Nat.mul_comm e 996, pow_mul,
    show (5 : ZMod 1993) ^ 996 = -1 by decide, he.neg_one_pow] at h
  exact (by decide : (-1 : ZMod 1993) ≠ (-1) ^ 996) h

private theorem sourceInSimple {a e q : ℕ} {P : Finset ℕ}
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hm : q ∈ P) (h2 : ¬ q ∣ 2 ^ a + 1) (h5 : ¬ q ∣ 5 ^ e + 1) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hm).mul_left (2 ^ (a + 1) * 5 ^ e)
  rw [← balance] at hd
  have h := (hq.dvd_mul.mp hd).resolve_left (fun hh =>
    (hq.dvd_mul.mp hh).elim h2 (fun he => h5 (by simpa [add_comm] using he)))
  exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem simpleSuppliers499and997 {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (he : Odd e)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    (499 ∈ P → ∃ p ∈ P, 499 ∣ p + 1) ∧
    (997 ∈ P → ∃ p ∈ P, 997 ∣ p + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact sourceInSimple balance (by decide) h (noBinary499 ⟨a / 2, by omega⟩)
      (noRepeated499 e)
  · exact sourceInSimple balance (by decide) h (noBinary997 (no83 ha he hP balance))
      (noRepeated997 he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem simpleSupplier1993 {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (he : Odd e)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h103 : 103 ∈ P) (h1993 : 1993 ∈ P) : ∃ p ∈ P, 1993 ∣ p + 1 := by
  have h3 : ¬ 3 ∣ a := by
    intro hd
    obtain ⟨_, _, _, binaryUnique, _, _, _, _⟩ := facts hP (hK5 e) balance
    have ha' : a % (2 * (2 * 3)) = 2 * 3 := mod_of_dvd_two_mod_four hd (by decide) ha
    have seed : 13 ∣ 1 + 2 ^ a :=
      (by decide : 13 ∣ 1 + 2 ^ (2 * 3)).trans (one_add_pow_dvd_of_odd_mul ha')
    exact binaryUnique 13 (by decide) (by decide) (by decide)
      (by simpa [add_comm] using seed) 103 h103 (by decide)
  exact sourceInSimple balance (by decide) h1993 (noBinary1993 h3) (noRepeated1993 he)

end FermatFive499Seed

/-! Two short supplier tables in the fixed-five ledger. The closure and
uniqueness steps sharpen the least-child tables of @AllInStride's #62849. -/

namespace FermatSupplierSmallFloor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private def forbidden : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 67, 97]

private theorem multiplier_397 : ∀ k : Fin 200, k.val % 2 = 0 →
    (∀ f ∈ forbidden, ¬ f ∣ k.val) → k.val = 32 ∨
    ∃ d ∈ ([3, 5, 7, 13, 17, 23, 29, 149] : List ℕ),
      1 < d ∧ d < 397 * k.val - 1 ∧ d ∣ 397 * k.val - 1 := by decide +kernel

private theorem multiplier_499 : ∀ k : Fin 200, k.val % 2 = 0 →
    (∀ f ∈ forbidden, ¬ f ∣ k.val) → k.val = 2 ∨
    ∃ d ∈ ([3, 5, 7, 11, 13, 17, 23, 61] : List ℕ),
      1 < d ∧ d < 499 * k.val - 1 ∧ d ∣ 499 * k.val - 1 := by decide +kernel

variable {a e : ℕ} {P : Finset ℕ}

private theorem blocked_multipliers {c p k : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (closedThree : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h37 : 37 ∈ P) (h61 : 61 ∈ P)
    (hc : 104 < c) (hp : p ∈ P) (eq : p + 1 = c * k) :
    ∀ f ∈ forbidden, ¬ f ∣ k := by
  obtain ⟨child, _, unique, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow Nat.prime_five) balance
  have hcdiv : c ∣ p + 1 := ⟨k, eq⟩
  have child_mem {q : ℕ} (prime : q.Prime) (h2 : q ≠ 2)
      (h5 : q ∉ ({5} : Finset ℕ)) {s : ℕ} (hs : s ∈ P) (d : q ∣ s + 1) : q ∈ P :=
    child q prime h2 h5 s hs d
  have closed {q : ℕ} (prime : q.Prime) (h2 : q ≠ 2)
      (h5 : q ∉ ({5} : Finset ℕ)) (d3 : 3 ∣ q + 1) {s : ℕ}
      (hs : s ∈ P) (d : q ∣ s + 1) : False :=
    closedThree q (child_mem prime h2 h5 hs d) d3
  have used {q s : ℕ} (prime : q.Prime) (h2 : q ≠ 2)
      (h5 : q ∉ ({5} : Finset ℕ)) (hs : s ∈ P)
      (sbound : s + 1 ≤ 104) (ds : q ∣ s + 1) (dp : q ∣ p + 1) : False := by
    have equal : p = s := unique q prime h2 h5 p hp s hs dp ds
    have moved : c ∣ s + 1 := equal ▸ hcdiv
    have csmall := Nat.le_of_dvd (show 0 < s + 1 by omega) moved
    omega
  intro q hq dq
  have dp : q ∣ p + 1 := by rw [eq]; exact Dvd.dvd.mul_left dq c
  simp only [forbidden, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closedThree p hp dp
  · exact used (by decide) (by decide) (by decide) h13 (by decide) (by decide) dp
  · exact closed (by decide) (by decide) (by decide) (by decide) hp dp
  · exact used (by decide) (by decide) (by decide) h103 (by decide) (by decide) dp
  · exact closed (by decide) (by decide) (by decide) (by decide) hp dp
  · exact used (by decide) (by decide) (by decide) h37 (by decide) (by decide) dp
  · exact closed (by decide) (by decide) (by decide) (by decide) hp dp
  · exact closed (by decide) (by decide) (by decide) (by decide) hp dp
  · exact used (by decide) (by decide) (by decide) h61 (by decide) (by decide) dp
  · have h43 := child_mem (by decide : (43 : ℕ).Prime) (by decide) (by decide) hp dp
    exact closed (by decide : (11 : ℕ).Prime) (by decide) (by decide) (by decide) h43 (by decide)
  · exact closed (by decide) (by decide) (by decide) (by decide) hp dp
  · have h67 := child_mem (by decide : (67 : ℕ).Prime) (by decide) (by decide) hp dp
    exact closed (by decide : (17 : ℕ).Prime) (by decide) (by decide) (by decide) h67 (by decide)
  · have h97 := child_mem (by decide : (97 : ℕ).Prime) (by decide) (by decide) hp dp
    have equal := unique 7 (by decide) (by decide) (by decide) 97 h97 13 h13 (by decide) (by decide)
    omega

private theorem even_multiplier {c p k : ℕ} (codd : c % 2 = 1) (prime : p.Prime)
    (ne2 : p ≠ 2) (eq : p + 1 = c * k) : k % 2 = 0 := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two ne2)
  have h : (c * k) % 2 = 0 := by omega
  rw [Nat.mul_mod, codd] at h
  omega

theorem floors
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (closedThree : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h37 : 37 ∈ P) (h61 : 61 ∈ P) :
    (∀ p ∈ P, 397 ∣ p + 1 → p = 12703 ∨ 79399 ≤ p) ∧
    (∀ p ∈ P, 499 ∣ p + 1 → p = 997 ∨ 99799 ≤ p) := by
  constructor
  · intro p hp hd
    by_contra! small
    obtain ⟨k, eq⟩ := hd
    obtain ⟨prime, ne2⟩ := hP p hp
    have even := even_multiplier (by decide) prime ne2 eq
    have blocked := blocked_multipliers hP balance closedThree h13 h103 h37 h61 (by decide) hp eq
    rcases multiplier_397 ⟨k, by omega⟩ even blocked with hk | ⟨d, _, h1, h2, hdiv⟩
    · change k = 32 at hk
      omega
    · have eq' : 397 * k - 1 = p := by omega
      change d < 397 * k - 1 at h2
      change d ∣ 397 * k - 1 at hdiv
      rw [eq'] at h2 hdiv
      rcases prime.eq_one_or_self_of_dvd d hdiv with one | self <;> omega
  · intro p hp hd
    by_contra! small
    obtain ⟨k, eq⟩ := hd
    obtain ⟨prime, ne2⟩ := hP p hp
    have even := even_multiplier (by decide) prime ne2 eq
    have blocked := blocked_multipliers hP balance closedThree h13 h103 h37 h61 (by decide) hp eq
    rcases multiplier_499 ⟨k, by omega⟩ even blocked with hk | ⟨d, _, h1, h2, hdiv⟩
    · change k = 2 at hk
      omega
    · have eq' : 499 * k - 1 = p := by omega
      change d < 499 * k - 1 at h2
      change d ∣ 499 * k - 1 at hdiv
      rw [eq'] at h2 hdiv
      rcases prime.eq_one_or_self_of_dvd d hdiv with one | self <;> omega

end FermatSupplierSmallFloor

/-! A binary period of 1291 supplies the prime 15493. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)

namespace FermatFiveBinaryPeriod1291

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem supplies15493 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : padicValNat 2 n % 4 = 2) (period : 1291 ∣ padicValNat 2 n) :
    15493 ∣ n := by
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, _, E⟩ := setup perfect onlyFive
  obtain ⟨_, binary, _, _, _, _, _, _⟩ := facts hP (hK5 (n.factorization 5)) E
  have period' : a % (2 * (2 * 1291)) = 2 * 1291 :=
    mod_of_dvd_two_mod_four period (by decide) ha
  have hsmall : 15493 ∣ 1 + 2 ^ (2 * 1291 : ℕ) := by decide +kernel
  have seed := hsmall.trans (one_add_pow_dvd_of_odd_mul period')
  have present : 15493 ∈ P :=
    binary 15493 (by norm_num) (by decide) (by decide) (by simpa [add_comm] using seed)
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp present).1)

end FermatFiveBinaryPeriod1291

/-! Source locations for 397 and 2539 in the fixed-five ledger. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)

namespace FermatFiveH3NearSources

private lemma negOfDvd {q b t : ℕ} (hd : q ∣ b^t+1) : (b : ZMod q)^t = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (b^t+1) q).2 hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private lemma powValue {q b k c : ℕ} (h : b^k % q = c % q) : (b : ZMod q)^k = c := by
  exact (Nat.cast_pow b k).symm.trans ((ZMod.natCast_eq_natCast_iff' (b^k) c q).2 h)

theorem noBinary397 {a : ℕ} (h11 : ¬11 ∣ a) : ¬397 ∣ 2^a+1 := by
  intro hd
  have h := congrArg (fun x : ZMod 397 => x^4) (negOfDvd hd)
  rw [←pow_mul, mul_comm a 4, pow_mul] at h
  have h1 : ((2 : ZMod 397)^4)^a = 1 := h.trans (by decide)
  have horder : orderOf ((2 : ZMod 397)^4) = 11 := by
    have hdiv := orderOf_dvd_of_pow_eq_one (show ((2 : ZMod 397)^4)^11 = 1 by decide)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdiv with hbad | hok
    · exact ((by decide : (2 : ZMod 397)^4 ≠ 1) (orderOf_eq_one_iff.mp hbad)).elim
    · exact hok
  exact h11 (horder ▸ orderOf_dvd_of_pow_eq_one h1)

theorem noOddSeed397 {e : ℕ} (he : Odd e) : ¬397 ∣ 5^e+1 := by
  intro hd
  have h := congrArg (fun x : ZMod 397 => x^198) (negOfDvd hd)
  rw [←pow_mul, mul_comm e 198, pow_mul] at h
  change ((5 : ZMod 397)^198)^e = (-1)^198 at h
  have hc : (5 : ZMod 397)^198 = -1 :=
    (powValue (q := 397) (b := 5) (k := 198) (c := 396) (by decide +kernel)).trans (by decide)
  rw [hc, he.neg_one_pow, (by decide : Even (198:ℕ)).neg_one_pow] at h
  exact (by decide : (-1 : ZMod 397) ≠ 1) h

set_option maxRecDepth 4096 in
theorem noBinary2539 {a : ℕ} (ha : a % 4 = 2) : ¬2539 ∣ 2^a+1 := by
  intro hd
  have h := congrArg (fun x : ZMod 2539 => x^1269) (negOfDvd hd)
  have hav : Even a := ⟨a/2, by omega⟩
  rw [←pow_mul, mul_comm a 1269, pow_mul] at h
  change ((2 : ZMod 2539)^1269)^a = (-1)^1269 at h
  have hc : (2 : ZMod 2539)^1269 = -1 :=
    (powValue (q := 2539) (b := 2) (k := 1269) (c := 2538) (by decide +kernel)).trans (by decide)
  rw [hc, hav.neg_one_pow, (by decide : Odd (1269:ℕ)).neg_one_pow] at h
  exact (by decide : (1 : ZMod 2539) ≠ -1) h

set_option maxRecDepth 4096 in
theorem noOddSeed2539 (e : ℕ) : ¬2539 ∣ 5^e+1 := by
  intro hd
  have h := congrArg (fun x : ZMod 2539 => x^1269) (negOfDvd hd)
  rw [←pow_mul, mul_comm e 1269, pow_mul] at h
  change ((5 : ZMod 2539)^1269)^e = (-1)^1269 at h
  have hc : (5 : ZMod 2539)^1269 = 1 :=
    powValue (q := 2539) (b := 5) (k := 1269) (c := 1) (by decide +kernel)
  rw [hc, one_pow, (by decide : Odd (1269:ℕ)).neg_one_pow] at h
  exact (by decide : (1 : ZMod 2539) ≠ -1) h

private lemma sourceInSimple {a e q : ℕ} {P : Finset ℕ}
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (hq : q.Prime) (hm : q ∈ P) (h2 : ¬q ∣ 2^a+1) (h5 : ¬q ∣ 5^e+1) :
    ∃ p ∈ P, q ∣ p+1 := by
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hm).mul_left (2^(a+1)*5^e)
  rw [←E] at hd
  have h := (hq.dvd_mul.mp hd).resolve_left (fun hh =>
    (hq.dvd_mul.mp hh).elim h2 (fun he => h5 (by simpa [add_comm] using he)))
  exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

theorem no11 {a e : ℕ} {P : Finset ℕ} (ha : a % 4 = 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∈ P) : ¬ 11 ∣ a := by
  intro hd
  obtain ⟨_, binary, unique, _, _, _, _, _⟩ := facts hP (hK5 e) balance
  have period : a % (2 * (2 * 11)) = 2 * 11 := mod_of_dvd_two_mod_four hd (by decide) ha
  have hit : 2113 ∣ 1 + 2 ^ a := (by decide : 2113 ∣ 1 + 2 ^ (2 * 11)).trans
    (one_add_pow_dvd_of_odd_mul period)
  have h2113 := binary 2113 (by norm_num) (by decide) (by decide) (by simpa [add_comm] using hit)
  exact (by decide : 2113 ≠ 13)
    (unique 7 (by decide) (by decide) (by decide) 2113 h2113 13 h13 (by decide) (by decide))

set_option maxRecDepth 4096 in
theorem suppliers {a e : ℕ} {P : Finset ℕ} (ha : a % 4 = 2) (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∈ P) :
    (397 ∈ P → ∃ p ∈ P, 397 ∣ p+1) ∧
    (2539 ∈ P → ∃ p ∈ P, 2539 ∣ p+1 ∧ 5077 ≤ p) := by
  constructor
  · intro member
    exact sourceInSimple balance (by norm_num) member (noBinary397 (no11 ha hP balance h13))
      (noOddSeed397 he)
  · intro member
    obtain ⟨p, hp, dvd⟩ := sourceInSimple balance (by norm_num) member (noBinary2539 ha)
      (noOddSeed2539 e)
    obtain ⟨k, hk⟩ := dvd
    have hpOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    have hlo : 2 ≤ k := by
      by_contra! small
      interval_cases k <;> omega
    exact ⟨p, hp, ⟨k, hk⟩, by omega⟩

end FermatFiveH3NearSources

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R3

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

/-- The remaining configurations containing 2539. -/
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
      p≠r ∧ 11329 ≤ p ∧ r=313) →
    20 ≤ padicValNat 2 n →
    (397 ∣ n ∧ 499 ∣ n ∧ 997 ∣ n ∧ ¬ 15493 ∣ n) →
    (¬ 11 ∣ padicValNat 2 n ∧ ¬ 83 ∣ padicValNat 2 n ∧ ¬ 1291 ∣ padicValNat 2 n) →
    (∀ r : ℕ, r.Prime → r ∣ n.factorization 5 → 409 ≤ r) →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ 1 + 5 ^ n.factorization 5 → 20000 ≤ q) →
    (∃ v ∈ P, 397 ∣ v+1 ∧ (v = 12703 ∨ 79399 ≤ v)) →
    (∃ v ∈ P, 997 ∣ v+1) →
    (1993 ∣ n → ∃ v ∈ P, 1993 ∣ v+1) →
    2539 ∣ n → (∃ v ∈ P, 2539 ∣ v+1 ∧ 5077 ≤ v) → padicValNat 2 n ≤ A

/-- The remaining configurations with 2539 absent. -/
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
      p≠r ∧ 11329 ≤ p ∧ r=313) →
    20 ≤ padicValNat 2 n →
    (397 ∣ n ∧ 499 ∣ n ∧ 997 ∣ n ∧ ¬ 15493 ∣ n) →
    (¬ 11 ∣ padicValNat 2 n ∧ ¬ 83 ∣ padicValNat 2 n ∧ ¬ 1291 ∣ padicValNat 2 n) →
    (∀ r : ℕ, r.Prime → r ∣ n.factorization 5 → 409 ≤ r) →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ 1 + 5 ^ n.factorization 5 → 20000 ≤ q) →
    (∃ v ∈ P, 397 ∣ v+1 ∧ (v = 12703 ∨ 79399 ≤ v)) →
    (∃ v ∈ P, 997 ∣ v+1) →
    (1993 ∣ n → ∃ v ∈ P, 1993 ∣ v+1) →
    ¬ 2539 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2 P hsup
  by_cases small : padicValNat 2 n ≤ 19
  · exact small.trans (le_max_left _ _)
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨p, hp, r, hr, hp103, hr157, up, ur, hpne, hpFloor, hr313⟩ := hsup
  have supplies103 : ∀ v ∈ P, 103 ∣ v + 1 → 11329 ≤ v := by
    intro v hv hd
    rw [up v hv hd]
    exact hpFloor
  have supplies157 : ∀ v ∈ P, 157 ∣ v + 1 → v = 313 :=
    fun v hv hd => (ur v hv hd).trans hr313
  obtain ⟨hP, _, E⟩ := setup hn hiff
  obtain ⟨child, _, unique, _, _, _, _, repeatedUnique⟩ := facts hP (hK5 (n.factorization 5)) E
  have h3 : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by decide : 3 ∣ 1 + 5 ^ (1 : ℕ)).trans
      (one_add_pow_dvd_of_odd_mul (by simpa using Nat.odd_iff.mp heodd))
  have closed3 := repeatedUnique 3 (by decide) (by decide) (by decide) h3
  have dvdOfMem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have mem {q : ℕ} (prime : q.Prime) (ne2 : q ≠ 2) (ne5 : q ≠ 5) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨ne2, Nat.mem_primeFactors.mpr ⟨prime, hd, hn.2.ne'⟩⟩, by simpa using ne5⟩
  have h13p := mem (by decide) (by decide) (by decide) (hcore 13 (by decide))
  have h37p := mem (by decide) (by decide) (by decide) (hcore 37 (by decide))
  have h61p := mem (by decide) (by decide) (by decide) (hcore 61 (by decide))
  have h73p := mem (by decide) (by decide) (by decide) (hcore 73 (by decide))
  have h103p := mem (by decide) (by decide) (by decide) h103
  have h397 : 397 ∣ n := by
    by_contra absent
    exact FermatFiveH3Abundance.impossible (mode := .without397) he283 hm20 hP E closed3
      supplies103 supplies157 (fun h => absent (dvdOfMem h))
  have h997 : 997 ∣ n := by
    by_contra absent
    exact FermatFiveH3Abundance.impossible (mode := .without997) he283 hm20 hP E closed3
      supplies103 supplies157 (fun h => absent (dvdOfMem h))
  have no15493 : ¬ 15493 ∣ n := by
    intro present
    have h15493p := mem (by norm_num) (by decide) (by decide) present
    exact FermatFiveH3Abundance.impossible (mode := .with15493) he283 hm20 hP E closed3
      supplies103 supplies157
      ⟨fun v hv hd => unique 31 (by decide) (by decide) (by decide) v hv 61 h61p hd (by decide),
        fun v hv hd => unique 61 (by decide) (by decide) (by decide) v hv 15493 h15493p hd (by decide),
        fun v hv hd => unique 127 (by decide) (by decide) (by decide) v hv 15493 h15493p hd (by decide)⟩
  have h397p := mem (by norm_num) (by decide) (by decide) h397
  have h997p := mem (by norm_num) (by decide) (by decide) h997
  have h499 : 499 ∣ n := dvdOfMem (child 499 (by norm_num) (by decide) (by decide)
    997 h997p (by decide))
  have no11 := FermatFiveH3NearSources.no11 ha4 hP E h13p
  have no83 := FermatFive499Seed.no83 ha4 heodd hP E
  have no1291 : ¬ 1291 ∣ padicValNat 2 n := fun d =>
    no15493 (FermatFiveBinaryPeriod1291.supplies15493 hn hiff ha4 d)
  have exponentFloor : ∀ z : ℕ, z.Prime → z ∣ n.factorization 5 → 409 ≤ z :=
    fun _ pr hd => FermatFiveH3Exponent.prime_divisor_ge_409 hP heodd E pr hd
  have seedFloor : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 1 + 5 ^ n.factorization 5 → 20000 ≤ q :=
    fun _ pr hq hd => FermatFiveSeedFloorCore.noSmall FermatFiveSeedFloorTable.candidates heodd
      hP E h13p h103p h61p h73p exponentFloor pr hq hd
  have sources := FermatFiveH3NearSources.suppliers ha4 heodd hP E h13p
  have floor397 : ∃ v ∈ P, 397 ∣ v+1 ∧ (v = 12703 ∨ 79399 ≤ v) := by
    obtain ⟨v, hv, hd⟩ := sources.1 h397p
    exact ⟨v, hv, hd, (FermatSupplierSmallFloor.floors hP E closed3 h13p h103p h37p h61p).1 v hv hd⟩
  have source997 :=
    (FermatFive499Seed.simpleSuppliers499and997 ha4 heodd hP E).2 h997p
  have source1993 : 1993 ∣ n → ∃ v ∈ P, 1993 ∣ v + 1 := fun hd =>
    FermatFive499Seed.simpleSupplier1993 ha4 heodd hP E h103p
      (mem (by norm_num) (by decide) (by decide) hd)
  have sameSuppliers : ∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ r=313 := ⟨p, hp, r, hr, hp103, hr157, up, ur, hpne, hpFloor, hr313⟩
  by_cases present2539 : 2539 ∣ n
  · have source2539 := sources.2 (mem (by norm_num) (by decide) (by decide) present2539)
    exact (hA n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2
      sameSuppliers hm20 ⟨h397, h499, h997, no15493⟩ ⟨no11, no83, no1291⟩ exponentFloor seedFloor
      floor397 source997 source1993 present2539 source2539).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB n hn hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed5 hseed2
      sameSuppliers hm20 ⟨h397, h499, h997, no15493⟩ ⟨no11, no83, no1291⟩ exponentFloor seedFloor
      floor397 source997 source1993 present2539).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R3
