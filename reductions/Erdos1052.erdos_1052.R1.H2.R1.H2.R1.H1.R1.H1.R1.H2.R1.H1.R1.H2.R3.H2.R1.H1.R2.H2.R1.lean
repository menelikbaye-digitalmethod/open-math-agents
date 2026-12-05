import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2

/-!
Reduction of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3_H2.R1.H1.R2.H2:
1. From the repeated-prime product bound with z, 65537 ∈ S, prove 40422 ≤ z and that any third
   repeated prime w ∈ S satisfies 111260 < w.
2. Prove 16 ∣ n.factorization 65537 (ruling out v_65537(n) ≡ 2, 4, 8 mod 16 via 8681, 17, 257).
3. Exclude 2^a + 1 as a supplier of z and of q = 2z - 1, and exclude 65537^v_65537(n) + 1 as a
   supplier of z, using order / modular-power certificates.
4. Since z^2 ∣ n and q + 1 = 2z supplies only one factor of z, there exists a second prime
   supplier p ∈ n.primeFactors (p ≠ q, z, 2, 65537) with z ∣ 1 + p ^ n.factorization p.
   Split into H1 (simple supplier p > 126943) and H2 (repeated supplier p ∈ S with 111260 < p).
-/

-- Credit: @FrancoisCharroin

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2_H2_R1

private lemma prod_one_add_five_div_ge_one (T : Finset ℕ) :
    (1 : ℚ) ≤ ∏ w ∈ T, (1 + 5 / (w : ℚ)) := by
  refine Finset.one_le_prod (fun w _ => ?_)
  have hdiv : (0 : ℚ) ≤ 5 / (w : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg w)
  linarith

private lemma pair_prod_le_of_mem {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hprod : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000) :
    (1 + 5 / (a : ℚ)) * (1 + 5 / (b : ℚ)) ≤ 5001 / 5000 := by
  have h1 : (1 + 5 / (a : ℚ)) * ∏ w ∈ S.erase a, (1 + 5 / (w : ℚ)) =
      ∏ w ∈ S, (1 + 5 / (w : ℚ)) := Finset.mul_prod_erase S (fun w => 1 + 5 / (w : ℚ)) ha
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h2 : (1 + 5 / (b : ℚ)) * ∏ w ∈ (S.erase a).erase b, (1 + 5 / (w : ℚ)) =
      ∏ w ∈ S.erase a, (1 + 5 / (w : ℚ)) := Finset.mul_prod_erase (S.erase a) (fun w => 1 + 5 / (w : ℚ)) hb'
  have hrest : (1 : ℚ) ≤ ∏ w ∈ (S.erase a).erase b, (1 + 5 / (w : ℚ)) :=
    prod_one_add_five_div_ge_one _
  have ha0 : (0 : ℚ) ≤ 1 + 5 / (a : ℚ) := by
    have : (0 : ℚ) ≤ 5 / (a : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg a)
    linarith
  have hb0 : (0 : ℚ) ≤ 1 + 5 / (b : ℚ) := by
    have : (0 : ℚ) ≤ 5 / (b : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg b)
    linarith
  nlinarith

private lemma triple_prod_le_of_mem {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hprod : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000) :
    (1 + 5 / (a : ℚ)) * (1 + 5 / (b : ℚ)) * (1 + 5 / (c : ℚ)) ≤ 5001 / 5000 := by
  have h1 := Finset.mul_prod_erase S (fun w => 1 + 5 / (w : ℚ)) ha
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h2 := Finset.mul_prod_erase (S.erase a) (fun w => 1 + 5 / (w : ℚ)) hb'
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have h3 := Finset.mul_prod_erase ((S.erase a).erase b) (fun w => 1 + 5 / (w : ℚ)) hc'
  have hrest : (1 : ℚ) ≤ ∏ w ∈ ((S.erase a).erase b).erase c, (1 + 5 / (w : ℚ)) :=
    prod_one_add_five_div_ge_one _
  have ha0 : (0 : ℚ) ≤ 1 + 5 / (a : ℚ) := by
    have : (0 : ℚ) ≤ 5 / (a : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg a)
    linarith
  have hb0 : (0 : ℚ) ≤ 1 + 5 / (b : ℚ) := by
    have : (0 : ℚ) ≤ 5 / (b : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg b)
    linarith
  have hc0 : (0 : ℚ) ≤ 1 + 5 / (c : ℚ) := by
    have : (0 : ℚ) ≤ 5 / (c : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg c)
    linarith
  have hmul : (1 + 5 / (a : ℚ)) * (1 + 5 / (b : ℚ)) * (1 + 5 / (c : ℚ)) *
      ∏ w ∈ ((S.erase a).erase b).erase c, (1 + 5 / (w : ℚ)) =
      ∏ w ∈ S, (1 + 5 / (w : ℚ)) := by
    rw [← h1, ← h2, ← h3]; ring
  have hnonneg : (0 : ℚ) ≤ (1 + 5 / (a : ℚ)) * (1 + 5 / (b : ℚ)) * (1 + 5 / (c : ℚ)) :=
    mul_nonneg (mul_nonneg ha0 hb0) hc0
  nlinarith

private lemma z_ge_40422 {S : Finset ℕ} {z : ℕ}
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (hprod : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ w ∈ S, 25000 ≤ w) : 40422 ≤ z := by
  have hne : z ≠ 65537 := by omega
  have hle := pair_prod_le_of_mem hzS h65 hne hprod
  have hzpos : (0 : ℚ) < (z : ℚ) := by
    have := hge z hzS
    positivity
  have hmul : (1 + 5 / (z : ℚ)) * (65542 / 65537 : ℚ) ≤ 5001 / 5000 := by
    simpa [show (1 : ℚ) + 5 / (65537 : ℚ) = 65542 / 65537 by norm_num] using hle
  have h1 : 5 / (z : ℚ) ≤ 40537 / 327710000 := by linarith
  have h2 : (5 : ℚ) * 327710000 ≤ 40537 * (z : ℚ) := by
    have h1' := (div_le_iff₀ hzpos).mp h1
    linarith
  have h3 : (40421 : ℚ) < (z : ℚ) := by linarith
  have h4 : 40421 < z := by exact_mod_cast h3
  omega

private lemma third_S_gt_111260 {S : Finset ℕ} {z w : ℕ}
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hwS : w ∈ S)
    (hzlt : z < 63473) (hwz : w ≠ z) (hw65 : w ≠ 65537)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x) : 111260 < w := by
  have hz65 : z ≠ 65537 := by omega
  have hle := triple_prod_le_of_mem hwS hzS h65 hwz hw65 hz65 hprod
  have hzpos : (0 : ℚ) < (z : ℚ) := by have := hge z hzS; positivity
  have hwpos : (0 : ℚ) < (w : ℚ) := by have := hge w hwS; positivity
  have hzle : (z : ℚ) ≤ 63473 := by exact_mod_cast (le_of_lt hzlt)
  have h5z : (5 : ℚ) / 63473 ≤ 5 / (z : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hzpos hzle
  have hw1 : (0 : ℚ) ≤ 1 + 5 / (w : ℚ) := by positivity
  have h65_pos : (0 : ℚ) ≤ 1 + 5 / (65537 : ℚ) := by positivity
  have hle2 : (1 + 5 / (w : ℚ)) * ((1 + 5 / (63473 : ℚ)) * (1 + 5 / (65537 : ℚ))) ≤ 5001 / 5000 := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 : ℚ) + 5 / 63473 ≤ 1 + 5 / (z : ℚ)) h65_pos
    have hmul2 := mul_le_mul_of_nonneg_left hmul hw1
    linarith
  have h3 : (111260 : ℚ) < (w : ℚ) := by
    by_contra hcon
    push Not at hcon
    have h5w : (5 : ℚ) / 111260 ≤ 5 / (w : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hwpos hcon
    have hprod_pos : (0 : ℚ) < (1 + 5 / (63473 : ℚ)) * (1 + 5 / (65537 : ℚ)) := by positivity
    have hmul3 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℚ) + 5 / 111260 ≤ 1 + 5 / (w : ℚ)) (le_of_lt hprod_pos)
    linarith
  exact_mod_cast h3

private lemma third_S_gt_136193_of_43777 {S : Finset ℕ}
    (hzS : 43777 ∈ S) (h65 : 65537 ∈ S) (hwS : 136193 ∈ S)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000) : False := by
  have hle := triple_prod_le_of_mem hwS hzS h65 (by decide) (by decide) (by decide) hprod
  norm_num at hle

private lemma dvd_n_of_dvd_factor {n p r : ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdiv : r ∣ p ^ n.factorization p + 1) : r ∣ n := by
  have htotal : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP
  have hd1 : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← htotal]
    exact Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp
  rw [Nat.add_comm] at hd1
  have hr2n : r ∣ 2 * n := dvd_trans hdiv hd1
  rcases hr.dvd_mul.mp hr2n with hr2' | hrn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2') hr2
  · exact hrn

private lemma no_forbidden_prime_dvd_n {n q z r : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n → p < 41348 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (huniq : ∀ p, (19423 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p < 126943) → p = q)
    (hrp : r.Prime) (hrn : r ∣ n) (hrlt : r ≤ 111260)
    (hrq : r ≠ q) (hrz : r ≠ z) (hr65 : r ≠ 65537)
    (hrnot : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧
      r ≠ 607 ∧ r ≠ 3967 ∧ r ≠ 8191 ∧ r ≠ 19423) : False := by
  by_cases hr2 : r ^ 2 ∣ n
  · have hrS : r ∈ S := (hS r).mpr ⟨hrp, hrnot.1, hr2⟩
    have hgt := third_S_gt_111260 hzS h65 hrS hzlt hrz hr65 hprod hge
    omega
  · by_cases hlt : r < 41348
    · have h := hsmall r hrp hrn hr2 hlt
      rcases hrnot with ⟨h2, h3, h5, h7, h19, h31, h223, h607, h3967, h8191, h19423⟩
      omega
    · have hwin : 19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r < 126943 :=
        ⟨by omega, hrp, hrn, hr2, by omega⟩
      exact hrq (huniq r hwin)

private lemma dvd_pow_add_one_of_odd_mul {b k m : ℕ} (hm : Odd m) :
    b ^ k + 1 ∣ b ^ (k * m) + 1 := by
  rw [pow_mul]
  simpa using hm.nat_add_dvd_pow_add_pow (b ^ k) 1

private lemma sixteen_dvd_v65537 {n q z : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (heven : Even (n.factorization 65537))
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n → p < 41348 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (huniq : ∀ p, (19423 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p < 126943) → p = q)
    (hq50 : 50000 < q) : 16 ∣ n.factorization 65537 := by
  have h65p : Nat.Prime 65537 := by norm_num
  have h65dvd : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by norm_num)) ((hS 65537).mp h65).2.2
  have h65mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h65p, h65dvd, hUP.2.ne'⟩
  have hzge : 40422 ≤ z := z_ge_40422 hzS h65 hzlt hprod hge
  set e := n.factorization 65537
  have h2dvd : 2 ∣ e := even_iff_two_dvd.mp heven
  have h4dvd : 4 ∣ e := by
    by_contra h
    have hm : e = 2 * (2 * (e / 4) + 1) := by omega
    have hdiv : 8681 ∣ 65537 ^ e + 1 := by
      rw [hm]
      exact dvd_trans (by decide : 8681 ∣ 65537 ^ 2 + 1)
        (dvd_pow_add_one_of_odd_mul ⟨e / 4, rfl⟩)
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 8681) (by omega) hdiv
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by omega) (by omega) (by omega) (by omega) (by omega)
  have h8dvd : 8 ∣ e := by
    by_contra h
    have hm : e = 4 * (2 * (e / 8) + 1) := by omega
    have hdiv : 17 ∣ 65537 ^ e + 1 := by
      rw [hm]
      have h17 : 17 ∣ 65537 ^ 4 + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        have h65mod : ((65537 : ℕ) : ZMod 17) = 2 := by decide
        rw [h65mod]
        decide
      exact dvd_trans h17 (dvd_pow_add_one_of_odd_mul ⟨e / 8, rfl⟩)
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 17) (by omega) hdiv
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by omega) (by omega) (by omega) (by omega) (by omega)
  by_contra h16
  have hm : e = 8 * (2 * (e / 16) + 1) := by omega
  have hdiv : 257 ∣ 65537 ^ e + 1 := by
    rw [hm]
    have h257 : 257 ∣ 65537 ^ 8 + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      have h65mod : ((65537 : ℕ) : ZMod 257) = 2 := by decide
      rw [h65mod]
      decide
    exact dvd_trans h257 (dvd_pow_add_one_of_odd_mul ⟨e / 16, rfl⟩)
  have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 257) (by omega) hdiv
  exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
    (by norm_num) hrn (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma zmod_pow_eq_neg_one_of_dvd {p b e : ℕ} (h : p ∣ b ^ e + 1) :
    (b : ZMod p) ^ e = -1 := by
  have h0 : ((b ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma orderOf_properties_of_pow_neg_one {p b e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1) :
    orderOf (b : ZMod p) ∣ 2 * e ∧ ¬ (orderOf (b : ZMod p) ∣ e) ∧
    orderOf (b : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : (b : ZMod p) ^ e = -1 := zmod_pow_eq_neg_one_of_dvd hdiv
  have hne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [h]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have hp2' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2')
  have hne : (b : ZMod p) ^ e ≠ 1 := by rw [hneg]; exact hne1
  have h2e : (b : ZMod p) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    by_cases he : e = 0
    · rw [he, pow_zero] at hneg
      exact hne1 hneg.symm
    · rw [h, zero_pow he] at hneg
      have h10 : (1 : ZMod p) = 0 := by
        have := congrArg Neg.neg hneg
        simpa using this.symm
      exact one_ne_zero h10
  have hfermat : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  exact ⟨orderOf_dvd_of_pow_eq_one h2e,
    fun h => hne (orderOf_dvd_iff_pow_eq_one.mp h),
    orderOf_dvd_of_pow_eq_one hfermat⟩

private lemma mod32_and_dyadic_of_dvd_pow_add_one {p b e t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (he : e % 32 = 16)
    (ht1 : (p - 1) % 2 ^ t = 0) (ht2 : (p - 1) % 2 ^ (t + 1) ≠ 0) :
    p % 32 = 1 ∧ 5 ≤ t ∧ (b : ZMod p) ^ (16 * ((p - 1) / 2 ^ t)) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd2e, hnde, hdp1⟩ := orderOf_properties_of_pow_neg_one hp hp2 hdiv
  set o := orderOf (b : ZMod p)
  have hm : e = 16 * (2 * (e / 32) + 1) := by omega
  have h32o : 32 ∣ o := by
    have h2e : o ∣ 32 * (2 * (e / 32) + 1) := by
      have : 2 * e = 32 * (2 * (e / 32) + 1) := by omega
      rwa [← this]
    have h16 : ¬ (o ∣ 16 * (2 * (e / 32) + 1)) := by rwa [← hm]
    obtain ⟨k, hk⟩ := h2e
    have hk_odd : Odd k := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨j, rfl⟩ := hnot
      apply h16
      refine ⟨j, ?_⟩
      linarith
    have hcopk : Nat.Coprime 32 k := by
      have : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk_odd
      simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using this.pow_left 5
    have h32mul : 32 ∣ o * k := ⟨2 * (e / 32) + 1, hk.symm⟩
    exact hcopk.dvd_of_dvd_mul_right h32mul
  have h32p1 : 32 ∣ p - 1 := dvd_trans h32o hdp1
  have hp32 : p % 32 = 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    omega
  have ht5 : 5 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h2t1 : 2 ^ (t + 1) ∣ 32 := by
      have : t + 1 ≤ 5 := by omega
      exact Nat.pow_dvd_pow 2 this
    have : 2 ^ (t + 1) ∣ p - 1 := dvd_trans h2t1 h32p1
    exact ht2 (Nat.mod_eq_zero_of_dvd this)
  obtain ⟨d, hd⟩ := h32o
  have hd_odd : Odd d := by
    have h2e : 32 * d ∣ 32 * (2 * (e / 32) + 1) := by
      rw [← hd]
      have : 2 * e = 32 * (2 * (e / 32) + 1) := by omega
      rwa [← this]
    have hd_dvd : d ∣ 2 * (e / 32) + 1 := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h2e
    exact Odd.of_dvd_nat ⟨e / 32, rfl⟩ hd_dvd
  set u := (p - 1) / 2 ^ t
  have hu_eq : p - 1 = 2 ^ t * u := by
    have : 2 ^ t ∣ p - 1 := Nat.dvd_of_mod_eq_zero ht1
    exact (Nat.mul_div_cancel' this).symm
  have hu_odd : Odd u := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨j, hj⟩ := hnot
    apply ht2
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨j, ?_⟩
    rw [hu_eq, hj, pow_succ]
    ring
  have hd_dvd_u : d ∣ u := by
    have hd_p1 : d ∣ 2 ^ t * u := by
      rw [← hu_eq]
      exact dvd_trans ⟨32, by rw [hd, mul_comm]⟩ hdp1
    have hcop : Nat.Coprime d (2 ^ t) :=
      (Nat.coprime_two_right.mpr hd_odd).pow_right t
    exact hcop.dvd_of_dvd_mul_left hd_p1
  obtain ⟨k, hk⟩ := hd_dvd_u
  have hk_odd : Odd k := Odd.of_dvd_nat hu_odd ⟨d, by rw [hk, mul_comm]⟩
  have h16d_sq : ((b : ZMod p) ^ (16 * d)) ^ 2 = 1 := by
    rw [← pow_mul, show 16 * d * 2 = o by omega]
    exact pow_orderOf_eq_one _
  have h16d_ne : (b : ZMod p) ^ (16 * d) ≠ 1 := by
    intro h
    have hdvd := orderOf_dvd_of_pow_eq_one h
    have hpos : 0 < o := by
      rw [hd]
      have : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd_odd)
      omega
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have h16d_neg : (b : ZMod p) ^ (16 * d) = -1 := by
    have hsq := sq_eq_one_iff.mp h16d_sq
    exact hsq.resolve_left h16d_ne
  refine ⟨hp32, ht5, ?_⟩
  rw [hk, show 16 * (d * k) = 16 * d * k by ring, pow_mul, h16d_neg, hk_odd.neg_one_pow]

private lemma mod32_and_not_one_of_16_dvd {p b e t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1) (h16 : 16 ∣ e)
    (ht1 : (p - 1) % 2 ^ t = 0) (ht2 : (p - 1) % 2 ^ (t + 1) ≠ 0) :
    p % 32 = 1 ∧ 5 ≤ t ∧ (b : ZMod p) ^ (16 * ((p - 1) / 2 ^ t)) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd2e, hnde, hdp1⟩ := orderOf_properties_of_pow_neg_one hp hp2 hdiv
  set o := orderOf (b : ZMod p)
  have h32o : 32 ∣ o := by
    obtain ⟨m, rfl⟩ := h16
    have hm_ne : m ≠ 0 := by
      rintro rfl
      exact hnde (by simp)
    have hpow2 : ∀ s : ℕ, 2 ^ s ∣ m → ¬ (2 ^ (s + 1) ∣ m) → 2 ^ (s + 5) ∣ o := by
      intro s hs1 hs2
      obtain ⟨j, rfl⟩ := hs1
      have hj_odd : Odd j := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨k, rfl⟩ := hnot
        apply hs2
        exact ⟨k, by rw [pow_succ]; ring⟩
      have h2e : o ∣ 2 ^ (s + 5) * j := by
        have : 2 * (16 * (2 ^ s * j)) = 2 ^ (s + 5) * j := by
          rw [pow_add]; norm_num; ring
        rwa [← this]
      have hne : ¬ (o ∣ 2 ^ (s + 4) * j) := by
        have : 16 * (2 ^ s * j) = 2 ^ (s + 4) * j := by
          rw [pow_add]; norm_num; ring
        rwa [← this]
      obtain ⟨k, hk⟩ := h2e
      have hk_odd : Odd k := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨r, rfl⟩ := hnot
        apply hne
        refine ⟨r, ?_⟩
        have hstep : 2 ^ (s + 5) * j = 2 * (2 ^ (s + 4) * j) := by
          rw [show s + 5 = (s + 4) + 1 by omega, pow_succ]; ring
        linarith
      have hcopk : Nat.Coprime (2 ^ (s + 5)) k :=
        (Nat.coprime_two_left.mpr hk_odd).pow_left (s + 5)
      exact hcopk.dvd_of_dvd_mul_right ⟨j, hk.symm⟩
    set s := m.factorization 2
    have hs1 : 2 ^ s ∣ m := Nat.ordProj_dvd m 2
    have hs2 : ¬ (2 ^ (s + 1) ∣ m) := by
      intro h
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hm_ne).mp h
      omega
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5 ≤ s + 5)) (hpow2 s hs1 hs2)
  have h32p1 : 32 ∣ p - 1 := dvd_trans h32o hdp1
  have hp32 : p % 32 = 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    omega
  have ht5 : 5 ≤ t := by
    by_contra hlt
    push Not at hlt
    exact ht2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : t + 1 ≤ 5)) h32p1))
  refine ⟨hp32, ht5, ?_⟩
  intro h1
  have hdvd : o ∣ 16 * ((p - 1) / 2 ^ t) := orderOf_dvd_of_pow_eq_one h1
  have h32_dvd : 32 ∣ 16 * ((p - 1) / 2 ^ t) := dvd_trans h32o hdvd
  have h2_dvd : 2 ∣ (p - 1) / 2 ^ t := by
    have : 16 * 2 ∣ 16 * ((p - 1) / 2 ^ t) := by simpa using h32_dvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp this
  obtain ⟨j, hj⟩ := h2_dvd
  apply ht2
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨j, ?_⟩
  have hmul : 2 ^ t * ((p - 1) / 2 ^ t) = p - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ht1)
  rw [← hmul, hj, pow_succ]
  ring

private lemma exists_v2_lt_16 {m : ℕ} (hm0 : 0 < m) (hmlt : m < 2 ^ 16) :
    ∃ t : Fin 16, m % 2 ^ t.val = 0 ∧ m % 2 ^ (t.val + 1) ≠ 0 := by
  set s := m.factorization 2
  have hs1 : 2 ^ s ∣ m := Nat.ordProj_dvd m 2
  have hs2 : ¬ (2 ^ (s + 1) ∣ m) := by
    intro h
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm0)).mp h
    omega
  have hslt : s < 16 := by
    by_contra hge
    push Not at hge
    have hle : 2 ^ 16 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hge
    have hle2 : 2 ^ s ≤ m := Nat.le_of_dvd hm0 hs1
    omega
  exact ⟨⟨s, hslt⟩, Nat.mod_eq_zero_of_dvd hs1, fun h => hs2 (Nat.dvd_of_mod_eq_zero h)⟩

private lemma exists_v2_lt_17 {m : ℕ} (hm0 : 0 < m) (hmlt : m < 2 ^ 17) :
    ∃ t : Fin 17, m % 2 ^ t.val = 0 ∧ m % 2 ^ (t.val + 1) ≠ 0 := by
  set s := m.factorization 2
  have hs1 : 2 ^ s ∣ m := Nat.ordProj_dvd m 2
  have hs2 : ¬ (2 ^ (s + 1) ∣ m) := by
    intro h
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm0)).mp h
    omega
  have hslt : s < 17 := by
    by_contra hge
    push Not at hge
    have hle : 2 ^ 17 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hge
    have hle2 : 2 ^ s ≤ m := Nat.le_of_dvd hm0 hs1
    omega
  exact ⟨⟨s, hslt⟩, Nat.mod_eq_zero_of_dvd hs1, fun h => hs2 (Nat.dvd_of_mod_eq_zero h)⟩

private lemma exact_v2_exp_of_cert {p b e r u : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (hu_odd : Odd u)
    (hhi : (b : ZMod p) ^ (2 ^ (r + 1) * u) = 1)
    (hlo : (b : ZMod p) ^ (2 ^ r * u) ≠ 1) :
    2 ^ r ∣ e ∧ Odd (e / 2 ^ r) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd2e, hnde, _⟩ := orderOf_properties_of_pow_neg_one hp hp2 hdiv
  set o := orderOf (b : ZMod p)
  have ho_hi : o ∣ 2 ^ (r + 1) * u := orderOf_dvd_of_pow_eq_one hhi
  have ho_lo : ¬ (o ∣ 2 ^ r * u) := fun h => hlo (orderOf_dvd_iff_pow_eq_one.mp h)
  have hpow_dvd : 2 ^ (r + 1) ∣ o := by
    obtain ⟨k, hk⟩ := ho_hi
    have hk_odd : Odd k := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨j, rfl⟩ := hnot
      apply ho_lo
      refine ⟨j, ?_⟩
      have hstep : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by rw [pow_succ]; ring
      linarith
    have hcop : Nat.Coprime (2 ^ (r + 1)) k :=
      (Nat.coprime_two_left.mpr hk_odd).pow_left (r + 1)
    exact hcop.dvd_of_dvd_mul_right ⟨u, hk.symm⟩
  have h2r_e : 2 ^ r ∣ e := by
    have h1 : 2 ^ (r + 1) ∣ 2 * e := dvd_trans hpow_dvd hd2e
    rw [pow_succ, mul_comm (2 ^ r) 2] at h1
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h1
  refine ⟨h2r_e, ?_⟩
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨j, hj⟩ := hnot
  have h2r1_e : 2 ^ (r + 1) ∣ e := by
    refine ⟨j, ?_⟩
    have hm : 2 ^ r * (e / 2 ^ r) = e := Nat.mul_div_cancel' h2r_e
    rw [← hm, hj, pow_succ]
    ring
  obtain ⟨m, hm⟩ := h2r1_e
  obtain ⟨d, hd⟩ := hpow_dvd
  have hd_odd : Odd d := by
    have : 2 ^ (r + 1) * d ∣ 2 ^ (r + 1) * u := by rwa [← hd]
    exact Odd.of_dvd_nat hu_odd ((Nat.mul_dvd_mul_iff_left (by positivity)).mp this)
  have hd_dvd_2m : d ∣ 2 * m := by
    have : 2 ^ (r + 1) * d ∣ 2 ^ (r + 1) * (2 * m) := by
      rw [← hd, show 2 ^ (r + 1) * (2 * m) = 2 * e by rw [hm]; ring]
      exact hd2e
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp this
  have hd_dvd_m : d ∣ m := (Nat.coprime_two_right.mpr hd_odd).dvd_of_dvd_mul_left hd_dvd_2m
  apply hnde
  rw [hd, hm]
  exact Nat.mul_dvd_mul_left (2 ^ (r + 1)) hd_dvd_m

private lemma prime_dvd_exp_of_cert {p b e r u ell w : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (hell : ell.Prime) (hell2 : ell ≠ 2)
    (hhi : (b : ZMod p) ^ (2 ^ (r + 1) * u) = 1)
    (hu_eq : ∃ s, u = ell ^ s * w)
    (hw_not : (b : ZMod p) ^ (2 ^ (r + 1) * w) ≠ 1) : ell ∣ e := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd2e, _, _⟩ := orderOf_properties_of_pow_neg_one hp hp2 hdiv
  set o := orderOf (b : ZMod p)
  have ho_hi : o ∣ 2 ^ (r + 1) * u := orderOf_dvd_of_pow_eq_one hhi
  have ho_not : ¬ (o ∣ 2 ^ (r + 1) * w) := fun h => hw_not (orderOf_dvd_iff_pow_eq_one.mp h)
  obtain ⟨s, rfl⟩ := hu_eq
  have hell_o : ell ∣ o := by
    by_contra hnot
    have hcop : Nat.Coprime o (ell ^ s) :=
      (hell.coprime_iff_not_dvd.mpr hnot).symm.pow_right s
    have hmul : o ∣ ell ^ s * (2 ^ (r + 1) * w) := by
      simpa [mul_assoc, mul_left_comm] using ho_hi
    exact ho_not (hcop.dvd_of_dvd_mul_left hmul)
  have hell_2e : ell ∣ 2 * e := dvd_trans hell_o hd2e
  rcases hell.dvd_mul.mp hell_2e with h2 | he
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hell Nat.prime_two).mp h2) hell2
  · exact he

private lemma forced_prime_of_cert_0 {p b e r u rf : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (hu_odd : Odd u)
    (hhi : (b : ZMod p) ^ (2 ^ (r + 1) * u) = 1)
    (hlo : (b : ZMod p) ^ (2 ^ r * u) ≠ 1)
    (hrf : (b : ZMod rf) ^ (2 ^ r) + 1 = 0) : rf ∣ b ^ e + 1 := by
  obtain ⟨h2r, hodd⟩ := exact_v2_exp_of_cert hp hp2 hdiv hu_odd hhi hlo
  have hrf_dvd : rf ∣ b ^ (2 ^ r) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hrf
  have hm : e = 2 ^ r * (e / 2 ^ r) := (Nat.mul_div_cancel' h2r).symm
  rw [hm]
  exact dvd_trans hrf_dvd (dvd_pow_add_one_of_odd_mul hodd)

private lemma forced_prime_of_cert_1 {p b e r u ell w rf : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (hu_odd : Odd u)
    (hell : ell.Prime) (hell2 : ell ≠ 2)
    (hhi : (b : ZMod p) ^ (2 ^ (r + 1) * u) = 1)
    (hlo : (b : ZMod p) ^ (2 ^ r * u) ≠ 1)
    (hu_ell : ∃ s, u = ell ^ s * w)
    (hw_not : (b : ZMod p) ^ (2 ^ (r + 1) * w) ≠ 1)
    (hrf : (b : ZMod rf) ^ (2 ^ r * ell) + 1 = 0) : rf ∣ b ^ e + 1 := by
  obtain ⟨h2r, hodd⟩ := exact_v2_exp_of_cert hp hp2 hdiv hu_odd hhi hlo
  have hell_e := prime_dvd_exp_of_cert hp hp2 hdiv hell hell2 hhi hu_ell hw_not
  have hcop : Nat.Coprime (2 ^ r) ell :=
    (Nat.coprime_two_left.mpr (hell.odd_of_ne_two hell2)).pow_left r
  have hk_dvd : 2 ^ r * ell ∣ e := hcop.mul_dvd_of_dvd_of_dvd h2r hell_e
  have hodd_q : Odd (e / (2 ^ r * ell)) := by
    have h1 : e / 2 ^ r = ell * (e / (2 ^ r * ell)) := by
      have hm : e = 2 ^ r * (ell * (e / (2 ^ r * ell))) := by
        have := (Nat.mul_div_cancel' hk_dvd).symm
        linarith [show 2 ^ r * ell * (e / (2 ^ r * ell)) =
          2 ^ r * (ell * (e / (2 ^ r * ell))) by ring]
      conv_lhs => rw [hm]
      rw [Nat.mul_div_cancel_left _ (by positivity)]
    exact Odd.of_dvd_nat hodd ⟨ell, by rw [h1, mul_comm]⟩
  have hrf_dvd : rf ∣ b ^ (2 ^ r * ell) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hrf
  have hm : e = (2 ^ r * ell) * (e / (2 ^ r * ell)) := (Nat.mul_div_cancel' hk_dvd).symm
  rw [hm]
  exact dvd_trans hrf_dvd (dvd_pow_add_one_of_odd_mul hodd_q)

private lemma forced_prime_of_cert_2 {p b e r u ell1 w1 ell2 w2 rf : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ b ^ e + 1)
    (hu_odd : Odd u)
    (hell1 : ell1.Prime) (hell12 : ell1 ≠ 2)
    (hell2 : ell2.Prime) (hell22 : ell2 ≠ 2) (hdiff : ell1 ≠ ell2)
    (hhi : (b : ZMod p) ^ (2 ^ (r + 1) * u) = 1)
    (hlo : (b : ZMod p) ^ (2 ^ r * u) ≠ 1)
    (hu_ell1 : ∃ s, u = ell1 ^ s * w1)
    (hw1_not : (b : ZMod p) ^ (2 ^ (r + 1) * w1) ≠ 1)
    (hu_ell2 : ∃ s, u = ell2 ^ s * w2)
    (hw2_not : (b : ZMod p) ^ (2 ^ (r + 1) * w2) ≠ 1)
    (hrf : (b : ZMod rf) ^ (2 ^ r * ell1 * ell2) + 1 = 0) : rf ∣ b ^ e + 1 := by
  obtain ⟨h2r, hodd⟩ := exact_v2_exp_of_cert hp hp2 hdiv hu_odd hhi hlo
  have h1 := prime_dvd_exp_of_cert hp hp2 hdiv hell1 hell12 hhi hu_ell1 hw1_not
  have h2 := prime_dvd_exp_of_cert hp hp2 hdiv hell2 hell22 hhi hu_ell2 hw2_not
  have hcop1 : Nat.Coprime (2 ^ r) ell1 :=
    (Nat.coprime_two_left.mpr (hell1.odd_of_ne_two hell12)).pow_left r
  have hk1 : 2 ^ r * ell1 ∣ e := hcop1.mul_dvd_of_dvd_of_dvd h2r h1
  have hcop2 : Nat.Coprime (2 ^ r * ell1) ell2 := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.coprime_two_left.mpr (hell2.odd_of_ne_two hell22)).pow_left r
    · exact (Nat.coprime_primes hell1 hell2).mpr hdiff
  have hk2 : 2 ^ r * ell1 * ell2 ∣ e := hcop2.mul_dvd_of_dvd_of_dvd hk1 h2
  have hodd_q : Odd (e / (2 ^ r * ell1 * ell2)) := by
    have hdiv_eq : e / 2 ^ r = (ell1 * ell2) * (e / (2 ^ r * ell1 * ell2)) := by
      have hm : e = 2 ^ r * ((ell1 * ell2) * (e / (2 ^ r * ell1 * ell2))) := by
        have := (Nat.mul_div_cancel' hk2).symm
        linarith [show 2 ^ r * ell1 * ell2 * (e / (2 ^ r * ell1 * ell2)) =
          2 ^ r * (ell1 * ell2 * (e / (2 ^ r * ell1 * ell2))) by ring]
      conv_lhs => rw [hm]
      rw [Nat.mul_div_cancel_left _ (by positivity)]
    exact Odd.of_dvd_nat hodd ⟨ell1 * ell2, by rw [hdiv_eq, mul_comm]⟩
  have hrf_dvd : rf ∣ b ^ (2 ^ r * ell1 * ell2) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hrf
  have hm : e = (2 ^ r * ell1 * ell2) * (e / (2 ^ r * ell1 * ell2)) :=
    (Nat.mul_div_cancel' hk2).symm
  rw [hm]
  exact dvd_trans hrf_dvd (dvd_pow_add_one_of_odd_mul hodd_q)

private lemma pm_lt (fuel b e m : ℕ) (hm : 0 < m) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      fuel b e m < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ f =>
    dsimp only
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma pm_zmod_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      fuel b e m : ℕ) : ZMod m) = ((b : ℕ) : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp
  | succ f ih =>
    dsimp only
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
        omega
      rw [ZMod.natCast_mod]; push_cast
      rw [ih (e / 2) hlt, ← pow_mul, show (e / 2) * 2 = e by omega]
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
        omega
      rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_mod]; push_cast
      rw [ih (e / 2) hlt, ← pow_mul, ← pow_succ, show (e / 2) * 2 + 1 = e by omega]

private lemma zmod_pow_eq_one_of_pm {b e m : ℕ}
    (hpm : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      18 b e m = 1)
    (he : e < 2 ^ 18) : ((b : ℕ) : ZMod m) ^ e = 1 := by
  rw [← pm_zmod_eq 18 b e m he, hpm]
  simp

private lemma zmod_pow_ne_one_of_pm {b e m : ℕ}
    (hpm : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      18 b e m ≠ 1)
    (hm : 1 < m) (he : e < 2 ^ 18) : ((b : ℕ) : ZMod m) ^ e ≠ 1 := by
  intro h
  have h1 := pm_zmod_eq 18 b e m he
  rw [h] at h1
  haveI : NeZero m := ⟨by omega⟩
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (pm_lt 18 b e m (by omega)), ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt hm] at hv
  exact hpm hv

private lemma zmod_pow_add_one_eq_zero_of_pm {b e m : ℕ}
    (hpm : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      18 b e m = m - 1)
    (hm : 0 < m) (he : e < 2 ^ 18) : ((b : ℕ) : ZMod m) ^ e + 1 = 0 := by
  rw [← pm_zmod_eq 18 b e m he, hpm]
  have hadd : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = ((m : ℕ) : ZMod m) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hm]
  rw [show ((m - 1 : ℕ) : ZMod m) + 1 = ((m : ℕ) : ZMod m) by simpa using hadd, ZMod.natCast_self]

private lemma oddPart_rec_eq (fuel m t : ℕ) (ht : t ≤ fuel)
    (ht1 : m % 2 ^ t = 0) (ht2 : m % 2 ^ (t + 1) ≠ 0) :
    Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun x => x)
      (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x)
      fuel m = m / 2 ^ t := by
  induction fuel generalizing m t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | succ f ih =>
    dsimp only
    cases t with
    | zero =>
      simp only [pow_zero, zero_add, pow_one] at ht1 ht2
      simp [ht2]
    | succ t' =>
      have h2m : m % 2 = 0 := by
        have h2d : 2 ∣ 2 ^ (t' + 1) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_trans h2d (Nat.dvd_of_mod_eq_zero ht1))
      rw [if_pos h2m]
      have ht1' : (m / 2) % 2 ^ t' = 0 := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ht1
        have : m / 2 = 2 ^ t' * k := by
          rw [hk, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [this]
        exact Nat.mul_mod_right _ _
      have ht2' : (m / 2) % 2 ^ (t' + 1) ≠ 0 := by
        intro h0
        apply ht2
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2m)
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨k, ?_⟩
        rw [← hm2, hk, pow_succ']
        ring
      rw [ih (m / 2) t' (by omega) ht1' ht2', Nat.div_div_eq_div_mul, ← pow_succ']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma scan_z_dyadic (z : ℕ) (t : Fin 16)
    (hzlo : 40422 ≤ z) (hzhi : z < 63473) (hzmod : z % 96 = 1)
    (ht5 : 5 ≤ t.val) (ht1 : (z - 1) % 2 ^ t.val = 0) (ht2 : (z - 1) % 2 ^ (t.val + 1) ≠ 0)
    (hpow : ((2 : ℕ) : ZMod z) ^ (16 * ((z - 1) / 2 ^ t.val)) = -1) :
    (z = 41281 ∨ z = 47809 ∨ z = 53569 ∨ z = 57601) ∨
      (5 ∣ 2 * z - 1 ∨ 7 ∣ 2 * z - 1 ∨ 13 ∣ 2 * z - 1 ∨ 31 ∣ 2 * z - 1 ∨
       37 ∣ 2 * z - 1 ∨ 193 ∣ 2 * z - 1 ∨ 263 ∣ 2 * z - 1) := by
  have hdec : ∀ k : Fin 241,
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ m => 1 % m)
        (fun _ ih b e m =>
          if e = 0 then 1 % m
          else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
          else (((ih b (e / 2) m ^ 2) % m) * b) % m)
        17 2 (16 * Nat.rec (motive := fun _ => ℕ → ℕ)
          (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x) 16 (40417 + 96 * k.val - 1))
        (40417 + 96 * k.val) = 40417 + 96 * k.val - 1 →
      (40417 + 96 * k.val = 41281 ∨ 40417 + 96 * k.val = 47809 ∨
       40417 + 96 * k.val = 53569 ∨ 40417 + 96 * k.val = 57601) ∨
      (5 ∣ 2 * (40417 + 96 * k.val) - 1 ∨ 7 ∣ 2 * (40417 + 96 * k.val) - 1 ∨
       13 ∣ 2 * (40417 + 96 * k.val) - 1 ∨ 31 ∣ 2 * (40417 + 96 * k.val) - 1 ∨
       37 ∣ 2 * (40417 + 96 * k.val) - 1 ∨ 193 ∣ 2 * (40417 + 96 * k.val) - 1 ∨
       263 ∣ 2 * (40417 + 96 * k.val) - 1) := by
    decide
  obtain ⟨k, hklt, rfl⟩ : ∃ k < 241, 40417 + 96 * k = z := ⟨(z - 40417) / 96, by omega, by omega⟩
  have hu : Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x)
      16 (40417 + 96 * k - 1) = (40417 + 96 * k - 1) / 2 ^ t.val :=
    oddPart_rec_eq 16 (40417 + 96 * k - 1) t.val (by omega) ht1 ht2
  have hlt : 16 * ((40417 + 96 * k - 1) / 2 ^ t.val) < 2 ^ 17 := by
    have h2t : 32 ≤ 2 ^ t.val := by
      have : 2 ^ 5 ≤ 2 ^ t.val := Nat.pow_le_pow_right (by norm_num) ht5
      norm_num at this; exact this
    have hdiv2 : (40417 + 96 * k - 1) / 2 ^ t.val ≤ (40417 + 96 * k - 1) / 32 :=
      Nat.div_le_div_left h2t (by norm_num)
    omega
  have hval : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 2 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) =
      40417 + 96 * k - 1 := by
    have heq := pm_zmod_eq 17 2 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) hlt
    rw [hpow] at heq
    have hsum : (((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 2 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) + 1 : ℕ) :
      ZMod (40417 + 96 * k))) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, heq]; ring
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
    have hpm_lt := pm_lt 17 2 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) (by omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hstep := hdec ⟨k, hklt⟩
  rw [Fin.val_mk, hu] at hstep
  exact hstep hval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma scan_q_dyadic (z : ℕ) (t : Fin 17)
    (hzlo : 40422 ≤ z) (hzhi : z < 63473) (hzmod : z % 48 = 1)
    (ht5 : 5 ≤ t.val) (ht1 : (2 * z - 1 - 1) % 2 ^ t.val = 0)
    (ht2 : (2 * z - 1 - 1) % 2 ^ (t.val + 1) ≠ 0)
    (hpow : ((2 : ℕ) : ZMod (2 * z - 1)) ^ (16 * ((2 * z - 1 - 1) / 2 ^ t.val)) = -1) :
    (z = 44257 ∨ z = 44449 ∨ z = 47809 ∨ z = 53857 ∨ z = 55009 ∨ z = 59809) ∨
      (5 ∣ z ∨ 7 ∣ z ∨ 13 ∣ z ∨ 17 ∣ z ∨ 23 ∣ z ∨ 181 ∣ z) := by
  have hdec : ∀ k : Fin 481,
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ m => 1 % m)
        (fun _ ih b e m =>
          if e = 0 then 1 % m
          else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
          else (((ih b (e / 2) m ^ 2) % m) * b) % m)
        17 2 (16 * Nat.rec (motive := fun _ => ℕ → ℕ)
          (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x) 17 (2 * (40417 + 48 * k.val) - 1 - 1))
        (2 * (40417 + 48 * k.val) - 1) = 2 * (40417 + 48 * k.val) - 1 - 1 →
      (40417 + 48 * k.val = 44257 ∨ 40417 + 48 * k.val = 44449 ∨
       40417 + 48 * k.val = 47809 ∨ 40417 + 48 * k.val = 53857 ∨
       40417 + 48 * k.val = 55009 ∨ 40417 + 48 * k.val = 59809) ∨
      (5 ∣ 40417 + 48 * k.val ∨ 7 ∣ 40417 + 48 * k.val ∨ 13 ∣ 40417 + 48 * k.val ∨
       17 ∣ 40417 + 48 * k.val ∨ 23 ∣ 40417 + 48 * k.val ∨ 181 ∣ 40417 + 48 * k.val) := by
    decide
  obtain ⟨k, hklt, rfl⟩ : ∃ k < 481, 40417 + 48 * k = z := ⟨(z - 40417) / 48, by omega, by omega⟩
  have hu : Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x)
      17 (2 * (40417 + 48 * k) - 1 - 1) = (2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val :=
    oddPart_rec_eq 17 (2 * (40417 + 48 * k) - 1 - 1) t.val (by omega) ht1 ht2
  have hlt : 16 * ((2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val) < 2 ^ 17 := by
    have h2t : 32 ≤ 2 ^ t.val := by
      have : 2 ^ 5 ≤ 2 ^ t.val := Nat.pow_le_pow_right (by norm_num) ht5
      norm_num at this; exact this
    have hdiv2 : (2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val ≤ (2 * (40417 + 48 * k) - 1 - 1) / 32 :=
      Nat.div_le_div_left h2t (by norm_num)
    omega
  have hval : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 2 (16 * ((2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val)) (2 * (40417 + 48 * k) - 1) =
      2 * (40417 + 48 * k) - 1 - 1 := by
    have heq := pm_zmod_eq 17 2 (16 * ((2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val))
      (2 * (40417 + 48 * k) - 1) hlt
    rw [hpow] at heq
    have hsum : (((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 2 (16 * ((2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val)) (2 * (40417 + 48 * k) - 1) + 1 : ℕ) :
      ZMod (2 * (40417 + 48 * k) - 1))) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, heq]; ring
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
    have hpm_lt := pm_lt 17 2 (16 * ((2 * (40417 + 48 * k) - 1 - 1) / 2 ^ t.val))
      (2 * (40417 + 48 * k) - 1) (by omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hstep := hdec ⟨k, hklt⟩
  rw [Fin.val_mk, hu] at hstep
  exact hstep hval

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma scan_z_65537 (z : ℕ) (t : Fin 16)
    (hzlo : 40422 ≤ z) (hzhi : z < 63473) (hzmod : z % 96 = 1)
    (ht5 : 5 ≤ t.val) (ht1 : (z - 1) % 2 ^ t.val = 0) (ht2 : (z - 1) % 2 ^ (t.val + 1) ≠ 0)
    (hf1 : ((65537 : ℕ) : ZMod z) ^ (z - 1) = 1)
    (hf2 : ((2 : ℕ) : ZMod (2 * z - 1)) ^ (2 * z - 2) = 1)
    (hnot1 : ((65537 : ℕ) : ZMod z) ^ (16 * ((z - 1) / 2 ^ t.val)) ≠ 1) :
    z = 41281 ∨ z = 42337 ∨ z = 43777 ∨ z = 44449 ∨ z = 47137 ∨ z = 51169 ∨
      z = 53377 ∨ z = 53569 ∨ z = 57601 ∨ z = 59617 ∨ z = 59809 ∨ z = 60289 ∨
      z = 60961 ∨ z = 61729 := by
  have hdec : ∀ k : Fin 241,
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ m => 1 % m)
        (fun _ ih b e m =>
          if e = 0 then 1 % m
          else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
          else (((ih b (e / 2) m ^ 2) % m) * b) % m)
        17 65537 (40417 + 96 * k.val - 1) (40417 + 96 * k.val) = 1 →
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ m => 1 % m)
        (fun _ ih b e m =>
          if e = 0 then 1 % m
          else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
          else (((ih b (e / 2) m ^ 2) % m) * b) % m)
        18 2 (2 * (40417 + 96 * k.val) - 2) (2 * (40417 + 96 * k.val) - 1) = 1 →
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ m => 1 % m)
        (fun _ ih b e m =>
          if e = 0 then 1 % m
          else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
          else (((ih b (e / 2) m ^ 2) % m) * b) % m)
        17 65537 (16 * Nat.rec (motive := fun _ => ℕ → ℕ)
          (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x) 16 (40417 + 96 * k.val - 1))
        (40417 + 96 * k.val) ≠ 1 →
      40417 + 96 * k.val = 41281 ∨ 40417 + 96 * k.val = 42337 ∨ 40417 + 96 * k.val = 43777 ∨
        40417 + 96 * k.val = 44449 ∨ 40417 + 96 * k.val = 47137 ∨ 40417 + 96 * k.val = 51169 ∨
        40417 + 96 * k.val = 53377 ∨ 40417 + 96 * k.val = 53569 ∨ 40417 + 96 * k.val = 57601 ∨
        40417 + 96 * k.val = 59617 ∨ 40417 + 96 * k.val = 59809 ∨ 40417 + 96 * k.val = 60289 ∨
        40417 + 96 * k.val = 60961 ∨ 40417 + 96 * k.val = 61729 := by
    decide
  obtain ⟨k, hklt, rfl⟩ : ∃ k < 241, 40417 + 96 * k = z := ⟨(z - 40417) / 96, by omega, by omega⟩
  have hu : Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun x => x) (fun _ ih x => if x % 2 = 0 then ih (x / 2) else x)
      16 (40417 + 96 * k - 1) = (40417 + 96 * k - 1) / 2 ^ t.val :=
    oddPart_rec_eq 16 (40417 + 96 * k - 1) t.val (by omega) ht1 ht2
  have h1lt : 40417 + 96 * k - 1 < 2 ^ 17 := by omega
  have h2lt : 2 * (40417 + 96 * k) - 2 < 2 ^ 18 := by omega
  have h3lt : 16 * ((40417 + 96 * k - 1) / 2 ^ t.val) < 2 ^ 17 := by
    have h2t : 32 ≤ 2 ^ t.val := by
      have : 2 ^ 5 ≤ 2 ^ t.val := Nat.pow_le_pow_right (by norm_num) ht5
      norm_num at this; exact this
    have hdiv2 : (40417 + 96 * k - 1) / 2 ^ t.val ≤ (40417 + 96 * k - 1) / 32 :=
      Nat.div_le_div_left h2t (by norm_num)
    omega
  haveI : NeZero (40417 + 96 * k) := ⟨by omega⟩
  haveI : NeZero (2 * (40417 + 96 * k) - 1) := ⟨by omega⟩
  have hz_gt1 : 1 < 40417 + 96 * k := by omega
  have hq_gt1 : 1 < 2 * (40417 + 96 * k) - 1 := by omega
  have h1val : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 65537 (40417 + 96 * k - 1) (40417 + 96 * k) = 1 := by
    have heq := pm_zmod_eq 17 65537 (40417 + 96 * k - 1) (40417 + 96 * k) h1lt
    have hlt' := pm_lt 17 65537 (40417 + 96 * k - 1) (40417 + 96 * k) (by omega)
    generalize Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 65537 (40417 + 96 * k - 1) (40417 + 96 * k) = v at heq hlt' ⊢
    rw [hf1] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hz_gt1] at hv
    exact hv
  have h2val : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      18 2 (2 * (40417 + 96 * k) - 2) (2 * (40417 + 96 * k) - 1) = 1 := by
    have heq := pm_zmod_eq 18 2 (2 * (40417 + 96 * k) - 2) (2 * (40417 + 96 * k) - 1) h2lt
    have hlt' := pm_lt 18 2 (2 * (40417 + 96 * k) - 2) (2 * (40417 + 96 * k) - 1) (by omega)
    generalize Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      18 2 (2 * (40417 + 96 * k) - 2) (2 * (40417 + 96 * k) - 1) = v at heq hlt' ⊢
    rw [hf2] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq_gt1] at hv
    exact hv
  have h3val : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 65537 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) ≠ 1 := by
    have heq := pm_zmod_eq 17 65537 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) h3lt
    generalize Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ m => 1 % m)
      (fun _ ih b e m =>
        if e = 0 then 1 % m
        else if e % 2 = 0 then (ih b (e / 2) m ^ 2) % m
        else (((ih b (e / 2) m ^ 2) % m) * b) % m)
      17 65537 (16 * ((40417 + 96 * k - 1) / 2 ^ t.val)) (40417 + 96 * k) = v at heq ⊢
    intro h
    rw [h] at heq
    exact hnot1 (by simpa using heq.symm)
  have hstep := hdec ⟨k, hklt⟩
  rw [Fin.val_mk, hu] at hstep
  exact hstep h1val h2val h3val

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma not_z_dvd_two_pow_add_one {n q z : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (ha32 : padicValNat 2 n % 32 = 16) (ha48 : 48 ≤ padicValNat 2 n)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n → p < 41348 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (huniq : ∀ p, (19423 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p < 126943) → p = q)
    (hqp : q.Prime) (hq50 : 50000 < q) (hlink : q + 1 = 2 * z) (hz3 : z % 3 = 1) :
    ¬ (z ∣ 2 ^ padicValNat 2 n + 1) := by
  intro hdiv
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hz2 : z ≠ 2 := ((hS z).mp hzS).2.1
  have hzge : 40422 ≤ z := z_ge_40422 hzS h65 hzlt hprod hge
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hUP.2.ne'⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨t, ht1, ht2⟩ := exists_v2_lt_16 (by omega : 0 < z - 1) (by omega : z - 1 < 2 ^ 16)
  obtain ⟨hz32, ht5, hpow⟩ := mod32_and_dyadic_of_dvd_pow_add_one hzp hz2 hdiv ha32 ht1 ht2
  rcases scan_z_dyadic z t hzge hzlt (by omega) ht5 ht1 ht2 hpow with hcases | hcomp
  · have h193 : 193 ∣ 2 ^ padicValNat 2 n + 1 := by
      rcases hcases with rfl | rfl | rfl | rfl
      · exact forced_prime_of_cert_1 (r := 4) (u := 645) (ell := 3) (w := 215) (rf := 193)
          hzp hz2 hdiv ⟨322, rfl⟩ (by norm_num) (by decide)
          (zmod_pow_eq_one_of_pm (by decide) (by decide))
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          ⟨1, by norm_num⟩
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      · exact forced_prime_of_cert_1 (r := 4) (u := 747) (ell := 3) (w := 83) (rf := 193)
          hzp hz2 hdiv ⟨373, rfl⟩ (by norm_num) (by decide)
          (zmod_pow_eq_one_of_pm (by decide) (by decide))
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          ⟨2, by norm_num⟩
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      · exact forced_prime_of_cert_1 (r := 4) (u := 837) (ell := 3) (w := 31) (rf := 193)
          hzp hz2 hdiv ⟨418, rfl⟩ (by norm_num) (by decide)
          (zmod_pow_eq_one_of_pm (by decide) (by decide))
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          ⟨3, by norm_num⟩
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      · exact forced_prime_of_cert_1 (r := 4) (u := 225) (ell := 3) (w := 25) (rf := 193)
          hzp hz2 hdiv ⟨112, rfl⟩ (by norm_num) (by decide)
          (zmod_pow_eq_one_of_pm (by decide) (by decide))
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          ⟨2, by norm_num⟩
          (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
          (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    rw [← hfac2] at h193
    have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 193) (by decide) h193
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hqeq : 2 * z - 1 = q := by omega
    rw [hqeq] at hcomp
    rcases hcomp with h | h | h | h | h | h | h <;>
      rcases hqp.eq_one_or_self_of_dvd _ h with h1 | h2 <;> omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma not_q_dvd_two_pow_add_one {n q z : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (ha32 : padicValNat 2 n % 32 = 16) (ha48 : 48 ≤ padicValNat 2 n)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n → p < 41348 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (huniq : ∀ p, (19423 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p < 126943) → p = q)
    (hqp : q.Prime) (hq50 : 50000 < q) (hlink : q + 1 = 2 * z) (hz3 : z % 3 = 1) :
    ¬ (q ∣ 2 ^ padicValNat 2 n + 1) := by
  intro hdiv
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hzge : 40422 ≤ z := z_ge_40422 hzS h65 hzlt hprod hge
  have hq2 : q ≠ 2 := by omega
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hUP.2.ne'⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨t, ht1, ht2⟩ := exists_v2_lt_17 (by omega : 0 < q - 1) (by omega : q - 1 < 2 ^ 17)
  obtain ⟨hq32, ht5, hpow⟩ := mod32_and_dyadic_of_dvd_pow_add_one hqp hq2 hdiv ha32 ht1 ht2
  have hqeq : q = 2 * z - 1 := by omega
  subst hqeq
  rcases scan_q_dyadic z t hzge hzlt (by omega) ht5 ht1 ht2 hpow with hcases | hcomp
  · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1383) (ell := 3) (w := 461) (rf := 193)
        hqp hq2 hdiv ⟨691, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨1, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 193) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1389) (ell := 463) (w := 3) (rf := 29633)
        hqp hq2 hdiv ⟨694, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨1, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 29633) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 747) (ell := 3) (w := 83) (rf := 193)
        hqp hq2 hdiv ⟨373, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨2, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 193) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1683) (ell := 3) (w := 187) (rf := 193)
        hqp hq2 hdiv ⟨841, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨2, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 193) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1719) (ell := 191) (w := 9) (rf := 61121)
        hqp hq2 hdiv ⟨859, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨1, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 61121) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
    · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1869) (ell := 7) (w := 267) (rf := 449)
        hqp hq2 hdiv ⟨934, rfl⟩ (by norm_num) (by decide)
        (zmod_pow_eq_one_of_pm (by decide) (by decide))
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        ⟨1, by norm_num⟩
        (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
        (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
      rw [← hfac2] at hrf
      have hrn := dvd_n_of_dvd_factor hUP h2mem (by norm_num : Nat.Prime 449) (by decide) hrf
      exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
        (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · rcases hcomp with h | h | h | h | h | h <;>
      rcases hzp.eq_one_or_self_of_dvd _ h with h1 | h2 <;> omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private lemma not_z_dvd_65537_pow_add_one {n q z : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h65 : 65537 ∈ S) (hzlt : z < 63473)
    (h16 : 16 ∣ n.factorization 65537)
    (hprod : ∏ x ∈ S, (1 + 5 / (x : ℚ)) ≤ 5001 / 5000)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n → p < 41348 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 19423)
    (huniq : ∀ p, (19423 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p < 126943) → p = q)
    (hqp : q.Prime) (hq50 : 50000 < q) (hlink : q + 1 = 2 * z) (hz3 : z % 3 = 1) :
    ¬ (z ∣ 65537 ^ n.factorization 65537 + 1) := by
  intro hdiv
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hz2 : z ≠ 2 := ((hS z).mp hzS).2.1
  have hzge : 40422 ≤ z := z_ge_40422 hzS h65 hzlt hprod hge
  have h65p : Nat.Prime 65537 := by norm_num
  have h65dvd : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by norm_num)) ((hS 65537).mp h65).2.2
  have h65mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h65p, h65dvd, hUP.2.ne'⟩
  obtain ⟨t, ht1, ht2⟩ := exists_v2_lt_16 (by omega : 0 < z - 1) (by omega : z - 1 < 2 ^ 16)
  obtain ⟨hz32, ht5, hnot1⟩ := mod32_and_not_one_of_16_dvd hzp hz2 hdiv h16 ht1 ht2
  have : Fact z.Prime := ⟨hzp⟩
  have : Fact q.Prime := ⟨hqp⟩
  have h65_ne0 : ((65537 : ℕ) : ZMod z) ≠ 0 := by
    intro h
    have hd : z ∣ 65537 := (ZMod.natCast_eq_zero_iff 65537 z).mp h
    have := (Nat.prime_dvd_prime_iff_eq hzp h65p).mp hd
    omega
  have hferm_z : ((65537 : ℕ) : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h65_ne0
  have h2_ne0 : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd
    omega
  have hferm_q : ((2 : ℕ) : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hqeq : q = 2 * z - 1 := by omega
  subst hqeq
  have hq2eq : 2 * z - 1 - 1 = 2 * z - 2 := by omega
  rw [hq2eq] at hferm_q
  have hcases := scan_z_65537 z t hzge hzlt (by omega) ht5 ht1 ht2 hferm_z hferm_q hnot1
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrf := forced_prime_of_cert_0 (r := 5) (u := 645) (rf := 1409)
      hzp hz2 hdiv ⟨322, rfl⟩
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 1409) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1323) (ell := 3) (w := 49) (rf := 193)
      hzp hz2 hdiv ⟨661, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨3, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 7) (u := 171) (ell := 19) (w := 9) (rf := 136193)
      hzp hz2 hdiv ⟨85, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have h136p : Nat.Prime 136193 := by norm_num
    have h136n := dvd_n_of_dvd_factor hUP h65mem h136p (by omega) hrf
    have h136_not_sq : ¬ (136193 ^ 2 ∣ n) := by
      intro hsq
      have h136S : 136193 ∈ S := (hS 136193).mpr ⟨h136p, by omega, hsq⟩
      exact third_S_gt_136193_of_43777 hzS h65 h136S hprod
    have h136mem : 136193 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h136p, h136n, hUP.2.ne'⟩
    have h136fac : n.factorization 136193 = 1 := by
      have hge1 : 1 ≤ n.factorization 136193 :=
        (h136p.pow_dvd_iff_le_factorization hUP.2.ne').mp (by simpa using h136n)
      have hlt2 : ¬ (2 ≤ n.factorization 136193) := fun h =>
        h136_not_sq ((h136p.pow_dvd_iff_le_factorization hUP.2.ne').mpr h)
      omega
    have h22699_div : 22699 ∣ 136193 ^ n.factorization 136193 + 1 := by
      rw [h136fac]; norm_num
    have h22699n := dvd_n_of_dvd_factor hUP h136mem (by norm_num : Nat.Prime 22699) (by decide) h22699_div
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) h22699n (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1389) (ell := 463) (w := 3) (rf := 29633)
      hzp hz2 hdiv ⟨694, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 29633) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1473) (ell := 3) (w := 491) (rf := 193)
      hzp hz2 hdiv ⟨736, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1599) (ell := 3) (w := 533) (rf := 193)
      hzp hz2 hdiv ⟨799, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_0 (r := 6) (u := 417) (rf := 641)
      hzp hz2 hdiv ⟨208, rfl⟩
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 641) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_0 (r := 5) (u := 837) (rf := 1409)
      hzp hz2 hdiv ⟨418, rfl⟩
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 1409) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 7) (u := 225) (ell := 5) (w := 9) (rf := 61441)
      hzp hz2 hdiv ⟨112, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨2, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 61441) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1863) (ell := 3) (w := 23) (rf := 193)
      hzp hz2 hdiv ⟨931, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨4, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_2 (r := 4) (u := 1869) (ell1 := 7) (w1 := 267)
      (ell2 := 89) (w2 := 21) (rf := 19937)
      hzp hz2 hdiv ⟨934, rfl⟩ (by norm_num) (by decide)
      (by norm_num) (by decide) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 19937) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_0 (r := 6) (u := 471) (rf := 641)
      hzp hz2 hdiv ⟨235, rfl⟩
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 641) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1905) (ell := 3) (w := 635) (rf := 193)
      hzp hz2 hdiv ⟨952, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)
  · have hrf := forced_prime_of_cert_1 (r := 4) (u := 1929) (ell := 3) (w := 643) (rf := 193)
      hzp hz2 hdiv ⟨964, rfl⟩ (by norm_num) (by decide)
      (zmod_pow_eq_one_of_pm (by decide) (by decide))
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      ⟨1, by norm_num⟩
      (zmod_pow_ne_one_of_pm (by decide) (by decide) (by decide))
      (zmod_pow_add_one_eq_zero_of_pm (by decide) (by decide) (by decide))
    have hrn := dvd_n_of_dvd_factor hUP h65mem (by norm_num : Nat.Prime 193) (by decide) hrf
    exact no_forbidden_prime_dvd_n hS hzS h65 hzlt hprod hge hsmall huniq
      (by norm_num) hrn (by decide) (by intro h; linarith) (by intro h; linarith) (by decide) (by decide)

private lemma exists_second_supplier_of_z {n q z : ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hzp : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n)
    (hqp : q.Prime) (hqn : q ∣ n) (hqnsq : ¬ q ^ 2 ∣ n) (hlink : q + 1 = 2 * z) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have htotal : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hUP.2.ne'⟩
  have hqfac : n.factorization q = 1 := by
    have h1 : 1 ≤ n.factorization q :=
      (hqp.pow_dvd_iff_le_factorization hUP.2.ne').mp (by simpa using hqn)
    have h2 : ¬ (2 ≤ n.factorization q) := fun h =>
      hqnsq ((hqp.pow_dvd_iff_le_factorization hUP.2.ne').mpr h)
    omega
  have hsplit : (1 + q ^ n.factorization q) *
      ∏ x ∈ n.primeFactors.erase q, (1 + x ^ n.factorization x) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun x => 1 + x ^ n.factorization x) hqmem, htotal]
  have hqterm : 1 + q ^ n.factorization q = 2 * z := by rw [hqfac, pow_one]; omega
  rw [hqterm] at hsplit
  have hz2_dvd : z * z ∣ 2 * n := dvd_trans (by simpa [sq] using hzsq) (dvd_mul_left n 2)
  rw [← hsplit] at hz2_dvd
  have hzdvd_prod : z ∣ 2 * ∏ x ∈ n.primeFactors.erase q, (1 + x ^ n.factorization x) := by
    have : z * z ∣ z * (2 * ∏ x ∈ n.primeFactors.erase q, (1 + x ^ n.factorization x)) := by
      simpa [mul_assoc, mul_left_comm] using hz2_dvd
    exact (Nat.mul_dvd_mul_iff_left hzp.pos).mp this
  have hzdvd_erase : z ∣ ∏ x ∈ n.primeFactors.erase q, (1 + x ^ n.factorization x) := by
    rcases hzp.dvd_mul.mp hzdvd_prod with h2 | hprod
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp h2) hz2
    · exact hprod
  obtain ⟨p, hp_mem, hp_dvd⟩ :=
    Prime.exists_mem_finset_dvd hzp.prime hzdvd_erase
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_mem).1
  have hp_pf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_mem).2
  have hp_ne_z : p ≠ z := by
    rintro rfl
    have hpos : 1 ≤ n.factorization p :=
      (hzp.pow_dvd_iff_le_factorization hUP.2.ne').mp (by simpa using (Nat.dvd_of_mem_primeFactors hp_pf))
    have hpow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hp_dvd
    exact hzp.not_dvd_one h1
  exact ⟨p, hp_pf, hp_ne_q, hp_ne_z, hp_dvd⟩

def H1 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    padicValNat 2 n % 32 = 16 → 48 ≤ padicValNat 2 n →
    65537 ∣ 2 ^ padicValNat 2 n + 1 → 65537 ∈ S → 16 ∣ n.factorization 65537 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → 40422 ≤ (z : ℕ) → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 →
      ¬ ((z : ℕ) ∣ 2 ^ padicValNat 2 n + 1) →
      ¬ (q ∣ 2 ^ padicValNat 2 n + 1) →
      ¬ ((z : ℕ) ∣ 65537 ^ n.factorization 65537 + 1) →
      (∃ p : ℕ, 126943 < p ∧ p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ (z : ℕ) ∣ p + 1) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    padicValNat 2 n % 32 = 16 → 48 ≤ padicValNat 2 n →
    65537 ∣ 2 ^ padicValNat 2 n + 1 → 65537 ∈ S → 16 ∣ n.factorization 65537 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → 40422 ≤ (z : ℕ) → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 →
      ¬ ((z : ℕ) ∣ 2 ^ padicValNat 2 n + 1) →
      ¬ (q ∣ 2 ^ padicValNat 2 n + 1) →
      ¬ ((z : ℕ) ∣ 65537 ^ n.factorization 65537 + 1) →
      (∃ p ∈ S, p ≠ (z : ℕ) ∧ p ≠ 65537 ∧ 111260 < p ∧ (z : ℕ) ∣ 1 + p ^ n.factorization p) →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 z
  obtain ⟨A1, hA1⟩ := h1 z
  obtain ⟨A2, hA2⟩ := h2 z
  refine ⟨max A1 A2, ?_⟩
  intro n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN ha32 ha48 h65div h65S h65even
    h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
    window q hwin hq50 huniq hzS hlink hz3 hq12
  have hzge : 40422 ≤ (z : ℕ) := z_ge_40422 hzS h65S z.isLt hSprod5 hS25000
  have h16 : 16 ∣ n.factorization 65537 :=
    sixteen_dvd_v65537 hUP hS hzS h65S z.isLt h65even hSprod5 hS25000 hsmall huniq hq50
  have hnz2 : ¬ ((z : ℕ) ∣ 2 ^ padicValNat 2 n + 1) :=
    not_z_dvd_two_pow_add_one hUP hS hzS h65S z.isLt ha32 ha48 hSprod5 hS25000 hsmall huniq
      hwin.2.1 hq50 hlink hz3
  have hnq2 : ¬ (q ∣ 2 ^ padicValNat 2 n + 1) :=
    not_q_dvd_two_pow_add_one hUP hS hzS h65S z.isLt ha32 ha48 hSprod5 hS25000 hsmall huniq
      hwin.2.1 hq50 hlink hz3
  have hnz65 : ¬ ((z : ℕ) ∣ 65537 ^ n.factorization 65537 + 1) :=
    not_z_dvd_65537_pow_add_one hUP hS hzS h65S z.isLt h16 hSprod5 hS25000 hsmall huniq
      hwin.2.1 hq50 hlink hz3
  have hzp : (z : ℕ).Prime := ((hS z).mp hzS).1
  have hz2 : (z : ℕ) ≠ 2 := ((hS z).mp hzS).2.1
  have hzsq : (z : ℕ) ^ 2 ∣ n := ((hS z).mp hzS).2.2
  obtain ⟨p, hp_pf, hpq, hpz, hpdiv⟩ :=
    exists_second_supplier_of_z hUP hzp hz2 hzsq hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hlink
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hpdiv
    exact hnz2 hpdiv
  have hp65 : p ≠ 65537 := by
    rintro rfl
    rw [Nat.add_comm] at hpdiv
    exact hnz65 hpdiv
  by_cases hpsq : p ^ 2 ∣ n
  · have hpS : p ∈ S := (hS p).mpr ⟨hpp, hp2, hpsq⟩
    have hp_gt : 111260 < p :=
      third_S_gt_111260 hzS h65S hpS z.isLt hpz hp65 hSprod5 hS25000
    have hle := hA2 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN ha32 ha48 h65div h65S h16
      h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
      q hwin hq50 huniq hzS hzge hlink hz3 hq12 hnz2 hnq2 hnz65
      ⟨p, hpS, hpz, hp65, hp_gt, hpdiv⟩
    exact le_trans hle (le_max_right A1 A2)
  · have hpfac : n.factorization p = 1 := by
      have h1' : 1 ≤ n.factorization p :=
        (hpp.pow_dvd_iff_le_factorization hUP.2.ne').mp (by simpa using hpn)
      have h2' : ¬ (2 ≤ n.factorization p) := fun h =>
        hpsq ((hpp.pow_dvd_iff_le_factorization hUP.2.ne').mpr h)
      linarith
    have hzdvd_p1 : (z : ℕ) ∣ p + 1 := by
      rw [hpfac, pow_one, Nat.add_comm] at hpdiv
      exact hpdiv
    have hpgt : 126943 < p := by
      by_contra hle
      push Not at hle
      by_cases hlt : p < 41348
      · have h := hsmall p hpp hpn hpsq hlt
        have hp_ge : (z : ℕ) ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hzdvd_p1
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
      · have hpne : p ≠ 126943 := by
          rintro rfl
          have hd : (z : ℕ) ∣ 2 ^ 5 * 3967 := hzdvd_p1
          rcases hzp.dvd_mul.mp hd with h2 | h3967
          · have := hzp.dvd_of_dvd_pow h2
            have := (Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp this
            linarith
          · have := (Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 3967)).mp h3967
            linarith
        have hwinp : window p := ⟨by linarith, hpp, hpn, hpsq, lt_of_le_of_ne hle hpne⟩
        exact hpq (huniq p hwinp)
    have hle := hA1 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN ha32 ha48 h65div h65S h16
      h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
      q hwin hq50 huniq hzS hzge hlink hz3 hq12 hnz2 hnq2 hnz65
      ⟨p, hpgt, hpp, hpn, hpsq, hzdvd_p1⟩
    exact le_trans hle (le_max_left A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2_H2_R1
