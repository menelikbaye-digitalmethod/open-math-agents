import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2
-- Credit: @mfmiami
-- uses note #227017

/-!
# 4-Way Seed-Prime & Multiplicative-Order Split for `Erdos1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2`

Splits the 4-way disjunction on the seed prime `z ∈ S` dividing `2^a + 1` while deriving
exact multiplicative-order constraints on `a = padicValNat 2 n`:
- `H1`: `z = 13313 ∧ 39937 ∈ S`, proving `orderOf (2 : ZMod 13313) = 6656` hence `a % 512 = 256 ∧ 13 ∣ a`;
- `H2`: `z = 17921 ∧ 10753 ∈ S`, proving `orderOf (2 : ZMod 17921) = 8960` hence `a % 256 = 128 ∧ 35 ∣ a`;
- `H3`: `z = 19457 ∧ 136193 ∈ S`, proving `orderOf (2 : ZMod 19457) = 4864` hence `a % 256 = 128 ∧ 19 ∣ a`;
- `H4`: `25000 ≤ z < 1100220`, proving `7 ≤ padicValNat 2 a ∧ padicValNat 2 a ≤ 19`,
  `¬ 1048576 ∣ a`, and `2 ^ (padicValNat 2 a + 1) ∣ z - 1`.
-/

namespace Erdos1052R3H2R1Helpers

lemma neg_one_of_dvd {z a : ℕ} (hd : z ∣ 2 ^ a + 1) : (2 : ZMod z) ^ a = -1 := by
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma neg_one_ne_one {z : ℕ} (hz : 2 < z) : (-1 : ZMod z) ≠ 1 := by
  intro h
  have e2 : (2 : ZMod z) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast e2
  have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 z).mp h2)
  omega

lemma two_pow_padic_dvd_sub_one {z a : ℕ} (hzp : z.Prime) (hz2 : 2 < z)
    (hd : z ∣ 2 ^ a + 1) : 2 ^ (padicValNat 2 a + 1) ∣ z - 1 := by
  have : Fact z.Prime := ⟨hzp⟩
  let k := padicValNat 2 a
  have hkdvd : 2 ^ k ∣ a := pow_padicValNat_dvd
  obtain ⟨m, hm⟩ := hkdvd
  have hpow : ((2 : ZMod z) ^ m) ^ (2 ^ k) = -1 := by
    rw [← pow_mul, mul_comm, ← hm]
    exact neg_one_of_dvd hd
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := k)
      (by rw [hpow]; exact neg_one_ne_one hz2)
      (by rw [pow_succ, pow_mul, hpow]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by positivity)] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  have hfermat : ((2 : ZMod z) ^ m) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hfermat

lemma orderOf_two_13313 : orderOf (2 : ZMod 13313) = 6656 := by
  have h16 : (2 : ZMod 13313) ^ 16 = 12284 := by decide
  have h32 : (2 : ZMod 13313) ^ 32 = 7114 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (2 : ZMod 13313) ^ 64 = 6283 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (2 : ZMod 13313) ^ 128 = 3044 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  have h256 : (2 : ZMod 13313) ^ 256 = 88 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
  have h512 : (2 : ZMod 13313) ^ 512 = 7744 := by
    rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul, h256]; decide
  have h3328 : (2 : ZMod 13313) ^ 3328 = 13312 := by
    rw [show (3328 : ℕ) = 256 * 13 by rfl, pow_mul, h256]; decide
  have hpow : (2 : ZMod 13313) ^ 6656 = 1 := by
    rw [show (6656 : ℕ) = 3328 * 2 by rfl, pow_mul, h3328]; decide
  have hdvd : orderOf (2 : ZMod 13313) ∣ 6656 := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨q, hq⟩ := hdvd
  have hne2 : ¬ 2 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 13313) ∣ 3328 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 13313) ^ 3328 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h3328] at h2
    exact (by decide : (13312 : ZMod 13313) ≠ 1) h2
  have hne13 : ¬ 13 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 13313) ∣ 512 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 13313) ^ 512 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h512] at h2
    exact (by decide : (7744 : ZMod 13313) ≠ 1) h2
  have hcop2 : Nat.Coprime q 512 :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 9
  have hcop13 : Nat.Coprime q 13 :=
    ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr hne13).symm
  have hcop : Nat.Coprime q 6656 := hcop2.mul_right hcop13
  have hq1 : q = 1 := by
    have hg := hcop.gcd_eq_one
    rw [Nat.gcd_eq_left ⟨orderOf (2 : ZMod 13313), by linarith⟩] at hg
    exact hg
  rw [hq1, mul_one] at hq
  exact hq.symm

lemma orderOf_two_17921 : orderOf (2 : ZMod 17921) = 8960 := by
  have h16 : (2 : ZMod 17921) ^ 16 = 11773 := by decide
  have h32 : (2 : ZMod 17921) ^ 32 = 2515 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (2 : ZMod 17921) ^ 64 = 17033 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (2 : ZMod 17921) ^ 128 = 20 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  have h256 : (2 : ZMod 17921) ^ 256 = 400 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
  have h1280 : (2 : ZMod 17921) ^ 1280 = 8115 := by
    rw [show (1280 : ℕ) = 256 * 5 by rfl, pow_mul, h256]; decide
  have h1792 : (2 : ZMod 17921) ^ 1792 = 5629 := by
    rw [show (1792 : ℕ) = 256 * 7 by rfl, pow_mul, h256]; decide
  have h640 : (2 : ZMod 17921) ^ 640 = 10062 := by
    rw [show (640 : ℕ) = 128 * 5 by rfl, pow_mul, h128]; decide
  have h4480 : (2 : ZMod 17921) ^ 4480 = 17920 := by
    rw [show (4480 : ℕ) = 640 * 7 by rfl, pow_mul, h640]; decide
  have hpow : (2 : ZMod 17921) ^ 8960 = 1 := by
    rw [show (8960 : ℕ) = 4480 * 2 by rfl, pow_mul, h4480]; decide
  have hdvd : orderOf (2 : ZMod 17921) ∣ 8960 := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨q, hq⟩ := hdvd
  have hne2 : ¬ 2 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 17921) ∣ 4480 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 17921) ^ 4480 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h4480] at h2
    exact (by decide : (17920 : ZMod 17921) ≠ 1) h2
  have hne5 : ¬ 5 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 17921) ∣ 1792 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 17921) ^ 1792 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h1792] at h2
    exact (by decide : (5629 : ZMod 17921) ≠ 1) h2
  have hne7 : ¬ 7 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 17921) ∣ 1280 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 17921) ^ 1280 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h1280] at h2
    exact (by decide : (8115 : ZMod 17921) ≠ 1) h2
  have hcop2 : Nat.Coprime q 256 :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 8
  have hcop5 : Nat.Coprime q 5 :=
    ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr hne5).symm
  have hcop7 : Nat.Coprime q 7 :=
    ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr hne7).symm
  have hcop : Nat.Coprime q 8960 := (hcop2.mul_right hcop5).mul_right hcop7
  have hq1 : q = 1 := by
    have hg := hcop.gcd_eq_one
    rw [Nat.gcd_eq_left ⟨orderOf (2 : ZMod 17921), by linarith⟩] at hg
    exact hg
  rw [hq1, mul_one] at hq
  exact hq.symm

lemma orderOf_two_19457 : orderOf (2 : ZMod 19457) = 4864 := by
  have h16 : (2 : ZMod 19457) ^ 16 = 7165 := by decide
  have h32 : (2 : ZMod 19457) ^ 32 = 9659 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (2 : ZMod 19457) ^ 64 = 19423 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (2 : ZMod 19457) ^ 128 = 1156 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  have h256 : (2 : ZMod 19457) ^ 256 = 13260 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
  have h2432 : (2 : ZMod 19457) ^ 2432 = 19456 := by
    rw [show (2432 : ℕ) = 128 * 19 by rfl, pow_mul, h128]; decide
  have hpow : (2 : ZMod 19457) ^ 4864 = 1 := by
    rw [show (4864 : ℕ) = 2432 * 2 by rfl, pow_mul, h2432]; decide
  have hdvd : orderOf (2 : ZMod 19457) ∣ 4864 := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨q, hq⟩ := hdvd
  have hne2 : ¬ 2 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 19457) ∣ 2432 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 19457) ^ 2432 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h2432] at h2
    exact (by decide : (19456 : ZMod 19457) ≠ 1) h2
  have hne19 : ¬ 19 ∣ q := by
    rintro ⟨r, rfl⟩
    have h1 : orderOf (2 : ZMod 19457) ∣ 256 := ⟨r, by linarith⟩
    have h2 : (2 : ZMod 19457) ^ 256 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
    rw [h256] at h2
    exact (by decide : (13260 : ZMod 19457) ≠ 1) h2
  have hcop2 : Nat.Coprime q 256 :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 8
  have hcop19 : Nat.Coprime q 19 :=
    ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr hne19).symm
  have hcop : Nat.Coprime q 4864 := hcop2.mul_right hcop19
  have hq1 : q = 1 := by
    have hg := hcop.gcd_eq_one
    rw [Nat.gcd_eq_left ⟨orderOf (2 : ZMod 19457), by linarith⟩] at hg
    exact hg
  rw [hq1, mul_one] at hq
  exact hq.symm

lemma exact_div_of_order {z o a : ℕ} (hz : 2 < z) (ho : orderOf (2 : ZMod z) = o)
    (hd : z ∣ 2 ^ a + 1) : o ∣ 2 * a ∧ ¬ o ∣ a := by
  have hneg : (2 : ZMod z) ^ a = -1 := neg_one_of_dvd hd
  have h2a : (2 : ZMod z) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  refine ⟨ho ▸ orderOf_dvd_of_pow_eq_one h2a, fun hda => ?_⟩
  have ha1 : (2 : ZMod z) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ hda)
  exact neg_one_ne_one hz (hneg.symm.trans ha1)

lemma padic_bounds_of_seed {z a c : ℕ} (hzp : z.Prime) (hz25k : 25000 ≤ z)
    (hzmax : z < 25005 * c) (hc44 : c ≤ 44) (ha48 : 48 ≤ a) (ha128 : 128 ∣ a)
    (hzd : z ∣ 2 ^ a + 1) :
    7 ≤ padicValNat 2 a ∧ padicValNat 2 a ≤ 19 ∧ ¬ 1048576 ∣ a ∧
      2 ^ (padicValNat 2 a + 1) ∣ z - 1 := by
  have ha0 : a ≠ 0 := by omega
  have hdiv_sub := two_pow_padic_dvd_sub_one hzp (by omega) hzd
  have hle_sub : 2 ^ (padicValNat 2 a + 1) ≤ z - 1 := Nat.le_of_dvd (by omega) hdiv_sub
  have hzlt : z < 1100220 := by omega
  have hk7 : 7 ≤ padicValNat 2 a := by
    have h7eq : (2 : ℕ) ^ 7 = 128 := by norm_num
    exact (padicValNat_dvd_iff_le ha0).mp (h7eq.symm ▸ ha128)
  have hk19 : padicValNat 2 a ≤ 19 := by
    by_contra hgt
    have h20 : 21 ≤ padicValNat 2 a + 1 := by omega
    have hpow : 2 ^ 21 ≤ 2 ^ (padicValNat 2 a + 1) := Nat.pow_le_pow_right (by decide) h20
    have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    omega
  have hnot20 : ¬ 1048576 ∣ a := by
    intro hd20
    have h20eq : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have h20le : 20 ≤ padicValNat 2 a := (padicValNat_dvd_iff_le ha0).mp (h20eq.symm ▸ hd20)
    omega
  exact ⟨hk7, hk19, hnot20, hdiv_sub⟩

lemma congr_13313 {a : ℕ} (hzd : 13313 ∣ 2 ^ a + 1) : a % 512 = 256 ∧ 13 ∣ a := by
  obtain ⟨hd2a, hnda⟩ := exact_div_of_order (by decide) orderOf_two_13313 hzd
  exact ⟨by omega, by omega⟩

lemma congr_17921 {a : ℕ} (hzd : 17921 ∣ 2 ^ a + 1) : a % 256 = 128 ∧ 35 ∣ a := by
  obtain ⟨hd2a, hnda⟩ := exact_div_of_order (by decide) orderOf_two_17921 hzd
  exact ⟨by omega, by omega⟩

lemma congr_19457 {a : ℕ} (hzd : 19457 ∣ 2 ^ a + 1) : a % 256 = 128 ∧ 19 ∣ a := by
  obtain ⟨hd2a, hnda⟩ := exact_div_of_order (by decide) orderOf_two_19457 hzd
  exact ⟨by omega, by omega⟩

end Erdos1052R3H2R1Helpers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    13313 ∈ S → 39937 ∈ S → 13313 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 13313) →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    17921 ∈ S → 10753 ∈ S → 17921 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 17921) →
    padicValNat 2 n % 256 = 128 → 35 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    19457 ∈ S → 136193 ∈ S → 19457 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 19457) →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    25000 ≤ z → z < 25005 * S.card →
    7 ≤ padicValNat 2 (padicValNat 2 n) → padicValNat 2 (padicValNat 2 n) ≤ 19 →
    ¬ 1048576 ∣ padicValNat 2 n →
    2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ z - 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3.H2 := by
  intro f1 f2 f3 f4
  obtain ⟨A1, hA1⟩ := f1
  obtain ⟨A2, hA2⟩ := f2
  obtain ⟨A3, hA3⟩ := f3
  obtain ⟨A4, hA4⟩ := f4
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hS128 hSprod h3 h5 h7 h19 h31 h223 h607 hN hq2100
    ha48 ha128 h5001 hS3 hS44 z hzS hzd hz768 hzev hz2100 hzmax hdisj
  rcases hdisj with hz25k | ⟨rfl, h39937⟩ | ⟨rfl, h10753⟩ | ⟨rfl, h136193⟩
  · have hzp : z.Prime := ((hS z).mp hzS).1
    obtain ⟨hk7, hk19, hnot20, hdiv_sub⟩ :=
      Erdos1052R3H2R1Helpers.padic_bounds_of_seed hzp hz25k hzmax hS44 ha48 ha128 hzd
    exact (hA4 n hn hnsf S hS hS128 hSprod h3 h5 h7 h19 h31 h223 h607 hN hq2100
      ha48 ha128 h5001 hS3 hS44 z hzS hzd hz768 hzev hz25k hzmax hk7 hk19 hnot20 hdiv_sub).trans
      ((le_max_right A3 A4).trans (le_max_right _ _))
  · obtain ⟨h512, h13⟩ := Erdos1052R3H2R1Helpers.congr_13313 hzd
    exact (hA1 n hn hnsf S hS hS128 hSprod h3 h5 h7 h19 h31 h223 h607 hN hq2100
      ha48 ha128 h5001 hS3 hS44 hzS h39937 hzd hzev h512 h13).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))
  · obtain ⟨h256, h35⟩ := Erdos1052R3H2R1Helpers.congr_17921 hzd
    exact (hA2 n hn hnsf S hS hS128 hSprod h3 h5 h7 h19 h31 h223 h607 hN hq2100
      ha48 ha128 h5001 hS3 hS44 hzS h10753 hzd hzev h256 h35).trans
      ((le_max_right A1 A2).trans (le_max_left _ _))
  · obtain ⟨h256, h19a⟩ := Erdos1052R3H2R1Helpers.congr_19457 hzd
    exact (hA3 n hn hnsf S hS hS128 hSprod h3 h5 h7 h19 h31 h223 h607 hN hq2100
      ha48 ha128 h5001 hS3 hS44 hzS h136193 hzd hzev h256 h19a).trans
      ((le_max_left A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1
