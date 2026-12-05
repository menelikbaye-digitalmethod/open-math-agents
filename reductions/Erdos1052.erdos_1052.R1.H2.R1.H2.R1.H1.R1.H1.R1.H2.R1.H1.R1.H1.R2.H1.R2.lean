import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Fermat factors and the repeated-prime kernel in the 126943-present branch

If the exponent of two is 16 modulo 32, 65537 must be a repeated prime.
The admissibility ceiling bounds the kernel cardinality by 121, or by 79
when 126943 is repeated as well. A modular sieve excludes eight odd
divisors of the binary exponent and two valuation classes at 65537.

If the exponent is divisible by 64, a prime congruent to two modulo
three in its exact Fermat block must be repeated. Otherwise both it
and the simple prime 5 contribute a factor of 3, which cannot be
repeated. The lower kernel product also bounds the smallest repeated
prime in terms of the kernel cardinality.

The binary valuation split and the initial 65537 boost adapt the
126943-absent argument in PR #51508 by cipherianable.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private lemma dvd_pow_add_one_of_odd_mul {b k : ℕ} (hk : Odd k) :
    b + 1 ∣ b ^ k + 1 := by
  have h := hk.nat_add_dvd_pow_add_pow b 1
  simpa using h

private lemma dvd_one_add_pow_of_mod {a p d e : ℕ} (hp : p ∣ a ^ d + 1) (hmod : e % (2 * d) = d) :
    p ∣ 1 + a ^ e := by
  have hdiv := Nat.div_add_mod e (2 * d)
  rw [hmod] at hdiv
  have hq : e = d * (2 * (e / (2 * d)) + 1) := by linarith
  rw [hq, pow_mul, add_comm]
  exact hp.trans (dvd_pow_add_one_of_odd_mul ⟨e / (2 * d), rfl⟩)

private lemma dvd_65537_of_mod32 {a : ℕ} (ha : a % 32 = 16) :
    65537 ∣ 1 + 2 ^ a := by
  have h : 65537 ∣ 2 ^ 16 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h ha

private lemma dvd_5_of_mod4 {e : ℕ} (he : e % 4 = 2) :
    5 ∣ 1 + 65537 ^ e := by
  have h : 5 ∣ 65537 ^ 2 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma dvd_17_of_mod8 {e : ℕ} (he : e % 8 = 4) :
    17 ∣ 1 + 65537 ^ e := by
  have h : 17 ∣ 65537 ^ 4 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma dvd_257_of_mod16 {e : ℕ} (he : e % 16 = 8) :
    257 ∣ 1 + 65537 ^ e := by
  have h : 257 ∣ 65537 ^ 8 + 1 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]
    norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma mod32_or_dvd64 {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) :
    a % 32 = 16 ∨ 64 ∣ a := by
  omega

private lemma ge80_of_ge64_mod32 {a : ℕ} (h64 : 64 ≤ a) (h32 : a % 32 = 16) : 80 ≤ a := by
  omega

private lemma dvd4_of_even_ne2 {e : ℕ} (he : Even e) (h2 : e % 4 ≠ 2) : 4 ∣ e := by
  obtain ⟨k, hk⟩ := he
  omega

private lemma mod8_of_dvd4_not8 {e : ℕ} (h4 : 4 ∣ e) (h8 : ¬ 8 ∣ e) : e % 8 = 4 := by
  omega

private lemma mod16_of_dvd8_not16 {e : ℕ} (h8 : 8 ∣ e) (h16 : ¬ 16 ∣ e) : e % 16 = 8 := by
  omega

private lemma fermat_decomp_of_dvd64 {a : ℕ} (h64 : 64 ∣ a) (ha : 64 ≤ a) :
    ∃ t : ℕ, 6 ≤ t ∧ (∃ u : ℕ, Odd u ∧ a = 2 ^ t * u) ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1 := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨t, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have ht6 : 6 ≤ t := by
    by_contra hlt
    push Not at hlt
    have hd : 2 ^ 6 ∣ 2 ^ t * u := by simpa [htu] using h64
    have hcop : Nat.Coprime (2 ^ 6) u := (Nat.coprime_two_left.mpr hu).pow_left 6
    have hd2 : 2 ^ 6 ∣ 2 ^ t := by
      rw [mul_comm] at hd
      exact hcop.dvd_of_dvd_mul_left hd
    have hle : 2 ^ 6 ≤ 2 ^ t := Nat.le_of_dvd (by positivity) hd2
    have : 6 ≤ t := (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
    omega
  refine ⟨t, ht6, ⟨u, hu, htu⟩, ?_⟩
  rw [htu, pow_mul]
  exact dvd_pow_add_one_of_odd_mul hu

private theorem sum_le_sum_local {s : Finset ℕ} {x y : ℕ → ℚ}
    (hle : ∀ z ∈ s, x z ≤ y z) : ∑ z ∈ s, x z ≤ ∑ z ∈ s, y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (hle a (Finset.mem_insert_self a t))
      (ih (fun z hz => hle z (Finset.mem_insert_of_mem hz)))

private theorem prod_mul_one_sub_sum_le_one {s : Finset ℕ} {x : ℕ → ℚ}
    (hx : ∀ z, 0 ≤ x z) :
    (∏ z ∈ s, (1 + x z)) * (1 - ∑ z ∈ s, x z) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let P : ℚ := ∏ z ∈ t, (1 + x z)
    let A : ℚ := ∑ z ∈ t, x z
    have hP : 0 ≤ P := Finset.prod_nonneg (fun z _ => by linarith [hx z])
    have hA : 0 ≤ A := by
      simpa [A] using sum_le_sum_local (s := t) (x := fun _ => 0) (y := x) (fun z _ => hx z)
    have hneg : 0 ≤ x a * (x a + A) := mul_nonneg (hx a) (add_nonneg (hx a) hA)
    have hstep : (1 + x a) * (1 - (x a + A)) ≤ 1 - A := by
      apply sub_nonneg.mp
      convert hneg using 1
      ring
    calc
      ((1 + x a) * P) * (1 - (x a + A)) = ((1 + x a) * (1 - (x a + A))) * P := by ring
      _ ≤ (1 - A) * P := mul_le_mul_of_nonneg_right hstep hP
      _ = P * (1 - A) := mul_comm ..
      _ ≤ 1 := ih

/-- The lower abundance bound forces a lower bound on the reciprocal sum. -/
theorem sum_five_div_gt (S : Finset ℕ)
    (hlower : 1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    (1 : ℚ) / 1000001 < ∑ z ∈ S, (5 / (z : ℚ)) := by
  let x (z : ℕ) : ℚ := 5 / (z : ℚ)
  have hx (z : ℕ) : 0 ≤ x z := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  let P : ℚ := ∏ z ∈ S, (1 + x z)
  let A : ℚ := ∑ z ∈ S, x z
  change 1000001 / 1000000 < P at hlower
  change 1 / 1000001 < A
  have hP : 0 ≤ P := by linarith
  have hprod : P * (1 - A) ≤ 1 := prod_mul_one_sub_sum_le_one hx
  by_contra! hA
  have hle : (1000000 : ℚ) / 1000001 ≤ 1 - A := by linarith
  have hmid := mul_le_mul_of_nonneg_left hle hP
  have hlt := mul_lt_mul_of_pos_right hlower (by norm_num : (0 : ℚ) < 1000000 / 1000001)
  norm_num at hlt
  linarith

/-- An explicit upper bound for the least repeated odd prime, with a variable cardinality cap. -/
theorem exists_lt_of_card_le (S : Finset ℕ) {k : ℕ} (hk : 0 < k)
    (hcard : S.card ≤ k)
    (hlower : 1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z < 5000005 * k := by
  by_contra! hlarge
  let M : ℚ := 5000005 * (k : ℚ)
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hM : 0 < M := by dsimp [M]; linarith
  have hle : ∑ z ∈ S, (5 / (z : ℚ)) ≤ ∑ _z ∈ S, (5 / M) := by
    apply sum_le_sum_local
    intro z hz
    apply div_le_div_of_nonneg_left (by norm_num) hM
    dsimp [M]
    exact_mod_cast hlarge z hz
  have hcardq : (S.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hcard
  have hsum : ∑ _z ∈ S, (5 / M) ≤ (k : ℚ) * (5 / M) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardq (div_nonneg (by norm_num) hM.le)
  have heq : (k : ℚ) * (5 / M) = 1 / 1000001 := by
    rw [← mul_div_assoc, div_eq_iff hM.ne']
    dsimp [M]
    ring
  exact (not_lt_of_ge ((hle.trans hsum).trans_eq heq)) (sum_five_div_gt S hlower)

private theorem one_le_adm_factor {k z : ℕ} (hgap : k + 3 ≤ z) :
    (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
  have hq : (k : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hgap
  have hpos : 0 < (z : ℚ) - 2 - (k : ℚ) := by linarith
  apply (le_div_iff₀ hpos).mpr
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  linarith

private theorem adm_subset_bound {S T : Finset ℕ} (hsub : T ⊆ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_) hupper
  · intro z hz
    exact zero_le_one.trans (one_le_adm_factor (hgap z (hsub hz)))
  · intro z hz _
    exact one_le_adm_factor (hgap z hz)

theorem adm_card_bound_of_mem {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  have h := adm_subset_bound (T := {p}) (Finset.singleton_subset_iff.mpr hp) hgap hupper
  rw [Finset.prod_singleton] at h
  have hq : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hgap p hp
  have hpos : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hclear := (div_le_iff₀ hpos).mp h
  have hlinear : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (p : ℚ) := by linarith
  exact_mod_cast hlinear

theorem card_le_121_of_mem_65537 {S : Finset ℕ} (hp : 65537 ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 121 := by
  have := adm_card_bound_of_mem hp hgap hupper
  omega

theorem card_le_238_of_mem_126943 {S : Finset ℕ} (hp : 126943 ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 238 := by
  have := adm_card_bound_of_mem hp hgap hupper
  omega

theorem card_le_79_of_mem_both {S : Finset ℕ} (hp : 65537 ∈ S) (hq : 126943 ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 79 := by
  classical
  let T : Finset ℕ := {65537, 126943}
  have hsub : T ⊆ S := by
    intro z hz
    simp [T] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hpair := adm_subset_bound hsub hgap hupper
  dsimp [T] at hpair
  rw [Finset.prod_pair (by norm_num : (65537 : ℕ) ≠ 126943)] at hpair
  by_contra! hcard
  have hcardq : (80 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hpbound : (S.card : ℚ) + 3 ≤ 65537 := by exact_mod_cast hgap 65537 hp
  have hqbound : (S.card : ℚ) + 3 ≤ 126943 := by exact_mod_cast hgap 126943 hq
  have hpcomp : (65538 : ℚ) / 65455 ≤ (65537 + 1) / (65537 - 2 - (S.card : ℚ)) := by
    rw [show (65537 : ℚ) + 1 = 65538 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  have hqcomp : (126944 : ℚ) / 126861 ≤ (126943 + 1) / (126943 - 2 - (S.card : ℚ)) := by
    rw [show (126943 : ℚ) + 1 = 126944 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  have hmul := mul_le_mul hpcomp hqcomp (by norm_num : (0 : ℚ) ≤ 126944 / 126861)
    (le_trans (by norm_num : (0 : ℚ) ≤ 65538 / 65455) hpcomp)
  norm_num at hpair hmul
  have hcontr := hmul.trans hpair
  norm_num at hcontr

private theorem dvd_one_add_pow_of_residues {b p d e : ℕ}
    (hp : 1 < p) (hperiod : b ^ (2 * d) % p = 1) (hres : b ^ d % p = p - 1)
    (he : e % (2 * d) = d) : p ∣ 1 + b ^ e := by
  have hsplit : e = 2 * d * (e / (2 * d)) + d := by
    simpa [he] using (Nat.div_add_mod e (2 * d)).symm
  have hpow : (b ^ (2 * d)) ^ (e / (2 * d)) % p = 1 := by
    rw [Nat.pow_mod, hperiod, one_pow, Nat.mod_eq_of_lt hp]
  apply Nat.dvd_of_mod_eq_zero
  conv_lhs =>
    rw [hsplit, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, hpow, hres]
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
  have hpm : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  simp [h1, hpm, show 1 + (p - 1) = p by omega]

theorem dvd_1409_of_mod64 {e : ℕ} (he : e % 64 = 32) :
    1409 ∣ 1 + 65537 ^ e := by
  apply dvd_one_add_pow_of_residues (d := 32) (by norm_num) _ _ he
  · decide
  · decide

theorem dvd_641_of_mod128 {e : ℕ} (he : e % 128 = 64) :
    641 ∣ 1 + 65537 ^ e := by
  apply dvd_one_add_pow_of_residues (d := 64) (by norm_num) _ _ he
  · decide
  · decide

/-- A shift dividing twice the number excludes the corresponding class if its odd divisor is absent. -/
theorem exclude_65537_classes {e n : ℕ} (hshift : 1 + 65537 ^ e ∣ 2 * n)
    (h1409 : ¬ 1409 ∣ n) (h641 : ¬ 641 ∣ n) :
    e % 64 ≠ 32 ∧ e % 128 ≠ 64 := by
  constructor
  · intro he
    have h := (dvd_1409_of_mod64 he).trans hshift
    exact h1409 (by omega)
  · intro he
    have h := (dvd_641_of_mod128 he).trans hshift
    exact h641 (by omega)

private lemma odd_divisor_sieve {a n : ℕ} (ha : a % 32 = 16)
    (hd : 1 + 2 ^ a ∣ 2 * n)
    (hforbid : ∀ p : ℕ, p.Prime → p < 25000 →
      p ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) → ¬ p ∣ n) :
    ∀ r ∈ ({3, 7, 17, 31, 41, 43, 73, 83} : Finset ℕ), ¬ r ∣ a := by
  intro r hr hrad
  have rule {p : ℕ} (hp : p.Prime) (hpl : p < 25000)
      (hpn : p ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ))
      (hp2 : p ≠ 2) (hc : Nat.Coprime 16 r) (hf : p ∣ (2 ^ 16) ^ r + 1) : False := by
    have ha16 : 16 ∣ a := by omega
    obtain ⟨m, hm⟩ := hc.mul_dvd_of_dvd_of_dvd ha16 hrad
    have hmod : m % 2 = 1 := by
      by_contra! hne
      have hme : 2 ∣ m := by omega
      obtain ⟨k, hk⟩ := hme
      have h32 : 32 ∣ a := by
        refine ⟨r * k, ?_⟩
        rw [hm, hk]
        ring
      omega
    have hodd : Odd m := Nat.odd_iff.mpr hmod
    have hbase : p ∣ 1 + 2 ^ a := by
      rw [hm, pow_mul, pow_mul, add_comm]
      exact hf.trans (dvd_pow_add_one_of_odd_mul hodd)
    have hnot2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact hforbid p hp hpl hpn ((hp.dvd_mul.mp (hbase.trans hd)).resolve_left hnot2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rule (p := 193) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 449) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 5441) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 5953) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 7873) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 2753) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 4673) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact rule (p := 15937) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide)

private lemma exists_prime_mod3_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    by_cases hp3 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp3⟩
    obtain ⟨k, hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hk0
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hlt : k < m := by
      rw [hk]
      exact lt_mul_of_one_lt_left hkpos hp.one_lt
    have hmod := Nat.mul_mod p k 3
    rw [← hk, hm] at hmod
    have hprem : p % 3 = 0 ∨ p % 3 = 1 := by omega
    rcases hprem with hp0 | hp1
    · simp [hp0] at hmod
    · simp [hp1] at hmod
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hmod.symm
      exact ⟨q, hq, hqk.trans (hk ▸ dvd_mul_left _ _), hq3⟩

private lemma fermat_mod_three {t : ℕ} (ht : 6 ≤ t) :
    (2 ^ (2 ^ t) + 1 : ℕ) % 3 = 2 := by
  have he : 2 ∣ (2 ^ t : ℕ) := dvd_pow_self 2 (by omega)
  obtain ⟨u, hu⟩ := he
  have hpow : (2 ^ (2 ^ t) : ℕ) % 3 = 1 := by
    rw [hu, pow_mul, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, hpow]

private lemma fermat_not_five {t : ℕ} (ht : 6 ≤ t) :
    ¬ 5 ∣ (2 ^ (2 ^ t) + 1 : ℕ) := by
  have he : 4 ∣ (2 ^ t : ℕ) := by
    have hpow : (2 ^ t : ℕ) = 4 * 2 ^ (t - 2) := by
      conv_lhs => rw [show t = 2 + (t - 2) by omega, pow_add]
      norm_num
    exact ⟨2 ^ (t - 2), hpow⟩
  obtain ⟨u, hu⟩ := he
  have hpow : (2 ^ (2 ^ t) : ℕ) % 5 = 1 := by
    rw [hu, pow_mul, Nat.pow_mod]
    norm_num
  have hrem : (2 ^ (2 ^ t) + 1 : ℕ) % 5 = 2 := by
    rw [Nat.add_mod, hpow]
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  omega

private lemma fac_one_of_dvd_not_sq {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hpd : p ∣ n) (hpnsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpd
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    hpnsq ((Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr h)
  omega

private lemma pair_shifts_dvd {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  classical
  rw [← hprod]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rwa [Finset.prod_pair hne] at hd

private lemma repeated_fermat_supplier {n t a : ℕ} {S : Finset ℕ} (ht : 6 ≤ t)
    (hFt : 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1) (hd : 1 + 2 ^ a ∣ 2 * n)
    (hn0 : n ≠ 0) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    ∃ p ∈ S, p ∣ 2 ^ (2 ^ t) + 1 ∧ p % 3 = 2 := by
  obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3_two (fermat_mod_three ht)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he : 2 ∣ (2 ^ (2 ^ t) : ℕ) := dvd_pow_self 2 (by positivity)
    omega
  have hp5 : p ≠ 5 := fun h => fermat_not_five ht (h ▸ hpd)
  have h2n : p ∣ 2 * n := (hpd.trans hFt).trans (by simpa [Nat.add_comm] using hd)
  have hpn : p ∣ n := (hp.dvd_mul.mp h2n).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨p, ?_, hpd, hp3⟩
  by_contra hnotpS
  have hpsq : ¬ p ^ 2 ∣ n := fun h => hnotpS ((hS p).mpr ⟨hp, hp2, h⟩)
  have h5sq : ¬ 5 ^ 2 ∣ n := fun h =>
    absurd (hge 5 ((hS 5).mpr ⟨by norm_num, by norm_num, h⟩)) (by norm_num)
  have hf5 := fac_one_of_dvd_not_sq hn0 (by norm_num : Nat.Prime 5) h5 h5sq
  have hfp := fac_one_of_dvd_not_sq hn0 hp hpn hpsq
  have hp5prime : Nat.Prime 5 := by norm_num
  have hpair := pair_shifts_dvd (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    (Nat.mem_primeFactors.mpr ⟨hp5prime, h5, hn0⟩) hp5 hprod
  simp only [hfp, hf5, pow_one] at hpair
  have h3p : 3 ∣ 1 + p := by omega
  have h9n : 3 ^ 2 ∣ n := by
    have h9 : 3 ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul h3p (by norm_num : 3 ∣ 1 + 5)).trans hpair
    omega
  exact absurd (hge 3 ((hS 3).mpr ⟨by norm_num, by norm_num, h9n⟩)) (by norm_num)

set_option maxRecDepth 16000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hlo
  have hsqrt : Nat.sqrt 65537 < 257 := Nat.sqrt_lt.mpr (by decide)
  have htable : ∀ i : Fin 257, 2 ≤ i.val → ¬ i.val ∣ 65537 := by decide +kernel
  exact htable ⟨m, hlo.trans_lt hsqrt⟩ hm

private theorem whitelist_mem {p : ℕ}
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
      p = 8191 ∨ p = 16381) :
    p ∈ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

private theorem classify_65537_exponent {e : ℕ} (h16 : 16 ∣ e)
    (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) :
    e % 32 = 16 ∨ 128 ∣ e := by omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → 16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ r ∈ ({3, 7, 17, 31, 41, 43, 73, 83} : Finset ℕ), ¬ r ∣ padicValNat 2 n) →
    S.card ≤ 121 →
    (126943 ∈ S → S.card ≤ 79) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    (∃ t : ℕ, 6 ≤ t ∧ (∃ u : ℕ, Odd u ∧ padicValNat 2 n = 2 ^ t * u) ∧
      2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∃ p ∈ S, p ∣ 2 ^ (2 ^ t) + 1 ∧ p % 3 = 2) →
    (∃ q ∈ S, q < 5000005 * S.card) → (126943 ∈ S → S.card ≤ 238) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 hm64 hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hresS := hres S (Finset.Subset.refl S) hNS hadm2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr
    (by rw [hfac2]; exact (by decide : 1 ≤ 64).trans hm64)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hd_2a : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hSgap (z : ℕ) (hz : z ∈ S) : S.card + 3 ≤ z := (hadm1 z hz).2
  have hforbid (p : ℕ) (hp : p.Prime) (hpl : p < 25000)
      (hpn : p ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ)) : ¬ p ∣ n := by
    intro hpd
    have hp2 : p ≠ 2 := fun h => hpn (whitelist_mem (Or.inl h))
    have hpsq : ¬ p ^ 2 ∣ n := fun hsq =>
      (not_le_of_gt hpl) (hge p ((hS p).mpr ⟨hp, hp2, hsq⟩))
    exact hpn (whitelist_mem (hgap1 p hp hpd hpsq (lt_trans hpl (by decide))))
  rcases mod32_or_dvd64 h16 h64 with hmod32 | h64dvd
  · have hm80 : 80 ≤ padicValNat 2 n := ge80_of_ge64_mod32 hm64 hmod32
    have h65537_2n : 65537 ∣ 2 * n := (dvd_65537_of_mod32 hmod32).trans hd_2a
    have hc65537 : Nat.Coprime 65537 2 := by decide
    have h65537_n : 65537 ∣ n := hc65537.dvd_of_dvd_mul_left h65537_2n
    have hp65537 : Nat.Prime 65537 := prime_65537
    have h65537_sq : 65537 ^ 2 ∣ n := by
      by_contra hnsq
      have habs : 65537 ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) := by decide
      exact habs (whitelist_mem (hgap1 65537 hp65537 h65537_n hnsq (by decide)))
    have h65537_S : 65537 ∈ S := (hS 65537).mpr ⟨hp65537, by norm_num, h65537_sq⟩
    have heven : Even (n.factorization 65537) := hresS.2 65537 h65537_S (by norm_num)
    have h65537_mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp65537, h65537_n, hn0⟩
    have hp19 : Nat.Prime 19 := by norm_num
    have h19_mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp19, h19, hn0⟩
    have h19nsq : ¬ 19 ^ 2 ∣ n := fun hd =>
      absurd (hge 19 ((hS 19).mpr ⟨hp19, by decide, hd⟩)) (by decide)
    have h19_fac := fac_one_of_dvd_not_sq hn0 hp19 h19 h19nsq
    have hd_pair := pair_shifts_dvd h19_mem h65537_mem (by decide : (19 : ℕ) ≠ 65537) hprod
    have hd_65537 : 1 + 65537 ^ n.factorization 65537 ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h65537_mem
    have hnot5 : ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
      intro hd5
      have h5_19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [h19_fac]; norm_num
      have h25_2n : 5 ^ 2 ∣ 2 * n := by
        rw [sq]
        exact (mul_dvd_mul h5_19 hd5).trans hd_pair
      have hc25 : Nat.Coprime (5 ^ 2) 2 := by decide
      have h25_n : 5 ^ 2 ∣ n := hc25.dvd_of_dvd_mul_left h25_2n
      have h5S : 5 ∈ S := (hS 5).mpr ⟨by norm_num, by norm_num, h25_n⟩
      exact absurd (hge 5 h5S) (by norm_num)
    have h4e : 4 ∣ n.factorization 65537 :=
      dvd4_of_even_ne2 heven (fun h2e => hnot5 (dvd_5_of_mod4 h2e))
    have h8e : 8 ∣ n.factorization 65537 := by
      by_contra hnot8
      have h17_2n : 17 ∣ 2 * n :=
        (dvd_17_of_mod8 (mod8_of_dvd4_not8 h4e hnot8)).trans hd_65537
      have hc17 : Nat.Coprime 17 2 := by decide
      exact hforbid 17 (by norm_num) (by decide) (by decide)
        (hc17.dvd_of_dvd_mul_left h17_2n)
    have h16e : 16 ∣ n.factorization 65537 := by
      by_contra hnot16
      have h257_2n : 257 ∣ 2 * n :=
        (dvd_257_of_mod16 (mod16_of_dvd8_not16 h8e hnot16)).trans hd_65537
      have hc257 : Nat.Coprime 257 2 := by decide
      exact hforbid 257 (by norm_num) (by decide) (by decide)
        (hc257.dvd_of_dvd_mul_left h257_2n)
    have hclasses := exclude_65537_classes hd_65537
      (hforbid 1409 (by norm_num) (by norm_num) (by decide))
      (hforbid 641 (by norm_num) (by norm_num) (by decide))
    have he_cases := classify_65537_exponent h16e hclasses.1 hclasses.2
    exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h31 h223 h607 h3967 hm80
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 hmod32 h65537_S h16e he_cases
      (odd_divisor_sieve hmod32 hd_2a hforbid) (card_le_121_of_mem_65537 h65537_S hSgap hadm2)
      (fun hp => card_le_79_of_mem_both h65537_S hp hSgap hadm2)).trans (le_max_left _ _)
  · obtain ⟨t, ht, ht_odd, hFt⟩ := fermat_decomp_of_dvd64 h64dvd hm64
    have hSpos : 0 < S.card := by
      by_contra hcard
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard)
      norm_num [hSempty] at hy1M
    exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h64dvd h31 h223 h607 h3967 hm64
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1
      ⟨t, ht, ht_odd, hFt, repeated_fermat_supplier ht hFt hd_2a hn0 h5 hS hge hprod⟩
      (exists_lt_of_card_le S hSpos le_rfl hy1M)
      (fun hp => card_le_238_of_mem_126943 hp hSgap hadm2)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2
