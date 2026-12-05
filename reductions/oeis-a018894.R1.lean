import OMAStatements.S_oeis_a018894

/-!
Reduction of OEIS A018894 (Corneth's conjecture: every record t > 1 of sigma(k)/phi(k)
has a prime divisor p with t / p also a record) to the finite range t <= 300 and a
strengthened open tail t > 300 where t is divisible by 30 and its prime divisors form
an initial segment of primes (eliminating all non-multiples of 30 and a density-1 set
of integers directly in main).
-/
-- Credit: @gblacher2

open OMA.S_oeis_a018894

namespace OMA.R_oeis_a018894_R1

private lemma ratio_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  ring

private lemma ratio_pos {k : ℕ} (hk : 0 < k) : 0 < ratio k := by
  unfold ratio
  have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hk)
  have hsig : 0 < ArithmeticFunction.sigma 1 k := by
    rw [ArithmeticFunction.sigma_apply]
    exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1)
  have hphi : 0 < Nat.totient k := Nat.totient_pos.mpr hk
  exact div_pos (Nat.cast_pos.mpr hsig) (Nat.cast_pos.mpr hphi)

private lemma sigma_one_prime_pow (p a : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp

private lemma ratio_prime (p : ℕ) (hp : p.Prime) :
    ratio p = ((p + 1 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  unfold ratio
  have hs : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := sigma_one_prime_pow p 1 hp
    simpa [Finset.sum_range_succ, add_comm] using this
  rw [hs, Nat.totient_prime hp]

private lemma ratio_prime_pow_lt_mul {q p a : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (ha : 1 ≤ a) :
    ratio (p ^ a) < ratio q * ratio (p ^ (a - 1)) := by
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · simp only [pow_one, Nat.sub_self, pow_zero]
    have hr1 : ratio 1 = 1 := by unfold ratio; norm_num
    rw [hr1, mul_one, ratio_prime p hp, ratio_prime q hq]
    have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq.one_lt)
    have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)
    rw [div_lt_div_iff₀ hp1 hq1]
    have hq_ge : 1 ≤ q := le_of_lt hq.one_lt
    have hp_ge : 1 ≤ p := le_of_lt hp.one_lt
    have hq_sub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub hq_ge
    have hp_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp_ge
    have hqp_q : (q : ℚ) < (p : ℚ) := Nat.cast_lt.mpr hqp
    push_cast
    rw [hq_sub, hp_sub]
    nlinarith
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb : 1 ≤ b := by omega
    simp only [Nat.add_sub_cancel]
    have hS_eq : ArithmeticFunction.sigma 1 (p ^ (b + 1)) =
        p * ArithmeticFunction.sigma 1 (p ^ b) + 1 := by
      rw [sigma_one_prime_pow p (b + 1) hp, sigma_one_prime_pow p b hp]
      rw [Finset.sum_range_succ']
      simp [pow_succ', Finset.mul_sum]
    have hphi_eq : Nat.totient (p ^ (b + 1)) = p * Nat.totient (p ^ b) := by
      rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
      simp only [Nat.add_sub_cancel]
      have hsub : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
      ring
    have hS_pos : 1 ≤ ArithmeticFunction.sigma 1 (p ^ b) := by
      rw [sigma_one_prime_pow p b hp]
      have h0 : (0 : ℕ) ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
      simpa using Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) h0
    have hphi_pos : 0 < Nat.totient (p ^ b) := Nat.totient_pos.mpr (pow_pos hp.pos b)
    rw [ratio_prime q hq]
    unfold ratio
    rw [hS_eq, hphi_eq]
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hq1_pos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq.one_lt)
    have hphi_q : (0 : ℚ) < (Nat.totient (p ^ b) : ℚ) := Nat.cast_pos.mpr hphi_pos
    have hden1 : (0 : ℚ) < ((p * Nat.totient (p ^ b) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hp.pos hphi_pos)
    have hden2 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) * (Nat.totient (p ^ b) : ℚ) :=
      mul_pos hq1_pos hphi_q
    rw [div_mul_div_comm, div_lt_div_iff₀ hden1 hden2]
    have hq_ge : 1 ≤ q := le_of_lt hq.one_lt
    push_cast
    have hq_sub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub hq_ge
    rw [hq_sub]
    have hqp_q : (q : ℚ) < (p : ℚ) := Nat.cast_lt.mpr hqp
    have hS_q : (1 : ℚ) ≤ (ArithmeticFunction.sigma 1 (p ^ b) : ℚ) := Nat.one_le_cast.mpr hS_pos
    have hkey : ((p : ℚ) * (ArithmeticFunction.sigma 1 (p ^ b) : ℚ) + 1) * ((q : ℚ) - 1) <
        ((q : ℚ) + 1) * (ArithmeticFunction.sigma 1 (p ^ b) : ℚ) * (p : ℚ) := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hkey hphi_q
    linarith

lemma isRecord_prime_closed {t q p : ℕ} (ht : IsRecord t) (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hpt : p ∣ t) : q ∣ t := by
  by_contra hqt
  have ht0 : t ≠ 0 := by have := ht.1; omega
  set a := t.factorization p
  set m := t / p ^ a
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization ht0).mp hpt
  have htm : p ^ a * m = t := Nat.ordProj_mul_ordCompl_eq_self t p
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [this, mul_zero] at htm
    exact ht0 htm.symm
  have hcop_pm : Nat.Coprime p m := Nat.coprime_ordCompl hp ht0
  have hcop_pa_m : Nat.Coprime (p ^ a) m := hcop_pm.pow_left a
  have hcop_pa1_m : Nat.Coprime (p ^ (a - 1)) m := hcop_pm.pow_left (a - 1)
  have hqm : ¬ q ∣ m := fun h => hqt (by rw [← htm]; exact dvd_mul_of_dvd_right h _)
  have hcop_q_pa1m : Nat.Coprime q (p ^ (a - 1) * m) := by
    apply Nat.Coprime.mul_right
    · exact (hq.coprime_iff_not_dvd.mpr (fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).pow_right _
    · exact hq.coprime_iff_not_dvd.mpr hqm
  set j := q * (p ^ (a - 1) * m)
  have hj1 : 1 ≤ j := by
    have : 0 < j := Nat.mul_pos hq.pos (Nat.mul_pos (pow_pos hp.pos _) hm_pos)
    omega
  have hjt : j < t := by
    rw [← htm]
    have ha_eq : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    rw [ha_eq, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hqp (Nat.mul_pos (pow_pos hp.pos _) hm_pos)
  have hlt := ht.2 j hj1 hjt
  have hrj : ratio j = ratio q * ratio (p ^ (a - 1)) * ratio m := by
    dsimp only [j]
    rw [ratio_mul_of_coprime hcop_q_pa1m, ratio_mul_of_coprime hcop_pa1_m, mul_assoc]
  have hrt : ratio t = ratio (p ^ a) * ratio m := by
    rw [← htm, ratio_mul_of_coprime hcop_pa_m]
  have hgt : ratio t < ratio j := by
    rw [hrt, hrj]
    exact mul_lt_mul_of_pos_right (ratio_prime_pow_lt_mul hq hp hqp ha) (ratio_pos hm_pos)
  linarith

private lemma ratio_two_pow_lt_four (a : ℕ) : ratio (2 ^ a) < 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold ratio; norm_num
  · unfold ratio
    rw [sigma_one_prime_pow 2 a Nat.prime_two, Nat.totient_prime_pow Nat.prime_two ha]
    have hsum : ∑ i ∈ Finset.range (a + 1), 2 ^ i < 2 ^ (a + 1) := by
      clear ha
      induction a with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (n + 1)]
        omega
    have hphi_pos : (0 : ℚ) < ((2 ^ (a - 1) * (2 - 1) : ℕ) : ℚ) := by positivity
    rw [div_lt_iff₀ hphi_pos]
    have hpow : 2 ^ (a + 1) = 4 * (2 ^ (a - 1) * (2 - 1)) := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have hnat : ∑ i ∈ Finset.range (a + 1), 2 ^ i < 4 * (2 ^ (a - 1) * (2 - 1)) := by omega
    exact_mod_cast hnat

private lemma ratio_three_pow_lt (b : ℕ) : ratio (3 ^ b) < 9 / 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · unfold ratio; norm_num
  · unfold ratio
    rw [sigma_one_prime_pow 3 b Nat.prime_three, Nat.totient_prime_pow Nat.prime_three hb]
    have hsum : 2 * ∑ i ∈ Finset.range (b + 1), 3 ^ i < 3 ^ (b + 1) := by
      clear hb
      induction b with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ (3 : ℕ) (n + 1)]
        omega
    have hphi_pos : (0 : ℚ) < ((3 ^ (b - 1) * (3 - 1) : ℕ) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hphi_pos (by norm_num : (0 : ℚ) < 4)]
    have hpow : 2 * 3 ^ (b + 1) = 9 * (3 ^ (b - 1) * (3 - 1)) := by
      have : b + 1 = (b - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have hnat : (∑ i ∈ Finset.range (b + 1), 3 ^ i) * 4 < 9 * (3 ^ (b - 1) * (3 - 1)) := by omega
    exact_mod_cast hnat

lemma isRecord_dvd_30 {t : ℕ} (ht : IsRecord t) (h30 : 30 < t) : 30 ∣ t := by
  have ht0 : t ≠ 0 := by omega
  have h5 : 5 ∣ t := by
    by_contra h5
    set a := t.factorization 2
    set m1 := t / 2 ^ a
    set b := m1.factorization 3
    set m2 := m1 / 3 ^ b
    have hm1_eq : 2 ^ a * m1 = t := Nat.ordProj_mul_ordCompl_eq_self t 2
    have hm2_eq : 3 ^ b * m2 = m1 := Nat.ordProj_mul_ordCompl_eq_self m1 3
    have hm1_ne0 : m1 ≠ 0 := by
      intro h; rw [h, mul_zero] at hm1_eq; exact ht0 hm1_eq.symm
    have hm2_eq1 : m2 = 1 := by
      by_contra hm2_ne1
      have hp : m2.minFac.Prime := Nat.minFac_prime hm2_ne1
      have hpm2 : m2.minFac ∣ m2 := Nat.minFac_dvd m2
      have hpm1 : m2.minFac ∣ m1 := dvd_trans hpm2 (by rw [← hm2_eq]; exact dvd_mul_left _ _)
      have hpt : m2.minFac ∣ t := dvd_trans hpm1 (by rw [← hm1_eq]; exact dvd_mul_left _ _)
      have hp_ne2 : m2.minFac ≠ 2 := by
        intro heq
        have hcop := Nat.coprime_ordCompl Nat.prime_two ht0
        have h2m1 : 2 ∣ m1 := heq ▸ hpm1
        have := Nat.dvd_gcd (dvd_refl 2) h2m1
        rw [hcop.gcd_eq_one] at this
        omega
      have hp_ne3 : m2.minFac ≠ 3 := by
        intro heq
        have hcop := Nat.coprime_ordCompl Nat.prime_three hm1_ne0
        have h3m2 : 3 ∣ m2 := heq ▸ hpm2
        have := Nat.dvd_gcd (dvd_refl 3) h3m2
        rw [hcop.gcd_eq_one] at this
        omega
      have hp5 : 5 ≤ m2.minFac := by
        have := hp.two_le
        have : m2.minFac ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
        omega
      rcases Nat.eq_or_lt_of_le hp5 with heq5 | hlt5
      · exact h5 (heq5 ▸ hpt)
      · exact h5 (isRecord_prime_closed ht (by norm_num) hp hlt5 hpt)
    have ht_eq : t = 2 ^ a * 3 ^ b := by
      rw [← hm1_eq, ← hm2_eq, hm2_eq1, mul_one]
    have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
      (by decide : Nat.Coprime 2 3).pow a b
    have hrt : ratio t < 9 := by
      rw [ht_eq, ratio_mul_of_coprime hcop23]
      have h2lt := ratio_two_pow_lt_four a
      have h3lt := ratio_three_pow_lt b
      have h2pos := ratio_pos (pow_pos (by norm_num : 0 < 2) a)
      have h3pos := ratio_pos (pow_pos (by norm_num : 0 < 3) b)
      nlinarith
    have hr30 : ratio 30 = 9 := by
      unfold ratio
      have hs : ArithmeticFunction.sigma 1 30 = 72 := by decide
      have hp : Nat.totient 30 = 8 := by decide
      rw [hs, hp]; norm_num
    have hlt30 := ht.2 30 (by omega) h30
    linarith
  have h3 : 3 ∣ t := isRecord_prime_closed ht Nat.prime_three (by norm_num) (by omega) h5
  have h2 : 2 ∣ t := isRecord_prime_closed ht Nat.prime_two Nat.prime_three (by omega) h3
  have h6 : 6 ∣ t := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  exact (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5

/-- The finite range. -/
def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → IsRecord t → 1 < t → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p)

/-- The strengthened open tail: t > 300 divisible by 30 with prime divisors forming an initial segment of primes. -/
def H2 : Prop :=
  ∀ t : ℕ, 300 < t → IsRecord t → 30 ∣ t →
    (∀ q p : ℕ, q.Prime → p.Prime → q < p → p ∣ t → q ∣ t) →
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018894.main := by
  intro h1 h2 t ht h1t
  rcases Nat.lt_or_ge 300 t with hgt | hle
  · exact h2 t hgt ht (isRecord_dvd_30 ht (by omega))
      (fun q p hq hp hqp hpt => isRecord_prime_closed ht hq hp hqp hpt)
  · exact h1 t hle ht h1t

end OMA.R_oeis_a018894_R1
