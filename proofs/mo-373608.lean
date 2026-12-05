import OMAStatements.S_mo_373608
import Mathlib

namespace OMA.P373608

open OMA.S_mo_373608
open scoped ArithmeticFunction.sigma

lemma J2_one : J2 1 = 1 := by simp [J2]

lemma J2_two : J2 2 = 3 := by
  rw [J2, Nat.Prime.primeFactors Nat.prime_two]
  norm_num

lemma phi_nonneg (n e : ℕ) : 0 ≤ phi n e := by
  unfold phi
  split_ifs
  · positivity
  · exact le_refl _

lemma zeta_nonneg (e : ℕ) : 0 ≤ zeta 2 e :=
  tsum_nonneg fun l => mul_nonneg (by positivity) (phi_nonneg _ _)

lemma phiHat_nonneg (n e : ℕ) : 0 ≤ phiHat n e :=
  Finset.sum_nonneg fun d _ => phi_nonneg d e

lemma zeta_eq_zero (e : ℕ) (he : ∀ k : ℕ, e ≠ 2 ^ k) : zeta 2 e = 0 := by
  unfold zeta
  have : ∀ l : ℕ, (1 / ((2 : ℕ) : ℝ) ^ l) * phi (2 ^ l) e = 0 := by
    intro l
    have : ¬ e ∣ 2 ^ l := by
      intro h
      obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
      exact he k rfl
    rw [phi, if_neg this, mul_zero]
  simp only [this, tsum_zero]

lemma zeta_one : zeta 2 1 = 4 / 3 := by
  unfold zeta
  have : ∀ l : ℕ, (1 / ((2 : ℕ) : ℝ) ^ l) * phi (2 ^ l) 1 = (1 / 4 : ℝ) ^ l := by
    intro l
    simp only [phi, one_dvd, if_true, J2_one, Real.sqrt_one]
    push_cast
    rw [div_pow, one_pow, show (4 : ℝ) ^ l = (2 ^ l) * (2 ^ l) by rw [← mul_pow]; norm_num]
    field_simp
  simp_rw [this]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma zeta_two : zeta 2 2 = Real.sqrt 3 / 3 := by
  unfold zeta
  have hs : ∀ l : ℕ, (1 / ((2 : ℕ) : ℝ) ^ (l + 1)) * phi (2 ^ (l + 1)) 2
      = Real.sqrt 3 / 4 * (1 / 4 : ℝ) ^ l := by
    intro l
    have : (2 : ℕ) ∣ 2 ^ (l + 1) := dvd_pow_self 2 (Nat.succ_ne_zero l)
    rw [phi, if_pos this, J2_two, one_div_pow,
      show (4 : ℝ) ^ l = (2 ^ l) * (2 ^ l) by rw [← mul_pow]; norm_num]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hsum : Summable (fun l : ℕ => (1 / ((2 : ℕ) : ℝ) ^ (l + 1)) * phi (2 ^ (l + 1)) 2) := by
    simp_rw [hs]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [tsum_eq_zero_add' (f := fun l : ℕ => (1 / ((2 : ℕ) : ℝ) ^ l) * phi (2 ^ l) 2) hsum]
  simp_rw [hs]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have h0 : phi (2 ^ 0) 2 = 0 := by simp [phi]
  rw [h0]
  ring

/-- `sum_{d | n, e | d} 1/d = sigma(n/e)/n`, in the form of the coordinate of `phihat`. -/
lemma phiHat_eq (n e : ℕ) (hn : n ≠ 0) (he : e ∣ n) :
    phiHat n e = Real.sqrt (J2 e) * (σ 1 (n / e) : ℝ) / n := by
  unfold phiHat
  rw [← Nat.sum_div_divisors n (fun d => phi d e)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have key : ∀ d ∈ n.divisors, phi (n / d) e
      = if d ∣ n / e then Real.sqrt (J2 e) / n * (d : ℝ) else 0 := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => by subst h; exact hn (Nat.eq_zero_of_zero_dvd hdn)
    have hiff : e ∣ n / d ↔ d ∣ n / e := by
      rw [Nat.dvd_div_iff_mul_dvd hdn, Nat.dvd_div_iff_mul_dvd he, mul_comm]
    unfold phi
    by_cases h : d ∣ n / e
    · rw [if_pos (hiff.2 h), if_pos h, Nat.cast_div hdn (by exact_mod_cast hd0)]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp
    · rw [if_neg (mt hiff.1 h), if_neg h]
  rw [Finset.sum_congr rfl key, ← Finset.sum_filter]
  have hfil : n.divisors.filter (fun d => d ∣ n / e) = (n / e).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hne : n / e ≠ 0 := by
      intro h
      rcases (Nat.div_eq_zero_iff).1 h with h | h
      · subst h; exact hn (Nat.eq_zero_of_zero_dvd he)
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he) (not_le.2 h)
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hne⟩
    · rintro ⟨h, -⟩; exact ⟨⟨h.trans (Nat.div_dvd_of_dvd he), hn⟩, h⟩
  rw [hfil, ← Finset.mul_sum, ArithmeticFunction.sigma_one_apply]
  push_cast
  field_simp

lemma ip_eq (n : ℕ) (hn : n ≠ 0) :
    ip (phiHat n) (zeta 2) = ∑ e ∈ n.divisors, phiHat n e * zeta 2 e := by
  unfold ip
  apply tsum_eq_sum
  intro e he
  have : phiHat n e = 0 := by
    unfold phiHat
    apply Finset.sum_eq_zero
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have : ¬ e ∣ d := fun h => he (Nat.mem_divisors.2 ⟨h.trans hdn, hn⟩)
    simp [phi, this]
  rw [this, zero_mul]

lemma term_one (n : ℕ) (hn : n ≠ 0) :
    phiHat n 1 * zeta 2 1 = 4 / 3 * (σ 1 n : ℝ) / n := by
  rw [phiHat_eq n 1 hn (one_dvd n), zeta_one, J2_one, Real.sqrt_one, Nat.div_one]
  ring

lemma term_two (n : ℕ) (hn : n ≠ 0) (h2 : 2 ∣ n) :
    phiHat n 2 * zeta 2 2 = (σ 1 (n / 2) : ℝ) / n := by
  rw [phiHat_eq n 2 hn h2, zeta_two, J2_two]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

lemma sigma_ge (N : ℕ) (hN : N ≠ 0) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ N) :
    ∑ d ∈ s, d ≤ σ 1 N := by
  rw [ArithmeticFunction.sigma_one_apply]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  exact Nat.mem_divisors.2 ⟨hs d hd, hN⟩

lemma not_pow_two_of_odd (n e : ℕ) (hn : Odd n) (he : e ∣ n) (he1 : e ≠ 1) :
    ∀ k : ℕ, e ≠ 2 ^ k := by
  rintro (_ | k) rfl
  · exact he1 rfl
  · have : 2 ∣ n := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans he
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 this)

lemma main_odd (n : ℕ) (hn0 : 0 < n) (hn : Odd n) :
    ip (phiHat n) (zeta 2) = 4 / 3 * (σ 1 n : ℝ) / n := by
  rw [ip_eq n hn0.ne', Finset.sum_eq_single 1, term_one n hn0.ne']
  · intro e he he1
    rw [zeta_eq_zero e (not_pow_two_of_odd n e hn (Nat.dvd_of_mem_divisors he) he1), mul_zero]
  · intro h
    exact absurd (Nat.mem_divisors.2 ⟨one_dvd n, hn0.ne'⟩) h

lemma main_two_odd (k : ℕ) (hk0 : 0 < k) (hk : Odd k) :
    ip (phiHat (2 * k)) (zeta 2) ≠ 8 / 3 := by
  have hn : 2 * k ≠ 0 := by omega
  have h2 : 2 ∣ 2 * k := dvd_mul_right 2 k
  have hval : ip (phiHat (2 * k)) (zeta 2) = 4 / 3 * (σ 1 (2 * k) : ℝ) / (2 * k : ℕ)
      + (σ 1 k : ℝ) / (2 * k : ℕ) := by
    rw [ip_eq _ hn, Finset.sum_eq_add 1 2 (by norm_num), term_one _ hn, term_two _ hn h2,
      Nat.mul_div_cancel_left k (by norm_num)]
    · intro e he ⟨he1, he2⟩
      have : ∀ j : ℕ, e ≠ 2 ^ j := by
        rintro (_ | _ | j) rfl
        · exact he1 rfl
        · exact he2 rfl
        · have h4 : 4 ∣ 2 * k :=
            (pow_dvd_pow 2 (show 2 ≤ j + 2 by omega)).trans (Nat.dvd_of_mem_divisors he)
          obtain ⟨c, hc⟩ := h4
          obtain ⟨r, hr⟩ := hk
          omega
      rw [zeta_eq_zero e this, mul_zero]
    · intro h; exact absurd (Nat.mem_divisors.2 ⟨one_dvd _, hn⟩) h
    · intro h; exact absurd (Nat.mem_divisors.2 ⟨h2, hn⟩) h
  have hcop : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hk
  have hs : σ 1 (2 * k) = 3 * σ 1 k := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    congr 1
  intro h
  rw [hval, hs] at h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  push_cast at h
  field_simp at h
  have h15 : 15 * σ 1 k = 16 * k := by
    have : (15 * σ 1 k : ℝ) = 16 * k := by linarith
    exact_mod_cast this
  have hd : 15 ∣ k := by
    have : 15 ∣ 16 * k := ⟨σ 1 k, h15.symm⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) this)
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := by omega
  have hge := sigma_ge (15 * t) (by omega) {t, 3 * t, 5 * t, 15 * t} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Dvd.intro_left 15 rfl
    · exact ⟨5, by ring⟩
    · exact ⟨3, by ring⟩
    · exact dvd_refl _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hge
  omega

lemma main_four (j : ℕ) (hj : 0 < j) :
    ip (phiHat (4 * j)) (zeta 2) ≠ 8 / 3 := by
  have hn : 4 * j ≠ 0 := by omega
  have h2 : 2 ∣ 4 * j := ⟨2 * j, by ring⟩
  have hle : 4 / 3 * (σ 1 (4 * j) : ℝ) / (4 * j : ℕ) + (σ 1 (2 * j) : ℝ) / (4 * j : ℕ)
      ≤ ip (phiHat (4 * j)) (zeta 2) := by
    rw [ip_eq _ hn, ← term_one _ hn, show 2 * j = 4 * j / 2 by omega, ← term_two _ hn h2,
      ← Finset.sum_pair (f := fun e => phiHat (4 * j) e * zeta 2 e) (show (1 : ℕ) ≠ 2 by norm_num)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Nat.mem_divisors.2 ⟨one_dvd _, hn⟩
      · exact Nat.mem_divisors.2 ⟨h2, hn⟩
    · intro e _ _
      exact mul_nonneg (phiHat_nonneg _ _) (zeta_nonneg _)
  have g4 := sigma_ge (4 * j) hn {j, 2 * j, 4 * j} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Dvd.intro_left 4 rfl
    · exact ⟨2, by ring⟩
    · exact dvd_refl _)
  have g2 := sigma_ge (2 * j) (by omega) {j, 2 * j} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Dvd.intro_left 2 rfl
    · exact dvd_refl _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at g4
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at g2
  have g4' : (7 * j : ℝ) ≤ σ 1 (4 * j) := by exact_mod_cast (by omega : 7 * j ≤ σ 1 (4 * j))
  have g2' : (3 * j : ℝ) ≤ σ 1 (2 * j) := by exact_mod_cast (by omega : 3 * j ≤ σ 1 (2 * j))
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  intro h
  rw [h] at hle
  push_cast at hle
  rw [show 4 / 3 * (σ 1 (4 * j) : ℝ) / (4 * j) + (σ 1 (2 * j) : ℝ) / (4 * j)
      = (4 / 3 * (σ 1 (4 * j) : ℝ) + σ 1 (2 * j)) / (4 * j) by ring,
    div_le_iff₀ (by positivity)] at hle
  linarith

lemma main_even (n : ℕ) (hn0 : 0 < n) (hn : Even n) :
    ip (phiHat n) (zeta 2) ≠ 8 / 3 := by
  obtain ⟨k, rfl⟩ := hn
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk
  · rw [show j + j + (j + j) = 4 * j by ring]
    exact main_four j (by omega)
  · rw [← two_mul]
    exact main_two_odd k (by omega) hk

lemma main_iff (n : ℕ) (hn0 : 0 < n) :
    ip (phiHat n) (zeta 2) = 8 / 3 ↔ Odd n ∧ Nat.Perfect n := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn0, ← ArithmeticFunction.sigma_one_apply]
  rcases Nat.even_or_odd n with he | ho
  · have : ¬ Odd n := Nat.not_odd_iff_even.2 he
    simp only [this, false_and, iff_false]
    exact main_even n hn0 he
  · simp only [ho, true_and]
    rw [main_odd n hn0 ho]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    constructor
    · intro h
      field_simp at h
      have : (σ 1 n : ℝ) = 2 * n := by linarith
      exact_mod_cast this
    · intro h
      rw [h]
      push_cast
      field_simp
      ring

end OMA.P373608

theorem OMA.solution : type_of% @OMA.S_mo_373608.main := by
  refine ⟨fun n hn => OMA.P373608.main_iff n hn, fun n hp he h => ?_⟩
  exact OMA.P373608.main_even n hp.2 he h
