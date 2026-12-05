import OMAStatements.S_oeis_a397578
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

open OMA.S_oeis_a397578

private lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  simpa [sigma, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigma_prime_pow_bound {P q e : ℕ} (hq : q.Prime) (hPq : P < q) :
    P * sigma (q ^ e) ≤ (P + 1) * q ^ e := by
  have hsum : sigma (q ^ e) = ∑ i ∈ Finset.range (e + 1), q ^ i := by
    simp [sigma, Nat.divisors_prime_pow hq]
  have hg : ((q : ℤ) - 1) * (sigma (q ^ e) : ℤ) = (q : ℤ) ^ (e + 1) - 1 := by
    rw [hsum]; push_cast; rw [mul_comm, geom_sum_mul]
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by have := hq.two_le; omega
  have hPqZ : (P : ℤ) + 1 ≤ (q : ℤ) := by omega
  have hqe : (0 : ℤ) ≤ (q : ℤ) ^ e := by positivity
  have hmul : ((q : ℤ) - 1) * ((P : ℤ) * (sigma (q ^ e) : ℤ)) ≤
      ((q : ℤ) - 1) * (((P : ℤ) + 1) * (q : ℤ) ^ e) := by
    rw [← mul_assoc, mul_comm ((q : ℤ) - 1), mul_assoc, hg, pow_succ']
    nlinarith
  exact_mod_cast le_of_mul_le_mul_left hmul hq1

private lemma sigma_smooth_upper {P : ℕ} :
    ∀ m : ℕ, 1 ≤ m → (∀ q, q.Prime → q ∣ m → P < q) →
      ∃ ω, P ^ ω ≤ m ∧ P ^ ω * sigma m ≤ (P + 1) ^ ω * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hprimes
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, by simp [sigma]⟩
    · set q := m.minFac
      have hq := Nat.minFac_prime hm1
      have hqm := Nat.minFac_dvd m
      have hPq := hprimes q hq hqm
      set e := m.factorization q
      have he : 1 ≤ e := hq.factorization_pos_of_dvd (by omega) hqm
      set m' := m / q ^ e
      have hm_eq : m = q ^ e * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m q)).symm
      have hqe1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
      have hm'_pos : 1 ≤ m' := by nlinarith
      have hcop : Nat.Coprime (q ^ e) m' :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by omega))).pow_left e
      obtain ⟨ω', hpow', hsig'⟩ := ih m' (by nlinarith) hm'_pos fun r hr hrm' =>
        hprimes r hr (hrm'.trans (hm_eq ▸ dvd_mul_left m' (q ^ e)))
      refine ⟨ω' + 1, ?_, ?_⟩
      · have hqle : P ≤ q ^ e := (le_of_lt hPq).trans (Nat.le_self_pow (by omega) q)
        rw [pow_succ', hm_eq]; exact Nat.mul_le_mul hqle hpow'
      · calc P ^ (ω' + 1) * sigma m
            = (P * sigma (q ^ e)) * (P ^ ω' * sigma m') := by
                rw [pow_succ', hm_eq, sigma_mul_coprime hcop]; ring
          _ ≤ ((P + 1) * q ^ e) * ((P + 1) ^ ω' * m') :=
                Nat.mul_le_mul (sigma_prime_pow_bound hq hPq) hsig'
          _ = (P + 1) ^ (ω' + 1) * m := by rw [pow_succ', hm_eq]; ring

private lemma succ_pow_lt_four_mul_pow (s : ℕ) :
    (2 * s + 1) ^ (2 * s) < 4 * (2 * s) ^ (2 * s) := by
  have hpos : (0 : ℚ) < 2 * s + 1 := by positivity
  have hbern := one_add_mul_le_pow (a := -(1 : ℚ) / (2 * s + 1))
    (by rw [neg_div, le_neg, div_le_iff₀ hpos]; linarith) s
  have hhalf : (1 / 2 : ℚ) < 1 + (s : ℚ) * (-(1 : ℚ) / (2 * s + 1)) := by field_simp; linarith
  have hbase : 1 + -(1 : ℚ) / (2 * s + 1) = (2 * s : ℚ) / (2 * s + 1) := by field_simp; ring
  have hlt : (1 / 2 : ℚ) < ((2 * s : ℚ) / (2 * s + 1)) ^ s := hhalf.trans_le (hbase ▸ hbern)
  have hsq : (1 / 4 : ℚ) < ((2 * s : ℚ) / (2 * s + 1)) ^ (2 * s) := by
    rw [mul_comm 2 s, pow_mul]; nlinarith
  rw [div_pow, lt_div_iff₀ (by positivity)] at hsq
  have hQ : ((2 * s + 1 : ℕ) : ℚ) ^ (2 * s) < 4 * ((2 * s : ℕ) : ℚ) ^ (2 * s) := by
    push_cast; linarith
  exact_mod_cast hQ

private lemma sigma_lt_four_mul {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hm_lt : m < (2 * s) ^ (2 * s)) (hprimes : ∀ q, q.Prime → q ∣ m → 2 * s < q) :
    sigma m < 4 * m := by
  set P := 2 * s
  obtain ⟨ω, hpow, hsig⟩ := sigma_smooth_upper (P := P) m hm hprimes
  have hω : ω ≤ P := by
    by_contra hgt
    exact absurd ((Nat.pow_le_pow_right (by omega) (by omega : P ≤ ω)).trans hpow) (by omega)
  have hmul : P ^ P * sigma m < P ^ P * (4 * m) := calc
    P ^ P * sigma m = P ^ (P - ω) * (P ^ ω * sigma m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hω]
    _ ≤ (P + 1) ^ (P - ω) * ((P + 1) ^ ω * m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hsig
    _ = (P + 1) ^ P * m := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hω]
    _ < (4 * P ^ P) * m := Nat.mul_lt_mul_of_pos_right (succ_pow_lt_four_mul_pow s) hm
    _ = P ^ P * (4 * m) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma harmonic_dyadic_lower (t : ℕ) :
    (1 : ℚ) + (t : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ t), (1 : ℚ) / (m : ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    have hsplit : Finset.Icc 1 (2 ^ (t + 1)) =
        Finset.Icc 1 (2 ^ t) ∪ Finset.Ioc (2 ^ t) (2 ^ (t + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; rw [pow_succ]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ t)) (Finset.Ioc (2 ^ t) (2 ^ (t + 1))) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)), (1 : ℚ) / (m : ℚ) := calc
      (1 : ℚ) / 2 = ∑ _ ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)), (1 : ℚ) / (2 ^ (t + 1) : ℕ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
          show 2 ^ (t + 1) - 2 ^ t = 2 ^ t by rw [pow_succ]; omega]
        push_cast; rw [pow_succ]; field_simp
      _ ≤ _ := Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_Ioc] at hm
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm.2)
    push_cast; linarith

private lemma factorial_sigma_lower (t : ℕ) :
    (t + 2) * (2 ^ t).factorial ≤ 2 * sigma (2 ^ t).factorial := by
  set P := 2 ^ t; set k := P.factorial
  have hk : 0 < k := Nat.factorial_pos P
  have hdvd : ∀ d ∈ Finset.Icc 1 P, d ∣ k := fun d hd => by
    rw [Finset.mem_Icc] at hd; exact Nat.dvd_factorial hd.1 hd.2
  have hinj : Set.InjOn (k / ·) (Finset.Icc 1 P) := fun a ha b hb hab => by
    have := congrArg (k / ·) hab
    rwa [Nat.div_div_self (hdvd a ha) hk.ne', Nat.div_div_self (hdvd b hb) hk.ne'] at this
  have hle : ∑ d ∈ Finset.Icc 1 P, k / d ≤ sigma k := by
    rw [← Finset.sum_image (f := fun x => x) hinj]
    exact Finset.sum_le_sum_of_subset fun e he => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdvd d hd), hk.ne'⟩
  have hQ : (k : ℚ) * ∑ d ∈ Finset.Icc 1 P, (1 : ℚ) / (d : ℚ) = ∑ d ∈ Finset.Icc 1 P, ((k / d : ℕ) : ℚ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℚ) ≠ 0 := by rw [Finset.mem_Icc] at hd; exact_mod_cast (show d ≠ 0 by omega)
    have hmul : (d : ℚ) * ((k / d : ℕ) : ℚ) = k := by exact_mod_cast Nat.mul_div_cancel' (hdvd d hd)
    field_simp; linarith
  have hleQ : ((t + 2 : ℕ) : ℚ) * (k : ℚ) ≤ 2 * (sigma k : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left (harmonic_dyadic_lower t) (by positivity : (0 : ℚ) ≤ k)
    have h2 : ∑ d ∈ Finset.Icc 1 P, ((k / d : ℕ) : ℚ) ≤ sigma k := by exact_mod_cast hle
    push_cast; linarith
  exact_mod_cast hleQ

private lemma factorial_add_one_lt_pow {r : ℕ} (hr : 2 ≤ r) : r.factorial + 1 < r ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr with h2 | hgt
    · rw [← h2]; decide
    · have hih := ih (by omega)
      have hpow : r ^ r ≤ (r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      rw [Nat.factorial_succ, pow_succ']; nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a397578.main := by
  intro n hn
  set t := 10 * n + 2
  set s := 2 ^ (t - 1)
  set P := 2 * s
  have hP_eq : P = 2 ^ t := by rw [show t = t - 1 + 1 by omega, pow_succ']
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have hP4 : 4 ≤ P := by rw [hP_eq]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  set k := P.factorial
  have hk4 : 4 ≤ k := le_trans (by decide : 4 ≤ Nat.factorial 4) (Nat.factorial_le hP4)
  have hk_lt : k + 1 < P ^ P := factorial_add_one_lt_pow (by omega)
  have hno : ∀ m, (m = k - 1 ∨ m = k + 1) → ∀ q, q.Prime → q ∣ m → P < q := by
    intro m hm q hq hqm
    by_contra hle
    have hqk : q ∣ k := Nat.dvd_factorial hq.pos (by omega)
    rcases hm with rfl | rfl
    · exact hq.not_dvd_one (by simpa [show k - (k - 1) = 1 by omega] using Nat.dvd_sub hqk hqm)
    · exact hq.not_dvd_one (by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hqm hqk)
  have hsub : sigma (k - 1) < 4 * k :=
    (sigma_lt_four_mul hs1 (by omega) (lt_trans (by omega) hk_lt) (hno (k - 1) (Or.inl rfl))).trans (by omega)
  have hadd : sigma (k + 1) ≤ 5 * k :=
    Nat.le_trans (le_of_lt (sigma_lt_four_mul hs1 (by omega) hk_lt (hno (k + 1) (Or.inr rfl)))) (by omega)
  have hsig : (10 * n + 4) * k ≤ 2 * sigma k := by
    simpa [k, t, ← hP_eq] using factorial_sigma_lower t
  exact ⟨k, by omega, by nlinarith, by nlinarith⟩
