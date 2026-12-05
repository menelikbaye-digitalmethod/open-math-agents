import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

-- Reduction GoldbachConjecture.goldbach.R2.H2.R1.H2.R1 of the weighted AP error.
/-!
# Centering the Goldbach prime progression error

At each modulus we center the ordinary prime sum at the measured Chebyshev
total divided by the totient. The first hypothesis bounds the resulting
variation. The second bounds the scalar recentering error.

The comparison with the restricted progression in the parent is unconditional.
The missing primes are precisely the prime factors p of n for which d divides
n / p - 1. The sum of their weighted contributions over the relevant moduli
is at most (243 / 8000) * n for every even n greater than 50000.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

open Finset

/-- Weighted variation about the measured Chebyshev total in ordinary prime progressions. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
  (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
      |(∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)) -
       θ / (Nat.totient d : ℝ)|) ≤ (n : ℝ) / 8

/-- The scalar PNT error multiplied by the finite Euler-totient weight. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
  |θ - (n : ℝ)| * (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (Nat.totient d : ℝ)) ≤ (n : ℝ) / 24

lemma prime_divisor_logsum {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hp : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p h
    exact_mod_cast Nat.pos_of_mem_primeFactors h
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p) n.primeFactors]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma endpoint {n d p : ℕ} (hn : 4 ≤ n) (he : Even n) (hd : 2 ≤ d)
    (hp : p ∈ (Icc 1 n).filter (fun x => Nat.Prime x ∧ d ∣ n - x)) : p ≤ n - 2 := by
  obtain ⟨⟨_, hpn⟩, hprime, hdvd⟩ := (show
    (1 ≤ p ∧ p ≤ n) ∧ Nat.Prime p ∧ d ∣ n - p by simpa only [Finset.mem_filter, Finset.mem_Icc] using hp)
  have hne : p ≠ n := by
    rintro rfl
    have := hprime.even_iff.mp he
    omega
  by_contra hb
  have hd1 : n - p = 1 := by omega
  rw [hd1] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

/-- Residue of a prime factor removed by the condition that the prime be coprime to n. -/
lemma divisor_residue_iff {d n p : ℕ} (hpn : p ∣ n) (hdn : d.Coprime n) :
    d ∣ n - p ↔ d ∣ n / p - 1 := by
  have hprod : n - p = p * (n / p - 1) := by
    rw [Nat.mul_sub, Nat.mul_div_cancel' hpn, Nat.mul_one]
  rw [hprod]
  have hdp : d.Coprime p := hdn.coprime_dvd_right hpn
  exact ⟨fun h => hdp.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h p⟩

/-- The omitted divisors can be enumerated without testing all primes up to n. -/
lemma excluded_primes {n d : ℕ} (hn : 0 < n) (hdn : d.Coprime n) :
    ((Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p)).filter (fun p => ¬ p.Coprime n) =
      n.primeFactors.filter (fun p => d ∣ n / p - 1) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨_, _⟩, hpr, hdiv⟩, hnc⟩
    have hpn : p ∣ n := by simpa only [hpr.coprime_iff_not_dvd, not_not] using hnc
    exact ⟨⟨hpr, hpn, hn.ne'⟩, (divisor_residue_iff hpn hdn).mp hdiv⟩
  · rintro ⟨⟨hpr, hpn, _⟩, hdiv⟩
    exact ⟨⟨⟨hpr.pos, Nat.le_of_dvd hn hpn⟩, hpr, (divisor_residue_iff hpn hdn).mpr hdiv⟩,
      fun hc => hpr.coprime_iff_not_dvd.mp hc hpn⟩

lemma ap_loss {n d : ℕ} (hn : 4 ≤ n) (he : Even n) (hd : 2 ≤ d) (hdn : d.Coprime n) :
    |(∑ p ∈ (Icc 1 (n - 2)).filter (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p), Real.log (p : ℝ)) -
      ∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)| ≤ Real.log (n : ℝ) := by
  let A := (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p)
  let L : ℕ → ℝ := fun p => Real.log (p : ℝ)
  have hset :
      (Icc 1 (n - 2)).filter (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p) =
      A.filter (fun p => p.Coprime n) := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨hlo, hhi⟩, hpr, hcop, hdiv⟩ := (show
        (1 ≤ p ∧ p ≤ n - 2) ∧ Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p by simpa only [Finset.mem_filter, Finset.mem_Icc] using hp)
      exact Finset.mem_filter.mpr ⟨by
        simp only [A, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hlo, by omega⟩, hpr, hdiv⟩, hcop⟩
    · intro hp
      obtain ⟨hA, hcop⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨hlo, _⟩, hpr, hdiv⟩ := (show
        (1 ≤ p ∧ p ≤ n) ∧ Nat.Prime p ∧ d ∣ n - p by simpa only [A, Finset.mem_filter, Finset.mem_Icc] using hA)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, endpoint hn he hd hA⟩,
        hpr, hcop, hdiv⟩
  have hpart := Finset.sum_filter_add_sum_filter_not A (fun p => p.Coprime n) L
  have hsub : A.filter (fun p => ¬ p.Coprime n) ⊆ n.primeFactors := by
    rw [show A.filter (fun p => ¬ p.Coprime n) =
        n.primeFactors.filter (fun p => d ∣ n / p - 1) from excluded_primes (by omega) hdn]
    exact Finset.filter_subset _ _
  have hle : ∑ p ∈ A.filter (fun p => ¬ p.Coprime n), L p ≤ Real.log (n : ℝ) := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (prime_divisor_logsum (by omega))
  have hnn : 0 ≤ ∑ p ∈ A.filter (fun p => ¬ p.Coprime n), L p :=
    Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  rw [hset]
  change |(∑ p ∈ A.filter (fun p => p.Coprime n), L p) - ∑ p ∈ A, L p| ≤ _
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma size_mods (D : ℕ) {n : ℕ} (he : Even n) :
    ((Icc 2 D).filter (fun d => d.Coprime n)).card ≤ D / 2 := by
  have hs : (Icc 2 D).filter (fun d => d.Coprime n) ⊆ (Icc 1 (D / 2)).image (fun j : ℕ => 2 * j+1) := by
    intro d hd
    obtain ⟨⟨hlo, hhi⟩, hc⟩ := (show (2 ≤ d ∧ d ≤ D) ∧ d.Coprime n by
      simpa only [Finset.mem_filter, Finset.mem_Icc] using hd)
    have hodd : ¬ 2 ∣ d := by
      intro h
      have h2 : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h he.two_dvd
      rw [Nat.coprime_iff_gcd_eq_one.mp hc] at h2
      norm_num at h2
    refine Finset.mem_image.mpr ⟨d / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

lemma weight_nonneg (d : ℕ) : 0 ≤ |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) :=
  mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)

lemma weight_le {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) ≤ Real.log (D : ℝ) := by
  have hlog : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdD)
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg d) hm).trans hlog

lemma numeric_loss (n : ℕ) (hn : 50000 < n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    (D : ℝ) / 2 * Real.log (D : ℝ) * Real.log (n : ℝ) ≤ (243 : ℝ) / 8000 * n := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  change (D : ℝ) / 2 * Real.log (D : ℝ) * Real.log (n : ℝ) ≤ _
  have hnR : (50000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn0 _
  have h4 : u ^ 4 = (n : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hu : (149 : ℝ) / 10 ≤ u := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hu0.le (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at hh
    norm_num at hh
    linarith
  let Q := Nat.sqrt (Nat.sqrt n)
  have hQ : 14 ≤ Q := by
    change 14 ≤ Nat.sqrt (Nat.sqrt n)
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hs : (D) ^ 2 * Q ≤ n := by
    have h1 := Nat.sqrt_le' (n / Q)
    exact (Nat.mul_le_mul_right Q h1).trans (Nat.div_mul_le_self n Q)
  have hd2nat : (D) ^ 2 * 14 ≤ n :=
    (Nat.mul_le_mul_left ((D) ^ 2) hQ).trans hs
  have hd2 : (D : ℝ) ^ 2 * 14 ≤ (n : ℝ) := by exact_mod_cast hd2nat
  have hd0 : (0 : ℝ)≤(D : ℝ) := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg _
  have hD : (D : ℝ) ≤ 27 / 100 * u ^ 2 := by
    by_contra! hh
    have hpow : (27 / 100 * u ^ 2) ^ 2 < (D : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hh (by positivity) (by norm_num)
    nlinarith [sq_nonneg (u ^ 2), h4]
  have hlog2 : Real.log 2 ≤ (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have htu : Real.log (u / 15) ≤ u / 15 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ)=(2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ)=(2 : ℝ) ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h15 : Real.log (15 : ℝ) ≤ 4 * Real.log 2 := by
    rw [← hlog16]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlogu : Real.log u = Real.log (u / 15) + Real.log 15 := by
    rw [Real.log_div hu0.ne' (by norm_num)]
    ring
  have hlogn : Real.log (n : ℝ) ≤ 3 / 4 * u := by
    rw [← h4, Real.log_pow]
    norm_num
    linarith
  have hlogD : Real.log (D : ℝ) ≤ 3 / 10 * u := by
    by_cases hz : D = 0
    · simp [hz, hu0.le]
    have hzR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hle : (D : ℝ) ≤ (u / 15) ^ 2 * 64 := by nlinarith [sq_nonneg u]
    have hh := Real.log_le_log hzR hle
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, hlog64] at hh
    norm_num at hh
    linarith
  have h12 := mul_le_mul (show (D : ℝ) / 2 ≤ (27 / 200) * u ^ 2 by linarith)
    hlogD (Real.log_natCast_nonneg _) (by positivity)
  have hal := mul_le_mul h12 hlogn (Real.log_natCast_nonneg _) (by positivity)
  calc
    (D : ℝ) / 2 * Real.log (D : ℝ) * Real.log (n : ℝ)
      ≤ ((27 / 200) * u ^ 2 * (3 / 10 * u)) * (3 / 4 * u) := hal
    _ = (243 : ℝ) / 8000 * n := by rw [← h4]; ring

lemma total_loss (n : ℕ) (hn : 50000 < n) (he : Even n) :
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let R : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 (n - 2)).filter
      (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p), Real.log (p : ℝ)
  let A : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 n).filter
      (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)
  (∑ d ∈ S, W d * |R d - A d|) ≤ (243 : ℝ) / 8000 * n := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let R : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 (n - 2)).filter
      (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p), Real.log (p : ℝ)
  let A : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 n).filter
      (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)
  change (∑ d ∈ S, W d * |R d - A d|) ≤ _
  have hcardNat := size_mods D he
  have hmul := (Nat.mul_le_mul_left 2 hcardNat).trans (Nat.mul_div_le (D) 2)
  have hcard : ((S).card : ℝ) ≤ (D : ℝ) / 2 := by
    have : (2 : ℝ) * ((S).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hmul
    linarith
  calc
    _ ≤ ∑ _d ∈ S, Real.log (D : ℝ) * Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact mul_le_mul (weight_le (by omega : 0 < d) (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
        (ap_loss (by omega) he h2 (Finset.mem_filter.mp hd).2) (abs_nonneg _)
        (Real.log_natCast_nonneg _)
    _ = ((S).card : ℝ) * (Real.log (D : ℝ) * Real.log (n : ℝ)) := by simp
    _ ≤ (D : ℝ) / 2 * (Real.log (D : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.log_natCast_nonneg _)
        (Real.log_natCast_nonneg _))
    _ ≤ _ := by rw [← mul_assoc]; exact numeric_loss n hn

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 := by
  intro h1 h2 n hn he
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let R : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 (n - 2)).filter
      (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n - p), Real.log (p : ℝ)
  let A : ℕ → ℝ := fun d => ∑ p ∈ (Icc 1 n).filter
      (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)
  let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
  let T := (Icc 1 D).filter (fun d => Nat.Coprime d n)
  have hS : S ⊆ T := by
    intro d hd
    simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
  have hsel : (∑ d ∈ S, W d * |R d - (n : ℝ) / (Nat.totient d : ℝ)|) =
      (∑ d ∈ T, W d * |R d - (n : ℝ) / (Nat.totient d : ℝ)|) := by
    apply Finset.sum_subset hS
    intro d hd hnot
    have hD : d = 1 := by
      simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hd hnot
      by_contra h
      exact hnot ⟨⟨by omega, hd.1.2⟩, hd.2⟩
    simp [hD, W]
  change (∑ d ∈ T, W d * |R d - (n : ℝ) / (Nat.totient d : ℝ)|) ≤ _
  rw [← hsel]
  have htriangle (d : ℕ) :
      |R d - (n : ℝ) / (Nat.totient d : ℝ)| ≤
      |R d - A d| + |A d - θ / (Nat.totient d : ℝ)| +
      |θ - (n : ℝ)|/(Nat.totient d : ℝ) := by
    have hA := abs_sub_le (R d) (A d) ((n : ℝ) / (Nat.totient d : ℝ))
    have hB := abs_sub_le (A d) (θ / (Nat.totient d : ℝ)) ((n : ℝ) / (Nat.totient d : ℝ))
    have hcenter : |θ / (Nat.totient d : ℝ) - (n : ℝ) / (Nat.totient d : ℝ)| =
        |θ - (n : ℝ)| / (Nat.totient d : ℝ) := by
      rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (Nat.totient d : ℝ) by positivity)]
    rw [hcenter] at hB
    linarith
  have hb := Finset.sum_le_sum (fun d (_ : d ∈ S) =>
    mul_le_mul_of_nonneg_left (htriangle d) (weight_nonneg d))
  simp only [mul_add, Finset.sum_add_distrib] at hb
  have hid : (∑ d ∈ S, W d * (|θ - (n : ℝ)|/(Nat.totient d : ℝ))) =
      |θ - (n : ℝ)| * ∑ d ∈ S, W d / (Nat.totient d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hid] at hb
  have hl : (∑ d ∈ S, W d * |R d - A d|) ≤ (243 : ℝ) / 8000 * n := total_loss n hn he
  have hp : (∑ d ∈ S, W d * |A d - θ / (Nat.totient d : ℝ)|) ≤ (n : ℝ) / 8 := h1 n hn he
  have hq : |θ - (n : ℝ)| * (∑ d ∈ S, W d / (Nat.totient d : ℝ)) ≤ (n : ℝ) / 24 := h2 n hn he
  have hnR : (0 : ℝ) ≤ n := by positivity
  change (∑ d ∈ S, W d * |R d - (n : ℝ) / (Nat.totient d : ℝ)|) ≤
    (∑ d ∈ S, W d * |R d - A d|) + (∑ d ∈ S, W d * |A d - θ / (Nat.totient d : ℝ)|) +
      |θ - (n : ℝ)| * (∑ d ∈ S, W d / (Nat.totient d : ℝ)) at hb
  linarith only [hb, hl, hp, hq, hnR]

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
