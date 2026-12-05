import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1
import Mathlib

/-!
A covering progression for the one-sided sieve in Erdős 420(ii).
Medium primes cover the offsets divisible by them. Smaller primes remove a fixed
fraction of the remaining offsets, and larger primes cover the remaining
offsets individually. The residue choices omit the protected detector classes.
-/

namespace Erdos420Cover

open Finset Filter
open scoped Classical Topology

private def primes (a b : ℕ) : Finset ℕ := (Nat.primesLE b).filter (a < ·)

private lemma mem_primes {a b p : ℕ} : p ∈ primes a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primes, mem_filter, Nat.mem_primesLE]
  tauto

private lemma primes_mono {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : d ≤ b) :
    primes c d ⊆ primes a b := by
  intro p hp
  obtain ⟨h, h', hp⟩ := mem_primes.mp hp
  exact mem_primes.mpr ⟨h₁.trans_lt h, h'.trans h₂, hp⟩

private lemma primes_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primes a c = primes a b ∪ primes b c := by
  ext p
  simp only [mem_primes, mem_union]
  constructor
  · rintro ⟨hap, hpc, hp⟩
    by_cases h : p ≤ b
    · exact Or.inl ⟨hap, h, hp⟩
    · exact Or.inr ⟨lt_of_not_ge h, hpc, hp⟩
  · rintro (⟨hap, hpb, hp⟩ | ⟨hbp, hpc, hp⟩)
    · exact ⟨hap, hpb.trans hbc, hp⟩
    · exact ⟨hab.trans_lt hbp, hpc, hp⟩

private lemma primes_disjoint (a b c : ℕ) : Disjoint (primes a b) (primes b c) := by
  rw [disjoint_left]
  intro p hp hp'
  exact (not_lt_of_ge (mem_primes.mp hp).2.1) (mem_primes.mp hp').1

private lemma log_nat_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log4_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  linarith [Real.log_two_lt_d9]

private lemma theta_lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ Chebyshev.theta n := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 100 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (2 : ℕ)]
    with n hn hn₂
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hl : Real.log (n : ℝ) ≤ Real.sqrt n / 100 := by
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_natCast_nonneg n), abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    linarith
  have hplus : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    have h := Real.log_le_log (x := (n : ℝ) + 1) (y := (n : ℝ) ^ 2)
      (by positivity) (by nlinarith)
    simpa [Real.log_pow] using h
  have hs : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (n : ℝ))
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hc := mul_le_mul_of_nonneg_left (show (3 : ℝ) / 5 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) n)
  linarith [Chebyshev.theta_ge n, show Real.sqrt (n : ℝ) * (Real.sqrt n / 100) = n / 100 by
    calc _ = (Real.sqrt n)^2 / 100 := by ring
         _ = _ := by rw [hsq]]

private lemma prime_upper : ∀ᶠ n : ℕ in atTop,
    (n.primeCounting : ℝ) ≤ 2 * (n : ℝ) / Real.log n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop (2 : ℕ)] with n hn h₂
  rw [Nat.floor_natCast] at hn
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact hn.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [log4_le]) (by positivity)) hpos.le)

private lemma card_primes_lower {b : ℕ} (hb : 1 < b)
    (ht : (b : ℝ) / 2 ≤ Chebyshev.theta b) {a : ℕ} (hab : 4 * a ≤ b) :
    (b : ℝ) / (8 * Real.log b) ≤ ((primes a b).card : ℝ) := by
  have hdecomp : (Nat.primesLE a) ∪ primes a b = Nat.primesLE b := by
    ext p
    have hab' : a ≤ b := by omega
    simp only [mem_union, Nat.mem_primesLE, mem_primes]
    constructor
    · rintro (⟨h, hp⟩ | ⟨_, h, hp⟩)
      · exact ⟨h.trans hab', hp⟩
      · exact ⟨h, hp⟩
    · rintro ⟨h, hp⟩
      by_cases h' : p ≤ a
      · exact Or.inl ⟨h', hp⟩
      · exact Or.inr ⟨lt_of_not_ge h', h, hp⟩
  have hd : Disjoint (Nat.primesLE a) (primes a b) := by
    rw [disjoint_left]
    intro p hp hp'
    exact (not_lt_of_ge (Nat.mem_primesLE.mp hp).1) (mem_primes.mp hp').1
  have hsum : Chebyshev.theta b = Chebyshev.theta a + ∑ p ∈ primes a b, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
      ← hdecomp, sum_union hd]
  have hupper : Chebyshev.theta a ≤ (3 : ℝ) / 2 * a :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right log4_le (by positivity))
  have hcard : (∑ p ∈ primes a b, Real.log p) ≤ ((primes a b).card : ℝ) * Real.log b := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun p hp ↦ Real.log_le_log
      (by exact_mod_cast (mem_primes.mp hp).2.2.pos) (by exact_mod_cast (mem_primes.mp hp).2.1))
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have habR : 4 * (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma recip_primes_lower {a b : ℕ} (hb : 1 < b)
    (ht : (b : ℝ) / 2 ≤ Chebyshev.theta b) (hab : 4 * a ≤ b) :
    1 / (8 * Real.log (b : ℝ)) ≤ ∑ p ∈ primes a b, 1 / (p : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  calc
    _ = ((b : ℝ) / (8 * Real.log b)) / b := by field_simp
    _ ≤ ((primes a b).card : ℝ) / b :=
      div_le_div_of_nonneg_right (card_primes_lower hb ht hab) hbR.le
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hp ↦ by
        rw [one_div]
        exact inv_anti₀ (by exact_mod_cast (mem_primes.mp hp).2.2.pos)
          (by exact_mod_cast (mem_primes.mp hp).2.1)

private lemma harmonic_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / a) ≤ ∑ i ∈ Ico a b, 1 / (i : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    simp [haR]
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hs : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hs hnR)
    rw [Real.log_div hs.ne' hnR.ne'] at h
    have he : (((n + 1 : ℕ) : ℝ) / n - 1) = 1 / n := by push_cast; field_simp; ring
    rw [he] at h
    rw [Real.log_div hs.ne' haR.ne']
    rw [Real.log_div hnR.ne' haR.ne'] at ih
    linarith

private lemma harmonic_upper {b : ℕ} (hb : 1 ≤ b) :
    (∑ i ∈ Icc 1 b, 1 / (i : ℝ)) ≤ 1 + Real.log b := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hs hnR)
    rw [Real.log_div hs.ne' hnR.ne', inv_div] at h
    have he : (1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [he] at h
    linarith

private def smallTop (D L : ℕ) : ℕ := 10 ^ (D * (Nat.log 10 L + 1))

private lemma smallTop_bounds {D L : ℕ} (hD : 1 ≤ D) (hL : 0 < L) :
    L < smallTop D L ∧ smallTop D L ≤ (10 * L) ^ D := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) L
  have h' := Nat.pow_log_le_self 10 hL.ne'
  constructor
  · exact h.trans_le (Nat.pow_le_pow_right (by decide) (by
      simpa using Nat.mul_le_mul_right (Nat.log 10 L + 1) hD))
  · unfold smallTop
    rw [mul_comm D, pow_mul, pow_succ' 10]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 h') D

private lemma small_reciprocals (T : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ L : ℕ in atTop,
      T ≤ ∑ p ∈ primes L (smallTop D L), 1 / (p : ℝ) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * Real.exp (32 * max T 0) + 2)
  have hD₁ : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith [Real.exp_pos (32 * max T 0)]
    exact_mod_cast this
  refine ⟨D, hD₁, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp theta_lower
  filter_upwards [eventually_ge_atTop (max N 2)] with L hL
  let l := Nat.log 10 L + 1
  have hl : 1 ≤ l := by simp [l]
  have hpow : L < 10 ^ l := Nat.lt_pow_succ_log_self (by decide) _
  have hT : T ≤ Real.log ((D : ℝ) / 2) / 32 := by
    have h := Real.log_le_log (Real.exp_pos (32 * max T 0))
      (show Real.exp (32 * max T 0) ≤ (D : ℝ) / 2 by linarith)
    rw [Real.log_exp] at h
    linarith [le_max_left T 0]
  have hblocks (i : ℕ) (hi : l ≤ i) :
      1 / (32 * ((i + 1 : ℕ) : ℝ)) ≤
        ∑ p ∈ primes (10 ^ i) (10 ^ (i + 1)), 1 / (p : ℝ) := by
    have hb : L < 10 ^ (i + 1) := hpow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h := recip_primes_lower (show 1 < 10 ^ (i + 1) by omega)
      (hN _ (by omega)) (a := 10 ^ i) (by rw [pow_succ]; omega)
    have hlog : Real.log (10 : ℝ) ≤ 4 := by
      have ht := Real.log_le_log (x := 10) (y := 4 ^ 2) (by norm_num) (by norm_num)
      have ht' : Real.log 10 ≤ 2 * Real.log 4 := by simpa only [Real.log_pow, Nat.cast_ofNat] using ht
      linarith [log4_le]
    refine le_trans ?_ h
    have hpos : 0 < Real.log ((10 ^ (i + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 10 ^ (i + 1) by omega))
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (i : ℝ) + 1 by positivity)]
  have hsum (m : ℕ) (hm : l ≤ m) :
      (∑ i ∈ Ico l m, ∑ p ∈ primes (10 ^ i) (10 ^ (i + 1)), 1 / (p : ℝ)) =
        ∑ p ∈ primes (10 ^ l) (10 ^ m), 1 / (p : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have he : primes (10 ^ l) (10 ^ l) = ∅ := by
        ext p
        simp [mem_primes]
        omega
      simp [he]
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, ih, primes_adjacent
        (Nat.pow_le_pow_right (by decide) hm) (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)),
        sum_union (primes_disjoint _ _ _)]
  let m := D * l
  have hm : l ≤ m := by simpa [m] using Nat.mul_le_mul_right l hD₁
  have hshift :
      (∑ i ∈ Ico l m, 1 / (32 * ((i + 1 : ℕ) : ℝ))) =
        (∑ i ∈ Ico (l + 1) (m + 1), 1 / (i : ℝ)) / 32 := by
    rw [sum_div]
    refine sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by
      rw [mem_Ico] at hi ⊢
      omega) (fun i _ j _ h ↦ by omega) (fun j hj ↦ ?_) (fun i _ ↦ by ring)
    rw [mem_Ico] at hj
    exact ⟨j - 1, mem_Ico.mpr (by omega), by omega⟩
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hratio : (D : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast [m]
    nlinarith
  have hlog := Real.log_le_log (x := (D : ℝ) / 2) (by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD₁
    positivity) hratio
  calc
    T ≤ _ := hT
    _ ≤ Real.log (((m + 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) / 32 :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    _ ≤ (∑ i ∈ Ico l m, 1 / (32 * ((i + 1 : ℕ) : ℝ))) := by
      rw [hshift]
      exact div_le_div_of_nonneg_right (harmonic_lower (by omega) (by omega)) (by norm_num)
    _ ≤ (∑ i ∈ Ico l m, ∑ p ∈ primes (10 ^ i) (10 ^ (i + 1)), 1 / (p : ℝ)) :=
      sum_le_sum (fun i hi ↦ hblocks i (mem_Ico.mp hi).1)
    _ ≤ _ := by
      rw [hsum m hm]
      exact sum_le_sum_of_subset_of_nonneg (primes_mono hpow.le le_rfl) (fun _ _ _ ↦ by positivity)

-- The Euler product estimate is from Erdos420.erdos_420.variants.log_frequently_lt_two.
private lemma geom_sum_le_inv_one_sub (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), r ^ e ≤ (1 - r)⁻¹ := by
  have h1 : 1 - r ≠ 0 := by linarith
  have hpos : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ e ∈ Finset.range (E + 1), r ^ e = 1 - r ^ (E + 1) := by
    have := mul_geom_sum r (E + 1)
    linarith [show (r - 1) * ∑ e ∈ Finset.range (E + 1), r ^ e =
      -((1 - r) * ∑ e ∈ Finset.range (E + 1), r ^ e) by ring]
  rw [inv_eq_one_div, le_div_iff₀ hpos, mul_comm, hsum]
  have : 0 ≤ r ^ (E + 1) := pow_nonneg hr0 _
  linarith

private lemma sum_smooth_rpow_le (M : ℕ) (S : Finset ℕ) (α : ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hα : 0 < α) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ S), (m : ℝ) ^ (-α) ≤
      ∏ p ∈ S, (1 - (p : ℝ) ^ (-α))⁻¹ := by
  let E := Nat.log 2 M + 1
  -- Induction on S: for any S' of primes, ∑_{m ∈ Icc 1 M, pf ⊆ S'} m^(-α) ≤ ∏_{p ∈ S'} ∑_{e ≤ E} p^(-α*e)
  have hmain : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ T), (m : ℝ) ^ (-α) ≤
        ∏ p ∈ T, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (-α)) ^ e := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      have hsub : (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, imp_false] at hm
        rw [Finset.mem_singleton]
        by_contra hm1
        have hgt : 1 < m := by omega
        obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hgt.ne'
        exact hm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
      calc
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ (∅ : Finset ℕ)), (m : ℝ) ^ (-α)
          ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 1 := by simp
    | insert q T hqT ih =>
      intro hT
      have hq_prime : q.Prime := hT q (Finset.mem_insert_self q T)
      have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert hqT]
      let A := (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ insert q T)
      let B := (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ T)
      -- Each m ∈ A factors uniquely as q^e * u where e = m.factorization q ≤ E and u ∈ B
      have hsub : A ⊆ (Finset.range (E + 1) ×ˢ B).image (fun x : ℕ × ℕ => q ^ x.1 * x.2) := by
        intro m hm
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hm
        let e := m.factorization q
        have hpow_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
        let u := m / q ^ e
        have hm_eq : q ^ e * u = m := Nat.mul_div_cancel' hpow_dvd
        have he_le : e ≤ E := by
          have h2 : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq_prime.two_le e
          have hqM : q ^ e ≤ M := (Nat.le_of_dvd (by omega) hpow_dvd).trans hm.1.2
          have h2M : 2 ^ e ≤ M := h2.trans hqM
          have : e ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2M
          omega
        have hu_mem : u ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_Icc]
          have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (pow_pos hq_prime.pos e)
          have hu_le : u ≤ M := (Nat.div_le_self m _).trans hm.1.2
          refine ⟨⟨hu_pos, hu_le⟩, fun p hp => ?_⟩
          have hp_m : p ∈ m.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpow_dvd) (by omega) hp
          have hp_ins := hm.2 p hp_m
          rw [Finset.mem_insert] at hp_ins
          rcases hp_ins with hpq | hpT
          · exfalso
            have hqu : q ∣ u := hpq ▸ Nat.dvd_of_mem_primeFactors hp
            have hqe1 : q ^ (e + 1) ∣ m := by
              rw [pow_succ, ← hm_eq]
              exact Nat.mul_dvd_mul_left (q ^ e) hqu
            have hle_e := (hq_prime.pow_dvd_iff_le_factorization (by omega)).mp hqe1
            omega
          · exact hpT
        exact Finset.mem_image.mpr ⟨(e, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hu_mem⟩, hm_eq⟩
      have hsum_img :
          ∑ m ∈ (Finset.range (E + 1) ×ˢ B).image (fun x : ℕ × ℕ => q ^ x.1 * x.2), (m : ℝ) ^ (-α) ≤
            ∑ x ∈ Finset.range (E + 1) ×ˢ B, ((q ^ x.1 * x.2 : ℕ) : ℝ) ^ (-α) :=
        Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      calc
        ∑ m ∈ A, (m : ℝ) ^ (-α)
          ≤ ∑ m ∈ (Finset.range (E + 1) ×ˢ B).image (fun x : ℕ × ℕ => q ^ x.1 * x.2), (m : ℝ) ^ (-α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ x ∈ Finset.range (E + 1) ×ˢ B, ((q ^ x.1 * x.2 : ℕ) : ℝ) ^ (-α) := hsum_img
        _ = (∑ e ∈ Finset.range (E + 1), ((q : ℝ) ^ (-α)) ^ e) * (∑ u ∈ B, (u : ℝ) ^ (-α)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu_pos : (0 : ℝ) < (u : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
            push_cast
            rw [Real.mul_rpow (pow_nonneg hq_pos.le e) hu_pos.le]
            congr 1
            rw [← Real.rpow_natCast (q : ℝ) e, ← Real.rpow_mul hq_pos.le,
                ← Real.rpow_natCast ((q : ℝ) ^ (-α)) e, ← Real.rpow_mul hq_pos.le, mul_comm]
        _ ≤ (∑ e ∈ Finset.range (E + 1), ((q : ℝ) ^ (-α)) ^ e) *
            ∏ p ∈ T, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (-α)) ^ e := by
            exact mul_le_mul_of_nonneg_left (ih hT_prime) (Finset.sum_nonneg fun _ _ => by positivity)
  refine (hmain S hS).trans (Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) ?_)
  intro p hp
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hr1 : (p : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hα)
  exact geom_sum_le_inv_one_sub _ (by positivity) hr1 E

private lemma eventually_log_pow_le (m : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, (Real.log t)^m ≤ c * t ^ r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (m : ℝ) hr).bound hc,
    eventually_ge_atTop (1 : ℝ)] with t ht ht₁
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg ht₁) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
  exact ht

private def smooth (N y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ≤ y)

private lemma smooth_bound {N y : ℕ} (hN : 0 < N) (hy : 0 < y)
    {α : ℝ} (ha : 1 / 2 ≤ α) (ha' : α ≤ 1) :
    ((smooth N y).card : ℝ) ≤ (N : ℝ)^α *
      Real.exp (4 * ((y : ℝ) ^ (1 - α) * (1 + Real.log y))) := by
  have ha₀ : 0 < α := by linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hS (p : ℕ) (hp : p ∈ Nat.primesLE y) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have heq : smooth N y = (Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ Nat.primesLE y) := by
    ext n
    simp only [smooth, mem_filter, Nat.mem_primesLE]
    exact and_congr_right (fun _ ↦ ⟨fun h p hp ↦ ⟨h p hp, Nat.prime_of_mem_primeFactors hp⟩,
      fun h p hp ↦ (h p hp).1⟩)
  have heuler := sum_smooth_rpow_le N (Nat.primesLE y) α hS ha₀
  rw [← heq] at heuler
  have hprod :
      (∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)^(-α))⁻¹) ≤
        Real.exp (∑ p ∈ Nat.primesLE y, 4 * (p : ℝ)^(-α)) := by
    rw [Real.exp_sum]
    refine prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    all_goals
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      have hpow : (p : ℝ) ^ (-α) ≤ 3 / 4 := by
        calc
          _ ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
          _ ≤ (4 / 3 : ℝ)⁻¹ := by
            refine inv_anti₀ (by norm_num) ?_
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            linarith
          _ = _ := by norm_num
    · exact inv_nonneg.mpr (by linarith)
    · set r := (p : ℝ)^(-α) with hr
      have hr₀ : 0 ≤ r := by positivity
      have hden : 0 < 1 - r := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hden]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4 * r)) hden.le
      nlinarith [mul_nonneg hr₀ (show 0 ≤ 3 - 4 * r by linarith)]
  have hs :
      (∑ p ∈ Nat.primesLE y, (p : ℝ)^(-α)) ≤ (y : ℝ) ^ (1 - α) * (1 + Real.log y) := by
    rw [mul_comm ((y : ℝ) ^ (1 - α))]
    calc
      _ ≤ ∑ p ∈ Nat.primesLE y, (1 / (p : ℝ)) * (y : ℝ) ^ (1 - α) := by
        apply sum_le_sum
        intro p hp
        have hp₀ : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
        have hp_y : (p : ℝ) ≤ y := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
        calc
          _ = (1 / (p : ℝ)) * (p : ℝ) ^ (1 - α) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp₀]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp₀.le hp_y (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 y) ?_ (fun _ _ _ ↦ by positivity)).trans
          (harmonic_upper hy)
        intro p hp
        exact mem_Icc.mpr ⟨(hS p hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
  calc
    _ ≤ (N : ℝ)^α * ∑ m ∈ smooth N y, (m : ℝ)^(-α) := by
      have hcard : ((smooth N y).card : ℝ) = ∑ _m ∈ smooth N y, (1 : ℝ) := by
        simp
      rw [hcard, Finset.mul_sum]
      apply sum_le_sum
      intro m hm
      obtain ⟨hm₀, hmN⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      calc
        (1 : ℝ) = (m : ℝ)^α * (m : ℝ)^(-α) := by
          rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hmR.le (by exact_mod_cast hmN) ha₀.le)
          (by positivity)
    _ ≤ (N : ℝ)^α * (∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)^(-α))⁻¹) :=
      mul_le_mul_of_nonneg_left heuler (by positivity)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (by positivity)
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by norm_num))

private lemma smooth_sparse (C E : ℕ) (hC : 1 ≤ C) (hE : 1 ≤ E) :
    ∀ᶠ z : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → (y : ℝ) ≤ (Real.log z)^E →
      ((smooth (C * z) y).card : ℝ) ≤ (z : ℝ) / (100 * Real.log z) := by
  let α : ℝ := 1 - 1 / (4 * (E : ℝ))
  have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hα : (1 : ℝ) / 2 ≤ α := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ 4 * E by linarith)
    dsimp [α]
    linarith
  let ε : ℝ := (1 - α) / 2
  have hε : 0 < ε := by
    have h : 0 < 1 / (4 * (E : ℝ)) := by positivity
    dsimp [ε, α]
    linarith
  have hα' : α ≤ 1 := by dsimp [ε] at hε; linarith
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hcoeff : 0 < 1 / (100 * (C : ℝ)^α) :=
    one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hCR _))
  filter_upwards [eventually_ge_atTop (2 : ℕ), log_nat_tendsto.eventually_ge_atTop 1,
    log_nat_tendsto.eventually (eventually_log_pow_le 1 (r := 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1)),
    log_nat_tendsto.eventually_ge_atTop ((4 * (1 + (E : ℝ)) / ε)^2),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_le 1 hε hcoeff)] with
    z hz ht htlog htbig hzlog y hy hybound
  let t := Real.log (z : ℝ)
  have ht₀ : 0 < t := by dsimp [t]; linarith
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hy₀ : (0 : ℝ) < y := by exact_mod_cast hy
  have hlogy : Real.log (y : ℝ) ≤ E * Real.log t := by
    have h := Real.log_le_log hy₀ hybound
    rwa [Real.log_pow] at h
  have hypow : (y : ℝ) ^ (1 - α) ≤ t ^ (1 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow hy₀.le hybound (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀.le]
    congr 1
    dsimp [α]
    field_simp
    ring
  have hsqrt : 4 * (1 + (E : ℝ)) / ε ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) ht₀.le]
    exact htbig
  have hrpow : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = Real.sqrt t := by
    rw [← Real.rpow_add ht₀, Real.sqrt_eq_rpow]
    norm_num
  have hlogplus : 1 + Real.log (y : ℝ) ≤ (1 + (E : ℝ)) * t ^ (1 / 4 : ℝ) := by
    have ht' : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have hlogt : Real.log t ≤ t ^ (1 / 4 : ℝ) := by simpa using htlog
    nlinarith [mul_le_mul_of_nonneg_left hlogt (show (0 : ℝ) ≤ E by positivity)]
  have hgrowth : 4 * ((y : ℝ) ^ (1 - α) * (1 + Real.log y)) ≤ ε * t := by
    calc
      _ ≤ 4 * (t ^ (1 / 4 : ℝ) * ((1 + (E : ℝ)) * t ^ (1 / 4 : ℝ))) := by
        gcongr
      _ = 4 * (1 + (E : ℝ)) * Real.sqrt t := by rw [← hrpow]; ring
      _ ≤ (ε * Real.sqrt t) * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hε] at hsqrt; linarith)
          (Real.sqrt_nonneg _)
      _ = ε * t := by rw [mul_assoc, Real.mul_self_sqrt ht₀.le]
  have hαε : α + ε = 1 - ε := by dsimp [ε]; ring
  have hzlog' : Real.log (z : ℝ) ≤ 1 / (100 * (C : ℝ)^α) * (z : ℝ)^ε := by
    simpa using hzlog
  have hsplit : (z : ℝ) ^ (1 - ε) * (z : ℝ)^ε = z := by
    rw [← Real.rpow_add hz₀, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ ((C * z : ℕ) : ℝ)^α * Real.exp (4 * ((y : ℝ) ^ (1 - α) * (1 + Real.log y))) :=
      smooth_bound (Nat.mul_pos hC (by omega)) hy hα hα'
    _ ≤ ((C * z : ℕ) : ℝ)^α * (z : ℝ)^ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_def_of_pos hz₀]
      exact Real.exp_le_exp.mpr (by simpa [t, mul_comm] using hgrowth)
    _ = (C : ℝ)^α * (z : ℝ) ^ (1 - ε) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_assoc,
        ← Real.rpow_add hz₀, hαε]
    _ ≤ _ := by
      rw [le_div_iff₀ (show 0 < 100 * Real.log (z : ℝ) from mul_pos (by norm_num) ht₀)]
      have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 100) (Real.rpow_pos_of_pos hCR α))).mp
        (show Real.log (z : ℝ) ≤ (z : ℝ)^ε / (100 * (C : ℝ)^α) by
          simpa [div_eq_mul_inv, mul_comm] using hzlog')
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (z : ℝ)^(1 - ε) by positivity)
      calc
        _ = (z : ℝ) ^ (1 - ε) * (Real.log (z : ℝ) * (100 * (C : ℝ)^α)) := by ring
        _ ≤ _ := h'.trans_eq hsplit

private def survivors (N y Q : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n ↦ ∀ q ∈ primes y Q, ¬ q ∣ n)

private lemma survivors_card {C z y : ℕ} :
    (survivors (C * z) y (z / 4)).card ≤
      (smooth (C * z) y).card + 4 * C * (C * z).primeCounting := by
  let V := (Icc 1 (4 * C) ×ˢ Nat.primesLE (C * z)).image (fun x ↦ x.1 * x.2)
  have hsub : survivors (C * z) y (z / 4) ⊆ smooth (C * z) y ∪ V := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
    by_cases h : ∀ p ∈ n.primeFactors, p ≤ y
    · exact mem_union_left _ (mem_filter.mpr ⟨hn₁, h⟩)
    push Not at h
    obtain ⟨p, hp, hyp⟩ := h
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpz : z / 4 < p := by
      by_contra! hle
      exact hn₂ p (mem_primes.mpr ⟨hyp, hle, hpP⟩) hpd
    have hz4 : z ≤ 4 * p := by omega
    obtain ⟨d, hd⟩ := hpd
    have hdpos : 0 < d := by
      by_contra! h'
      have hd' : d = 0 := by omega
      simp [hd'] at hd
      exact (Nat.ne_of_gt (mem_Icc.mp hn₁).1) hd
    have hmul : d * p ≤ C * z := by
      rw [mul_comm, ← hd]
      exact (mem_Icc.mp hn₁).2
    have hdp : d * p ≤ (4 * C) * p := by
      refine hmul.trans ((Nat.mul_le_mul_left C hz4).trans_eq ?_)
      ring
    have hdle : d ≤ 4 * C := Nat.le_of_mul_le_mul_right hdp hpP.pos
    have hpbound : p ≤ C * z := (Nat.le_of_dvd (mem_Icc.mp hn₁).1 ⟨d, hd⟩).trans
      (mem_Icc.mp hn₁).2
    exact mem_union_right _ (mem_image.mpr ⟨(d, p), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hdpos, hdle⟩, Nat.mem_primesLE.mpr ⟨hpbound, hpP⟩⟩,
      by rw [mul_comm, ← hd]⟩)
  have hV : V.card ≤ 4 * C * (C * z).primeCounting := by
    refine card_image_le.trans_eq ?_
    rw [card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc]
    simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hV _))

private def safeResidue (b : Finset ℕ) (k H q r : ℕ) : Prop :=
  ∀ j ∈ b, r ≠ (H + k * j) % q

private lemma center_safe {b : Finset ℕ} {k H B q : ℕ} (hk : 0 < k)
    (hb : ∀ j ∈ b, 0 < j) (hbB : ∀ j ∈ b, k * j ≤ B) (hq : B < q) :
    safeResidue b k H q (H % q) := by
  intro j hj he
  have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right H (k * j))).mp
    (show H ≡ H + k * j [MOD q] from he)
  rw [Nat.add_sub_cancel_left] at hd
  exact (not_le_of_gt (hbB j hj |>.trans_lt hq)) (Nat.le_of_dvd (Nat.mul_pos hk (hb j hj)) hd)

private lemma card_primeFactors_le_log (n : ℕ) (hn : 0 < n) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := (prod_const 2).symm
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma bad_residues_card {b P : Finset ℕ} {k H B N s : ℕ}
    (hN : H + B + 1 ≤ N) (hs : s ≤ H + B + 1)
    (hbB : ∀ j ∈ b, k * j ≤ B) (hsb : ∀ j ∈ b, s ≠ H + k * j)
    (hp : ∀ q ∈ P, q.Prime) :
    (P.filter (fun q ↦ ¬ safeResidue b k H q (s % q))).card ≤ b.card * Nat.log 2 N := by
  let d (j : ℕ) := max s (H + k * j) - min s (H + k * j)
  have hd (j : ℕ) (hj : j ∈ b) : 0 < d j ∧ d j ≤ N := by
    have hb := hbB j hj
    have hne := hsb j hj
    dsimp [d]
    omega
  have hsub : (P.filter (fun q ↦ ¬ safeResidue b k H q (s % q))) ⊆
      b.biUnion (fun j ↦ (d j).primeFactors) := by
    intro q hq
    have hh := (mem_filter.mp hq).2
    unfold safeResidue at hh
    push Not at hh
    obtain ⟨j, hj, he⟩ := hh
    have hdvd : q ∣ d j := by
      rcases le_total s (H + k * j) with h | h
      · simpa [d, max_eq_right h, min_eq_left h] using (Nat.modEq_iff_dvd' h).mp he
      · simpa [d, max_eq_left h, min_eq_right h] using (Nat.modEq_iff_dvd' h).mp
          (show H + k * j ≡ s [MOD q] from he.symm)
    exact mem_biUnion.mpr ⟨j, hj, (hp q (mem_filter.mp hq).1).mem_primeFactors hdvd (hd j hj).1.ne'⟩
  calc
    _ ≤ (b.biUnion (fun j ↦ (d j).primeFactors)).card := card_le_card hsub
    _ ≤ ∑ j ∈ b, (d j).primeFactors.card := card_biUnion_le
    _ ≤ _ := by
      simpa only [Nat.nsmul_eq_mul] using sum_le_card_nsmul b (fun j ↦ (d j).primeFactors.card)
        (Nat.log 2 N) (fun j hj ↦
          (card_primeFactors_le_log _ (hd j hj).1).trans (Nat.log_mono_right (hd j hj).2))

private lemma max_safe_fiber (U : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (safe : ℕ → Prop) (hV : ∃ r < q, safe r) (w : ℕ → ℝ) (hw : ∀ s ∈ U, 0 ≤ w s) :
    ∃ r < q, safe r ∧
      (∑ s ∈ U with safe (s % q), w s) / q ≤ ∑ s ∈ U with s % q = r, w s := by
  classical
  let V := (range q).filter safe
  obtain ⟨r₀, hr₀, hs₀⟩ := hV
  have hV' : V.Nonempty := ⟨r₀, mem_filter.mpr ⟨mem_range.mpr hr₀, hs₀⟩⟩
  let f (r : ℕ) := ∑ s ∈ U with s % q = r, w s
  obtain ⟨r, hr, hm⟩ := exists_max_image V f hV'
  have hr' := mem_filter.mp hr
  have hsum : (∑ r ∈ V, f r) = ∑ s ∈ U with safe (s % q), w s := by
    dsimp only [f]
    rw [sum_fiberwise_eq_sum_filter]
    simp [V, Nat.mod_lt _ hq]
  have hCard : V.card ≤ q := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnon : 0 ≤ f r := sum_nonneg (fun s hs ↦ hw s (mem_filter.mp hs).1)
  refine ⟨r, mem_range.mp hr'.1, hr'.2, ?_⟩
  rw [← hsum, div_le_iff₀ hqR]
  calc
    _ ≤ (V.card : ℝ) * f r := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hm
    _ ≤ f r * q := by
      rw [mul_comm (f r)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hnon

private lemma sieve_with_protection (U P : Finset ℕ) (safe : ℕ → ℕ → Prop)
    (hv : ∀ q ∈ P, ∃ r < q, safe q r) :
    ∃ r : ℕ → ℕ, (∀ q ∈ P, r q < q ∧ safe q (r q)) ∧
      ((U.filter (fun s ↦ ∀ q ∈ P, s % q ≠ r q)).card : ℝ) ≤
        ∑ s ∈ U, Real.exp (-∑ q ∈ P, if safe q (s % q) then 1 / (q : ℝ) else 0) := by
  classical
  induction P using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert q P hqP ih =>
    have hvq := hv q (mem_insert_self _ _)
    have hq : 0 < q := by obtain ⟨_, h, _⟩ := hvq; omega
    let w (s : ℕ) := Real.exp (-∑ p ∈ P, if safe p (s % p) then 1 / (p : ℝ) else 0)
    obtain ⟨r, hrq, hsr, hcover⟩ := max_safe_fiber U hq (safe q) hvq w (fun s _ ↦ (Real.exp_pos _).le)
    let U' := U.filter (fun s ↦ s % q ≠ r)
    obtain ⟨r', hsafe, hrem⟩ := ih U' (fun p hp ↦ hv p (mem_insert_of_mem hp))
    refine ⟨fun p ↦ if p = q then r else r' p, ?_, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simpa using And.intro hrq hsr
      · simpa [show p ≠ q from fun h ↦ hqP (h ▸ hp)] using hsafe p hp
    have hf :
        (U.filter (fun s ↦ ∀ p ∈ insert q P, s % p ≠ if p = q then r else r' p)) =
          U'.filter (fun s ↦ ∀ p ∈ P, s % p ≠ r' p) := by
      ext s
      simp only [U', mem_filter, mem_insert]
      constructor
      · intro ⟨hs, hall⟩
        refine ⟨⟨hs, by simpa using hall q (Or.inl rfl)⟩, fun p hp ↦ ?_⟩
        simpa [show p ≠ q from fun h ↦ hqP (h ▸ hp)] using hall p (Or.inr hp)
      · rintro ⟨⟨hs, hn⟩, hall⟩
        refine ⟨hs, fun p hp ↦ ?_⟩
        rcases hp with rfl | hp
        · simpa using hn
        · simpa [show p ≠ q from fun h ↦ hqP (h ▸ hp)] using hall p hp
    rw [hf]
    refine hrem.trans ?_
    change (∑ s ∈ U', w s) ≤ _
    have hdiff : (∑ s ∈ U', w s) + (∑ s ∈ U with s % q = r, w s) = ∑ s ∈ U, w s :=
      (add_comm _ _).trans (sum_filter_add_sum_filter_not U (fun s ↦ s % q = r) w)
    simp_rw [sum_insert hqP, neg_add, Real.exp_add]
    change _ ≤ ∑ s ∈ U, Real.exp (-(if safe q (s % q) then 1 / (q : ℝ) else 0)) * w s
    let f (s : ℕ) := if safe q (s % q) then 1 / (q : ℝ) else 0
    have hmain : (∑ s ∈ U', w s) ≤ ∑ s ∈ U, (1 - f s) * w s := by
      have hsum : (∑ s ∈ U, f s * w s) = (∑ s ∈ U with safe q (s % q), w s) / q := by
        rw [sum_div, sum_filter]
        apply sum_congr rfl
        intro s _
        by_cases h : safe q (s % q)
        · simp only [f, if_pos h]
          ring
        · simp [f, h]
      have heq : (∑ s ∈ U, (1 - f s) * w s) = (∑ s ∈ U, w s) - ∑ s ∈ U, f s * w s := by
        simp only [sub_mul, one_mul, sum_sub_distrib]
      rw [heq, hsum]
      linarith
    refine hmain.trans (sum_le_sum (fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    linarith [Real.add_one_le_exp (-f s)]

private lemma assign_distinct (U P : Finset ℕ) (D : ℕ) (safe : ℕ → ℕ → Prop)
    (hcard : U.card + D ≤ P.card)
    (hbad : ∀ s ∈ U, (P.filter (fun q ↦ ¬ safe q (s % q))).card ≤ D) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑U : Set ℕ) ∧ ∀ s ∈ U, f s ∈ P ∧ safe (f s) (s % f s) := by
  classical
  induction U using Finset.induction_on generalizing P with
  | empty => exact ⟨id, by simp [Set.InjOn]⟩
  | insert s U hs ih =>
    have hex : (P.filter (fun q ↦ safe q (s % q))).Nonempty := by
      apply card_pos.mp
      have h := card_filter_add_card_filter_not (s := P) (fun q ↦ safe q (s % q))
      have h' := hbad s (mem_insert_self _ _)
      rw [card_insert_of_notMem hs] at hcard
      omega
    obtain ⟨q, hq⟩ := hex
    obtain ⟨hqP, hqs⟩ := mem_filter.mp hq
    have hcap : U.card + D ≤ (P.erase q).card := by
      rw [card_erase_of_mem hqP, card_insert_of_notMem hs] at *
      omega
    obtain ⟨f, hfinj, hf⟩ := ih (P.erase q) hcap (fun t ht ↦
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hbad t (mem_insert_of_mem ht)))
    let g (t : ℕ) := if t = s then q else f t
    have hfg {t : ℕ} (ht : t ∈ U) : g t = f t := by
      have h : t ≠ s := fun he ↦ hs (he ▸ ht)
      simp [g, h]
    have hg : g s = q := by simp [g]
    refine ⟨g, ?_, ?_⟩
    · intro i hi j hj he
      change i ∈ insert s U at hi
      change j ∈ insert s U at hj
      rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
      · exact hi.trans hj.symm
      · rw [hi, hg, hfg hj] at he
        exact False.elim ((mem_erase.mp (hf j hj).1).1 he.symm)
      · rw [hj, hfg hi, hg] at he
        exact False.elim ((mem_erase.mp (hf i hi).1).1 he)
      · exact hfinj hi hj (by rwa [hfg hi, hfg hj] at he)
    · intro t ht
      rcases mem_insert.mp ht with h | ht
      · rw [h, hg]
        exact ⟨hqP, hqs⟩
      · rw [hfg ht]
        exact ⟨(mem_erase.mp (hf t ht).1).2, (hf t ht).2⟩

private lemma cover_offsets {b : Finset ℕ} {k H B C z L y : ℕ} {A T : ℝ}
    (hk : 0 < k) (hb : ∀ j ∈ b, 0 < j) (hbB : ∀ j ∈ b, k * j ≤ B)
    (hN : H + B + 1 ≤ C * z) (hBL : B ≤ L) (hL : 0 < L)
    (hLy : L ≤ y) (hyz : y ≤ z / 4)
    (hcap : ((survivors (C * z) y (z / 4)).card : ℝ) + (B + 2 : ℝ) ≤ A)
    (hsmall : T ≤ ∑ q ∈ primes L y, 1 / (q : ℝ))
    (hbad : ((b.card * Nat.log 2 (C * z) : ℕ) : ℝ) / L ≤ 1)
    (hlarge : A * Real.exp (1 - T) + ((b.card * Nat.log 2 (C * z) : ℕ) : ℝ) ≤
      ((primes (z / 4) z).card : ℝ)) :
    ∃ r : ℕ → ℕ,
      (∀ q ∈ primes L z, r q < q ∧ safeResidue b k H q (r q)) ∧
      ∀ s ≤ H + B + 1, (∀ j ∈ b, s ≠ H + k * j) →
        ∃ q ∈ primes L z, s % q = r q := by
  let S := primes L y
  let P := primes (z / 4) z
  let U := (((survivors (C * z) y (z / 4)).image (H - ·)) ∪ Icc H (H + B + 1)).filter
    (fun s ↦ s ≤ H + B + 1 ∧ ∀ j ∈ b, s ≠ H + k * j)
  let safe := safeResidue b k H
  let D := b.card * Nat.log 2 (C * z)
  have hz4 : z / 4 ≤ z := Nat.div_le_self _ _
  have hv : ∀ q ∈ S, ∃ r < q, safe q r := by
    intro q hq
    have h := mem_primes.mp hq
    exact ⟨H % q, Nat.mod_lt _ h.2.2.pos, center_safe hk hb hbB (hBL.trans_lt h.1)⟩
  have hUc : (U.card : ℝ) ≤ A := by
    have h : U.card ≤ (survivors (C * z) y (z / 4)).card + (B + 2) := by
      refine (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans ?_)
      have hI : (Icc H (H + B + 1)).card = B + 2 := by rw [Nat.card_Icc]; omega
      rw [hI]
      exact Nat.add_le_add_right card_image_le _
    exact (by exact_mod_cast h : (U.card : ℝ) ≤ _).trans hcap
  have hbadcard (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) (s : ℕ) (hs : s ∈ U) :
      (F.filter (fun q ↦ ¬ safe q (s % q))).card ≤ D :=
    bad_residues_card hN (mem_filter.mp hs).2.1 hbB (mem_filter.mp hs).2.2 hF
  have hgood (s : ℕ) (hs : s ∈ U) :
      T - 1 ≤ ∑ q ∈ S, if safe q (s % q) then 1 / (q : ℝ) else 0 := by
    have hdiff : (∑ q ∈ S, if safe q (s % q) then 1 / (q : ℝ) else 0) +
        (∑ q ∈ S with ¬ safe q (s % q), 1 / (q : ℝ)) = ∑ q ∈ S, 1 / (q : ℝ) := by
      rw [← sum_filter]
      exact sum_filter_add_sum_filter_not _ _ _
    have hbad' : (∑ q ∈ S with ¬ safe q (s % q), 1 / (q : ℝ)) ≤ 1 := by
      let F := S.filter (fun q ↦ ¬ safe q (s % q))
      have hc : F.card ≤ D := hbadcard S (fun q hq ↦ (mem_primes.mp hq).2.2) s hs
      have hLR : (0 : ℝ) < L := by exact_mod_cast hL
      calc
        _ ≤ ∑ _q ∈ F, 1 / (L : ℝ) := by
          apply sum_le_sum
          intro q hq
          exact one_div_le_one_div_of_le hLR (by exact_mod_cast (mem_primes.mp (mem_filter.mp hq).1).1.le)
        _ = (F.card : ℝ) / L := by rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (D : ℝ) / L := div_le_div_of_nonneg_right (by exact_mod_cast hc) hLR.le
        _ ≤ 1 := hbad
    change T ≤ ∑ q ∈ S, _ at hsmall
    linarith
  obtain ⟨r₁, hr₁, hr₁c⟩ := sieve_with_protection U S safe hv
  let R := U.filter (fun s ↦ ∀ q ∈ S, s % q ≠ r₁ q)
  have hRc : (R.card : ℝ) ≤ A * Real.exp (1 - T) := by
    refine hr₁c.trans ?_
    calc
      _ ≤ ∑ _s ∈ U, Real.exp (1 - T) :=
        sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr (by linarith [hgood s hs])
      _ = (U.card : ℝ) * Real.exp (1 - T) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hUc (Real.exp_pos _).le
  have hRcap : R.card + D ≤ P.card := by
    have h : (R.card : ℝ) + D ≤ P.card := (add_le_add hRc le_rfl).trans hlarge
    exact_mod_cast h
  obtain ⟨f, hfinj, hf⟩ := assign_distinct R P D safe hRcap
    (fun s hs ↦ hbadcard P (fun q hq ↦ (mem_primes.mp hq).2.2) s (mem_filter.mp hs).1)
  let r (q : ℕ) := if q ∈ S then r₁ q else
    if h : ∃ s ∈ R, f s = q then Classical.choose h % q else H % q
  refine ⟨r, ?_, ?_⟩
  · intro q hq
    by_cases hqS : q ∈ S
    · simpa [r, hqS] using hr₁ q hqS
    have h := mem_primes.mp hq
    by_cases hex : ∃ s ∈ R, f s = q
    · have hspec := Classical.choose_spec hex
      have hr := (hf _ hspec.1).2
      rw [hspec.2] at hr
      simpa [r, hqS, hex] using And.intro (Nat.mod_lt (Classical.choose hex) h.2.2.pos) hr
    · simp [r, hqS, hex, Nat.mod_lt _ h.2.2.pos, center_safe hk hb hbB (hBL.trans_lt h.1)]
  intro s hs hsb
  by_cases hm : ∃ q ∈ primes y (z / 4), s % q = H % q
  · obtain ⟨q, hq, he⟩ := hm
    have h := mem_primes.mp hq
    have hqS : q ∉ S := fun hh ↦ (not_le_of_gt h.1) (mem_primes.mp hh).2.1
    have hex : ¬ ∃ t ∈ R, f t = q := by
      rintro ⟨t, ht, he⟩
      exact (not_lt_of_ge h.2.1) ((mem_primes.mp (he ▸ (hf t ht).1)).1)
    exact ⟨q, primes_mono hLy hz4 hq, by simpa [r, hqS, hex] using he⟩
  have hsU : s ∈ U := by
    apply mem_filter.mpr
    refine ⟨?_, hs, hsb⟩
    by_cases hsH : H ≤ s
    · exact mem_union_right _ (mem_Icc.mpr ⟨hsH, hs⟩)
    have hsub : s + (H - s) = H := by omega
    have hd : H - s ∈ survivors (C * z) y (z / 4) := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro q hq hqd
      have hmod := (Nat.modEq_zero_iff_dvd.mpr hqd).symm.add_left s
      rw [add_zero, hsub] at hmod
      exact hm ⟨q, hq, hmod⟩
    exact mem_union_left _ (mem_image.mpr ⟨H - s, hd, by omega⟩)
  by_cases hsmall' : ∃ q ∈ S, s % q = r₁ q
  · obtain ⟨q, hq, he⟩ := hsmall'
    exact ⟨q, primes_mono le_rfl (hyz.trans hz4) hq, by simpa [r, hq] using he⟩
  have hsR : s ∈ R := mem_filter.mpr ⟨hsU, fun q hq he ↦ hsmall' ⟨q, hq, he⟩⟩
  have hq : f s ∈ P := (hf s hsR).1
  have hqS : f s ∉ S := by
    intro h
    exact (not_lt_of_ge ((mem_primes.mp h).2.1.trans hyz)) (mem_primes.mp hq).1
  have hex : ∃ t ∈ R, f t = f s := ⟨s, hsR, rfl⟩
  have he : Classical.choose hex = s :=
    hfinj (Classical.choose_spec hex).1 hsR (Classical.choose_spec hex).2
  exact ⟨f s, primes_mono (hLy.trans hyz) le_rfl hq, by simp [r, hqS, hex, he]⟩

private noncomputable def lowerCut (e z : ℕ) : ℕ := ⌊(Real.log (z : ℝ)) ^ e⌋₊ + 1

private lemma log_pow_le_lowerCut (e z : ℕ) :
    (Real.log (z : ℝ)) ^ e ≤ (lowerCut e z : ℝ) := by
  simpa only [lowerCut, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (Real.log (z : ℝ) ^ e)).le

private lemma lowerCut_tendsto (e : ℕ) (he : 0 < e) :
    Tendsto (lowerCut e) atTop atTop := by
  refine tendsto_atTop.mpr fun n ↦ ?_
  filter_upwards [log_nat_tendsto.eventually_ge_atTop (max 1 (n : ℝ))] with z hz
  have ht := le_trans (le_max_left 1 (n : ℝ)) hz
  have h := pow_le_pow_right₀ ht (show 1 ≤ e by omega)
  have hn : (n : ℝ) ≤ lowerCut e z := (le_trans (le_max_right 1 (n : ℝ)) hz).trans
    ((by simpa using h : Real.log (z : ℝ) ≤ Real.log (z : ℝ)^e).trans (log_pow_le_lowerCut e z))
  exact_mod_cast hn

private lemma smallTop_log_bound (e D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ z : ℕ in atTop, (smallTop D (lowerCut e z) : ℝ) ≤ (Real.log z)^((e + 1) * D) := by
  filter_upwards [log_nat_tendsto.eventually_ge_atTop 20] with z hz
  have h₀ : 0 < lowerCut e z := by simp [lowerCut]
  have hbound : (lowerCut e z : ℝ) ≤ (Real.log (z : ℝ))^e + 1 := by
    unfold lowerCut
    push_cast
    gcongr
    exact Nat.floor_le (pow_nonneg (by linarith) _)
  have hpow : 1 ≤ (Real.log (z : ℝ))^e := one_le_pow₀ (by linarith)
  have hmul : (10 : ℝ) * (lowerCut e z : ℝ) ≤ (Real.log (z : ℝ))^(e + 1) := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ (Real.log (z : ℝ))^e by positivity)
    linarith
  calc
    _ ≤ ((10 : ℝ) * (lowerCut e z : ℝ))^D := by
      exact_mod_cast (smallTop_bounds hD h₀).2
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hmul _

private lemma log_of_mul_eventually {C : ℕ} (hC : 1 ≤ C) :
    ∀ᶠ z : ℕ in atTop, (Nat.log 2 (C * z) : ℝ) ≤ 4 * Real.log (z : ℝ) := by
  filter_upwards [log_nat_tendsto.eventually_ge_atTop (Real.log (C : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with z hz hz₂
  have hC₀ : (0 : ℝ) < C := by exact_mod_cast hC
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hpow : (2 : ℝ) ^ (Nat.log 2 (C * z)) ≤ (C : ℝ) * z := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.mul_ne_zero (by omega : C ≠ 0) (by omega : z ≠ 0))
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul hC₀.ne' hz₀.ne'] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ Nat.log 2 (C * z) by positivity)]

private lemma bad_count_eventually (C e J : ℕ) (hC : 1 ≤ C) (he : 2 ≤ e) :
    ∀ᶠ z : ℕ in atTop, (((J * Nat.log 2 (C * z) : ℕ) : ℝ) / lowerCut e z ≤ 1) ∧
      ((J * Nat.log 2 (C * z) : ℕ) : ℝ) ≤ (z : ℝ) / (64 * Real.log z) := by
  have hc : 0 < (1 : ℝ) / (256 * ((J : ℝ) + 1)) := by positivity
  filter_upwards [log_of_mul_eventually hC,
    log_nat_tendsto.eventually_ge_atTop (4 * ((J : ℝ) + 1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_le 2 (r := 1) (by norm_num) hc)] with
    z hlog hz hzpow
  have hlog₀ : 0 < Real.log (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hlog₁ : 1 ≤ Real.log (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hD : ((J * Nat.log 2 (C * z) : ℕ) : ℝ) ≤ 4 * (J : ℝ) * Real.log z := by
    push_cast
    calc _ ≤ (J : ℝ) * (4 * Real.log z) := mul_le_mul_of_nonneg_left hlog (by positivity)
         _ = _ := by ring
  have hL : (0 : ℝ) < lowerCut e z := by unfold lowerCut; positivity
  constructor
  · rw [div_le_iff₀ hL, one_mul]
    refine hD.trans ?_
    calc
      _ ≤ (Real.log (z : ℝ))^2 := by
        have h := mul_le_mul_of_nonneg_right hz hlog₀.le
        nlinarith
      _ ≤ Real.log (z : ℝ)^e := pow_le_pow_right₀ hlog₁ he
      _ ≤ _ := log_pow_le_lowerCut e z
  · rw [le_div_iff₀ (show 0 < 64 * Real.log (z : ℝ) by positivity)]
    rw [Real.rpow_one, one_div, inv_mul_eq_div] at hzpow
    have h := (le_div_iff₀ (show 0 < 256 * ((J : ℝ) + 1) by positivity)).mp hzpow
    calc
      _ ≤ 4 * (J : ℝ) * Real.log z * (64 * Real.log z) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ = (Real.log (z : ℝ))^2 * (256 * (J : ℝ)) := by ring
      _ ≤ (Real.log (z : ℝ))^2 * (256 * ((J : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ _ := h

private lemma eventual_cover (C e : ℕ) (hC : 1 ≤ C) (he : 2 ≤ e)
    (b : Finset ℕ) (k B : ℕ) (hk : 0 < k) (hb : ∀ j ∈ b, 0 < j) (hbB : ∀ j ∈ b, k * j ≤ B) :
    ∀ᶠ z : ℕ in atTop, ∀ H : ℕ, H + B + 1 ≤ C * z →
      ∃ r : ℕ → ℕ,
        (∀ q ∈ primes (lowerCut e z) z, r q < q ∧ safeResidue b k H q (r q)) ∧
        ∀ s ≤ H + B + 1, (∀ j ∈ b, s ≠ H + k * j) →
          ∃ q ∈ primes (lowerCut e z) z, s % q = r q := by
  let A : ℝ := 8 * (C : ℝ)^2 + 2
  have hA : 0 < A := by dsimp [A]; positivity
  let T := 1 + Real.log (64 * A)
  obtain ⟨D, hD, hsum⟩ := small_reciprocals T
  let E := (e + 1) * D
  have hE : 1 ≤ E := Nat.mul_pos (by omega) hD
  have ht := lowerCut_tendsto e (by omega)
  have hCz : Tendsto (fun z : ℕ ↦ C * z) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun z hz ↦ hz.trans ?_⟩
    simpa using Nat.mul_le_mul_right z hC
  have hyLog := smallTop_log_bound e D hD
  have hyz' := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_pow_le E (r := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4))
  have hB := tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_le 1 (r := 1)
    (by norm_num) (show (0 : ℝ) < 1 / ((B : ℝ) + 2) by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop B, ht.eventually hsum,
    hyLog, hyz', smooth_sparse C E hC hE, hCz.eventually prime_upper, theta_lower, hB,
    bad_count_eventually C e b.card hC he] with z hz hBL hsumz hylog hyzR hsm hpi hθ hBz hbad H hH
  let L := lowerCut e z
  let y := smallTop D L
  have hL : 0 < L := by simp [L, lowerCut]
  have hLy := (smallTop_bounds hD hL).1
  have hyz : y ≤ z / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (4 : ℕ))).mpr
    have h : (y : ℝ) * 4 ≤ z := by
      have h' : (y : ℝ) ≤ 1 / 4 * (z : ℝ) := by
        simpa [Real.rpow_one] using (hylog.trans hyzR : (y : ℝ) ≤ _)
      calc
        _ ≤ (1 / 4 * (z : ℝ)) * 4 := mul_le_mul_of_nonneg_right h' (by norm_num)
        _ = _ := by ring
    exact_mod_cast h
  have hzpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hCzR : (z : ℝ) ≤ ((C * z : ℕ) : ℝ) := by
    exact_mod_cast (show z ≤ C * z by simpa using Nat.mul_le_mul_right z hC)
  have hzR : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hlogCz := Real.log_le_log hzR hCzR
  have hpi' : ((C * z).primeCounting : ℝ) ≤ 2 * (C : ℝ) * (z : ℝ) / Real.log z := by
    refine hpi.trans ?_
    push_cast
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hzpos (by simpa only [Nat.cast_mul] using hlogCz)
  have hsurv : ((survivors (C * z) y (z / 4)).card : ℝ) ≤
      (z : ℝ) / (100 * Real.log z) + (4 * (C : ℝ)) * (2 * C * z / Real.log z) := by
    refine (by exact_mod_cast (survivors_card (C := C) (z := z) (y := y)) :
      ((survivors (C * z) y (z / 4)).card : ℝ) ≤
        (smooth (C * z) y).card + 4 * C * ((C * z).primeCounting : ℝ)).trans ?_
    exact add_le_add (hsm y (by omega) hylog) (mul_le_mul_of_nonneg_left hpi' (by positivity))
  have hB' : (B : ℝ) + 2 ≤ (z : ℝ) / Real.log z := by
    rw [le_div_iff₀ hzpos]
    have h := (le_div_iff₀ (show (0 : ℝ) < B + 2 by positivity)).mp (show
        Real.log (z : ℝ) ≤ (z : ℝ) / ((B : ℝ) + 2) by simpa [div_eq_mul_inv, mul_comm] using hBz)
    simpa [mul_comm] using h
  have hAcap : ((survivors (C * z) y (z / 4)).card : ℝ) + (B + 2 : ℝ) ≤ A * (z / Real.log z) := by
    have h := add_le_add hsurv hB'
    dsimp [A]
    have hnon : 0 ≤ (z : ℝ) / Real.log z := div_nonneg hzR.le hzpos.le
    rw [show (z : ℝ) / (100 * Real.log z) = (z / Real.log z) / 100 by ring] at h
    linarith [show (4 * (C : ℝ)) * (2 * C * z / Real.log z) =
      8 * (C : ℝ)^2 * (z / Real.log z) by ring]
  have hcap : (A * ((z : ℝ) / Real.log z)) * Real.exp (1 - T) +
      ((b.card * Nat.log 2 (C * z) : ℕ) : ℝ) ≤ ((primes (z / 4) z).card : ℝ) := by
    have hExp : Real.exp (1 - T) = (64 * A)⁻¹ := by
      dsimp [T]
      rw [show (1 : ℝ) - (1 + Real.log (64 * A)) = -Real.log (64 * A) by ring,
        Real.exp_neg, Real.exp_log (by positivity)]
    have heq : A * ((z : ℝ) / Real.log z) * (64 * A)⁻¹ = (z : ℝ) / (64 * Real.log z) := by
      field_simp [hA.ne', hzpos.ne']
    rw [hExp, heq]
    refine (add_le_add le_rfl hbad.2).trans (le_trans ?_
      (card_primes_lower (by omega : 1 < z) hθ (a := z / 4) (by omega)))
    have hnon : 0 ≤ (z : ℝ) / Real.log z := div_nonneg hzR.le hzpos.le
    rw [show (z : ℝ) / (64 * Real.log z) = (z / Real.log z) / 64 by ring,
      show (z : ℝ) / (8 * Real.log z) = (z / Real.log z) / 8 by ring]
    linarith
  exact cover_offsets hk hb hbB hH hBL hL hLy.le hyz hAcap hsumz hbad.1 hcap

private lemma realize_residues (P : Finset ℕ) {k : ℕ} (hk : 0 < k) (H : ℕ) (r : ℕ → ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ k < q) :
    ∃ a : ℕ, a < ∏ q ∈ P, q ∧ ∀ q ∈ P, k * a + r q ≡ H [MOD q] := by
  classical
  have hLocal (q : ℕ) (hq : q ∈ P) : ∃ t : ℕ, k * t + r q ≡ H [MOD q] := by
    obtain ⟨hp, hqk⟩ := hP q hq
    let _ : Fact q.Prime := ⟨hp⟩
    have hkq : (k : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ (not_le_of_gt hqk) (Nat.le_of_dvd hk hd)
    let t : ZMod q := ((H : ZMod q) - (r q : ZMod q)) / (k : ZMod q)
    refine ⟨t.val, (ZMod.natCast_eq_natCast_iff _ _ q).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp
    ring
  let t (q : ℕ) := if hq : q ∈ P then Classical.choose (hLocal q hq) else 0
  have ht (q : ℕ) (hq : q ∈ P) : k * t q + r q ≡ H [MOD q] := by
    simpa [t, hq] using Classical.choose_spec (hLocal q hq)
  have hcop : (↑P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq
  have hn : ∀ q ∈ P, id q ≠ 0 := fun q hq ↦ (hP q hq).1.ne_zero
  let a := Nat.chineseRemainderOfFinset t id P hn hcop
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod t id hn hcop, fun q hq ↦ ?_⟩
  exact (((a.property q hq).mul_left k).add_right (r q)).trans (ht q hq)

private lemma offset_dvd_iff {q k u H s r x : ℕ} (hbase : k * u + r ≡ H [MOD q])
    (hx : x + H = k * u + s) : q ∣ x ↔ s ≡ r [MOD q] := by
  constructor
  · intro h
    have hh := (Nat.modEq_zero_iff_dvd.mpr h).add_right H
    rw [hx, zero_add] at hh
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (k * u)) (hh.trans hbase.symm)
  · intro h
    have hh : x + H ≡ 0 + H [MOD q] := by
      rw [hx, zero_add]
      exact (h.add_left (k * u)).trans hbase
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl H) hh)

private noncomputable def modulusTop (X : ℕ) : ℕ := ⌊Real.log (X : ℝ) / 256⌋₊

private noncomputable def leftLength (k X : ℕ) : ℕ := ⌊Real.log ((4 * k * X : ℕ) : ℝ)⌋₊ + 1

private lemma modulusTop_tendsto : Tendsto modulusTop atTop atTop :=
  tendsto_nat_floor_atTop.comp (log_nat_tendsto.atTop_div_const (by norm_num))

private lemma modulus_parameters (b : Finset ℕ) (k B : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop,
      0 < X ∧ (modulusTop X : ℝ) ≤ Real.log (X : ℝ) / 256 ∧
      leftLength k X + B + 1 ≤ 1024 * modulusTop X ∧
      (modulusTop X)^2 + leftLength k X < X ∧
      ⌊(Real.log (Real.log (X : ℝ))) ^ (b.card + 3)⌋₊ + 1 ≤ lowerCut (b.card + 4) (modulusTop X) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let C := Real.log (4 * (k : ℝ)) + (B : ℝ) + 2
  have hlogz := log_nat_tendsto.comp modulusTop_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ), log_nat_tendsto.eventually_ge_atTop 1024,
    modulusTop_tendsto.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.comp modulusTop_tendsto).eventually_ge_atTop (C / 512),
    hlogz.eventually_ge_atTop (Real.log 512),
    hlogz.eventually_ge_atTop (2 ^ (b.card + 3) : ℝ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_log_pow_le 2 (r := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4))] with
    X hX hlogX hz hzbig hlogz₁ hlogz₂ hpow
  let z := modulusTop X
  let H := leftLength k X
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast hz
  have hz₁ : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hLogX₀ : 0 < Real.log (X : ℝ) := by linarith
  have hzUp : (z : ℝ) ≤ Real.log (X : ℝ) / 256 := Nat.floor_le (by positivity)
  have hzDown : Real.log (X : ℝ) / 256 < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hXUp : Real.log (X : ℝ) ≤ 512 * (z : ℝ) := by linarith
  have hHlog : (H : ℝ) ≤ Real.log (X : ℝ) + Real.log (4 * (k : ℝ)) + 1 := by
    have h := Nat.floor_le (Real.log_natCast_nonneg (4 * k * X))
    push_cast at h
    rw [Real.log_mul (by positivity) hXR.ne'] at h
    dsimp [H, leftLength]
    push_cast
    rw [Real.log_mul (by positivity) hXR.ne']
    linarith
  have hHR : (H : ℝ) + (B : ℝ) + 1 ≤ 1024 * (z : ℝ) := by
    have h : C / 512 ≤ (z : ℝ) := hzbig
    dsimp [C] at h
    linarith
  have hH : H + B + 1 ≤ 1024 * z := by exact_mod_cast hHR
  have hbelow : z^2 + H < X := by
    have hzLe : (z : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have h₁ : (z : ℝ)^2 ≤ Real.log (X : ℝ)^2 :=
      pow_le_pow_left₀ hz₀.le hzLe 2
    have h₂ : (H : ℝ) ≤ Real.log (X : ℝ)^2 := by
      calc
        _ ≤ 1024 * (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
        _ ≤ 1024 * Real.log (X : ℝ) := by linarith
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlogX hLogX₀.le]
    have hpow' : Real.log (X : ℝ)^2 ≤ 1 / 4 * (X : ℝ) := by
      simpa only [Real.rpow_one] using hpow
    have h : (z : ℝ)^2 + (H : ℝ) < (X : ℝ) := by
      nlinarith only [h₁, h₂, hpow', hXR]
    exact_mod_cast h
  refine ⟨hX, hzUp, hH, hbelow, ?_⟩
  unfold lowerCut
  apply Nat.add_le_add_right
  apply Nat.floor_mono
  have hLogLog : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.log (z : ℝ) := by
    have h := Real.log_le_log hLogX₀ hXUp
    rw [Real.log_mul (by norm_num) hz₀.ne'] at h
    change Real.log 512 ≤ Real.log (z : ℝ) at hlogz₁
    linarith
  calc
    _ ≤ (2 * Real.log (z : ℝ))^(b.card + 3) :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLogLog _
    _ = (2 : ℝ)^(b.card + 3) * Real.log (z : ℝ)^(b.card + 3) := by rw [mul_pow]
    _ ≤ Real.log (z : ℝ) * Real.log (z : ℝ)^(b.card + 3) :=
      mul_le_mul_of_nonneg_right hlogz₂ (pow_nonneg (Real.log_nonneg hz₁) _)
    _ = _ := (pow_succ' (Real.log (z : ℝ)) (b.card + 3)).symm

end Erdos420Cover

open Erdos420Cover Finset Filter in
theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R1.H3 := by
  classical
  intro b _ hb k hk K B hbB
  let e := b.card + 4
  have hE : 2 ≤ e := by dsimp [e]; omega
  have hcl := modulusTop_tendsto.eventually (eventual_cover 1024 e (by decide) hE b k B hk hb hbB)
  have hcut := ((lowerCut_tendsto e (by omega)).comp modulusTop_tendsto).eventually_ge_atTop (max k K)
  filter_upwards [modulus_parameters b k B hk, hcl, hcut] with X hX₀ hc hlower
  obtain ⟨hX, hzUp, hH, hbelow, hLow⟩ := hX₀
  let z := modulusTop X
  let H := leftLength k X
  let L := lowerCut e z
  let P := primes L z
  let M := ∏ q ∈ P, q
  have hLk : k ≤ L := (le_max_left k K).trans hlower
  have hLK : K ≤ L := (le_max_right k K).trans hlower
  obtain ⟨r, hr, hcover⟩ := hc H hH
  have hQ (q : ℕ) (hq : q ∈ P) : L < q ∧ q ≤ z ∧ q.Prime := mem_primes.mp hq
  obtain ⟨a, ha, hra⟩ := realize_residues P hk H r
    (fun q hq ↦ ⟨(hQ q hq).2.2, hLk.trans_lt (hQ q hq).1⟩)
  have hM : 0 < M := prod_pos (fun q hq ↦ (hQ q hq).2.2.pos)
  have hDiv : M ∣ primorial z := by
    rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset P _ id (filter_subset _ _)
  have hprim : (primorial z : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) := by
    have hpos : (0 : ℝ) < X := by exact_mod_cast hX
    rw [Real.rpow_def_of_pos hpos, ← Real.log_le_iff_le_exp (by exact_mod_cast primorial_pos z)]
    have he := Chebyshev.theta_eq_log_primorial (z : ℝ)
    rw [Nat.floor_natCast] at he
    rw [← he]
    have hθ := (Chebyshev.theta_le_log4_mul_x (x := (z : ℝ)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right log4_le (show (0 : ℝ) ≤ z by positivity))
    have hz : (z : ℝ) ≤ Real.log (X : ℝ) / 256 := hzUp
    linarith [Nat.cast_nonneg (α := ℝ) z]
  have hcop (j : ℕ) (hj : j ∈ b) : (a + j).Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    rw [Nat.coprime_comm, (hQ q hq).2.2.coprime_iff_not_dvd]
    intro hd
    have hd' : q ∣ k * (a + j) := dvd_mul_of_dvd_right hd _
    have he := (offset_dvd_iff (hra q hq)
      (show k * (a + j) + H = k * a + (H + k * j) by ring)).mp hd'
    change (H + k * j) % q = r q % q at he
    rw [Nat.mod_eq_of_lt (hr q hq).1] at he
    exact (hr q hq).2 j hj he.symm
  have hMq : M.primeFactors = P := Nat.primeFactors_prod (fun q hq ↦ (hQ q hq).2.2)
  have hpsize (q : ℕ) (hq : q ∈ M.primeFactors) : (q : ℝ) ≤ Real.log (X : ℝ) / 2 := by
    rw [hMq] at hq
    have hqz : (q : ℝ) ≤ z := by exact_mod_cast (hQ q hq).2.1
    have hz : (z : ℝ) ≤ Real.log (X : ℝ) / 256 := hzUp
    linarith [Real.log_natCast_nonneg X]
  refine ⟨M, a, ⟨hM, ha, Squarefree.squarefree_of_dvd hDiv (squarefree_primorial z),
    (by exact_mod_cast Nat.le_of_dvd (primorial_pos z) hDiv : (M : ℝ) ≤ primorial z).trans hprim,
    hpsize, hcop⟩, ?_⟩
  intro u hu
  change u ∈ (Icc X (2 * X)).filter (fun u ↦ u % M = a) at hu
  obtain ⟨huI, hum⟩ := mem_filter.mp hu
  have huX := (mem_Icc.mp huI).1
  have huK : X ≤ k * u := huX.trans (by simpa using Nat.mul_le_mul_right u (show 1 ≤ k by omega))
  have hbase (q : ℕ) (hq : q ∈ P) : k * u + r q ≡ H [MOD q] := by
    have hqa : u ≡ a [MOD q] := by
      change u % q = a % q
      have hd : q ∣ M := dvd_prod_of_mem id hq
      rw [← Nat.mod_mod_of_dvd u hd, hum]
    exact ((hqa.mul_left k).add_right (r q)).trans (hra q hq)
  have connect (x s : ℕ) (hs : s ≤ H + B + 1) (hx : x + H = k * u + s)
      (hsb : ∀ j ∈ b, s ≠ H + k * j) :
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ L < q ∧ q^2 < x ∧ q ∣ x := by
    obtain ⟨q, hq, he⟩ := hcover s hs hsb
    have hq2 := Nat.pow_le_pow_left (hQ q hq).2.1 2
    have hb' : z^2 + H < X := hbelow
    have hs' : s ≡ r q [MOD q] := by
      change s % q = r q % q
      rwa [Nat.mod_eq_of_lt (hr q hq).1]
    exact ⟨q, (hQ q hq).2.2, dvd_prod_of_mem id hq, (hQ q hq).1,
      by omega, (offset_dvd_iff (hbase q hq) hx).mpr hs'⟩
  constructor
  · intro x hx
    change x ∈ Ioc (k * u - H) (k * u) at hx
    obtain ⟨hxa, hxb⟩ := mem_Ioc.mp hx
    let s := x + H - k * u
    have hs : s ≤ H := by dsimp [s]; omega
    have hxs : x + H = k * u + s := by dsimp [s]; omega
    obtain ⟨q, hp, hqd, hqL, hq2, hqx⟩ := connect x s (by omega) hxs (fun j hj he ↦ by
      have hj' := Nat.mul_pos hk (hb j hj)
      omega)
    exact ⟨q, hp, hqd, hLow.trans_lt hqL, hq2, hqx⟩
  · intro x hx hxj
    obtain ⟨hxa, hxb⟩ := mem_Icc.mp hx
    let s := H + (x - k * u)
    have hxs : x + H = k * u + s := by dsimp [s]; omega
    obtain ⟨q, hp, hqd, hqL, hq2, hqx⟩ := connect x s (by dsimp [s]; omega) hxs (fun j hj he ↦ by
      apply hxj j hj
      rw [Nat.mul_add]
      omega)
    exact ⟨q, hp, hqd, hLK.trans_lt hqL, hq2, hqx⟩
