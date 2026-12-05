import OMAReductions.R_oeis_a358149_R1
import Mathlib

/-!
For fixed gaps and a fixed intervening offset, the incidence conditions give seven affine
prime values. A Selberg upper bound applies using primes larger than every difference
between the rescaled offsets. The omitted small primes contribute only a power of a
logarithm.

The sieve weights, Rankin estimate and residue count use
Erdos946.erdos_946.variants.heathbrown_lower_bound.R1.H1.
The elementary prime sum and Euler product estimates use
Erdos408.erdos_408.variants.ford_konyagin_luca.
-/

namespace A358149

open Finset Filter Real Nat
open scoped BigOperators Classical

section PrimeEstimates

lemma sum_inv_Icc_le_log_add_one (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤ Real.log (max N 1) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm1 : max (N : ℝ) 1 = (N : ℝ) := max_eq_left (by exact_mod_cast hN1)
      have hm2 : max ((N + 1 : ℕ) : ℝ) 1 = ((N + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ N + 1))
      rw [hm1] at ih
      rw [hm2]
      have hlog : 1 / ((N + 1 : ℕ) : ℝ) ≤ Real.log (N + 1 : ℕ) - Real.log N := by
        have hposN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hposN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
        have h := Real.log_le_sub_one_of_pos (x := (N : ℝ) / ((N + 1 : ℕ) : ℝ)) (by positivity)
        rw [Real.log_div hposN.ne' hposN1.ne'] at h
        push_cast at h ⊢
        have : 1 - (N : ℝ) / (N + 1) = 1 / (N + 1) := by field_simp; ring
        linarith
      linarith

lemma sum_inv_Icc_le_log_add_one_of_pos {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤ Real.log N + 1 := by
  have h := sum_inv_Icc_le_log_add_one N
  rwa [max_eq_left (by exact_mod_cast hN)] at h

lemma sum_inv_Icc_ge_log (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [zero_add, Nat.cast_one, Icc_self, sum_singleton, div_one]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢; linarith
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hN1
      have hstep : Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤
          1 / ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h := Real.log_le_sub_one_of_pos
          (x := (((N + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) (by positivity)
        push_cast at h ⊢
        have : ((N : ℝ) + 1 + 1) / (N + 1) - 1 = 1 / (N + 1) := by field_simp; ring
        linarith
      linarith

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun b _ => hf b)]
    linarith


lemma theta_eq_sum_primesBelow (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ (n + 1).primesBelow, Real.log (p : ℕ) := by
  rw [Chebyshev.theta_eq_sum_Icc]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow, Nat.floor_natCast,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨Nat.zero_le p, hle⟩, hp⟩⟩

lemma sum_prime_log_div_le_dyadic (M : ℕ) :
    ∑ p ∈ (2 ^ M).primesBelow, Real.log (p : ℕ) / (p : ℕ) ≤ 4 * (M : ℝ) * Real.log 2 := by
  induction M with
  | zero =>
    have h0 : (2 ^ 0).primesBelow = ∅ := by decide
    rw [h0]; simp
  | succ M ih =>
    have hsplit : (2 ^ (M + 1)).primesBelow =
        (2 ^ M).primesBelow ∪ ((2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · intro ⟨hlt, hp⟩
        by_cases h : p < 2 ^ M
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨⟨hlt, hp⟩, by omega⟩
      · rintro (⟨h, hp⟩ | ⟨⟨hlt, hp⟩, _⟩)
        · exact ⟨lt_trans h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M)), hp⟩
        · exact ⟨hlt, hp⟩
    have hdisj : Disjoint (2 ^ M).primesBelow
        ((2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Nat.mem_primesBelow, Finset.mem_filter] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ p ∈ (2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p),
        Real.log (p : ℕ) / (p : ℕ) ≤ 4 * Real.log 2 := by
      have h1 : ∑ p ∈ (2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p),
          Real.log (p : ℕ) / (p : ℕ) ≤
          (1 / ((2 ^ M : ℕ) : ℝ)) *
            ∑ p ∈ (2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p), Real.log (p : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.1.2.one_le))
          (by positivity) (by exact_mod_cast hp.2)
      have h2 : ∑ p ∈ (2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p), Real.log (p : ℕ) ≤
          Chebyshev.theta ((2 ^ (M + 1) : ℕ) : ℝ) := by
        rw [theta_eq_sum_primesBelow]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp ⊢
          exact ⟨Nat.lt_succ_of_lt hp.1.1, hp.1.2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
      have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (M + 1) : ℕ) : ℝ)) (by positivity)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have h5 : ((2 ^ (M + 1) : ℕ) : ℝ) = 2 * ((2 ^ M : ℕ) : ℝ) := by
        push_cast [pow_succ]; ring
      calc ∑ p ∈ (2 ^ (M + 1)).primesBelow.filter (fun p => 2 ^ M ≤ p),
              Real.log (p : ℕ) / (p : ℕ)
          ≤ (1 / ((2 ^ M : ℕ) : ℝ)) * Chebyshev.theta ((2 ^ (M + 1) : ℕ) : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / ((2 ^ M : ℕ) : ℝ)) * (Real.log 4 * ((2 ^ (M + 1) : ℕ) : ℝ)) := by gcongr
        _ = 4 * Real.log 2 := by rw [h4, h5]; field_simp; ring
    push_cast
    linarith


lemma sum_prime_inv_le_dyadic (M : ℕ) (hM : 1 ≤ M) :
    ∑ p ∈ (2 ^ M).primesBelow, ((1 : ℝ) / (p : ℕ)) ≤ 8 * Real.log M + 8 := by
  have h1 : ∑ p ∈ (2 ^ M).primesBelow, ((1 : ℝ) / (p : ℕ)) ≤
      ∑ m ∈ Icc 1 M,
        ∑ p ∈ (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p), ((1 : ℝ) / (p : ℕ)) := by
    have hcov : (2 ^ M).primesBelow ⊆
        (Icc 1 M).biUnion (fun m => (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p)) := by
      intro p hp
      simp only [Nat.mem_primesBelow, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
      let m := Nat.log 2 p + 1
      have hm1 : 1 ≤ m := by omega
      have hlt : p < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) p
      have hge : 2 ^ (m - 1) ≤ p := by
        simp only [m, Nat.add_sub_cancel]
        exact Nat.pow_log_le_self 2 hp.2.ne_zero
      have hmM : m ≤ M := by
        by_contra hgt
        push Not at hgt
        have : 2 ^ M ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨m, ⟨hm1, hmM⟩, ⟨hlt, hp.2⟩, hge⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans
      (sum_biUnion_le_sum _ _ (fun p : ℕ => (1 : ℝ) / (p : ℕ)) (fun _ => by positivity))
  have hblock : ∀ m ∈ Icc 1 M,
      ∑ p ∈ (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p), ((1 : ℝ) / (p : ℕ)) ≤
        8 / (m : ℝ) := by
    intro m hm
    rw [mem_Icc] at hm
    rcases eq_or_lt_of_le hm.1 with rfl | hm2
    · have hempty : (2 ^ 1).primesBelow.filter (fun p => 2 ^ 0 ≤ p) = ∅ := by decide
      rw [hempty]; simp
    · have hm1 : 1 ≤ m - 1 := by omega
      have h2m : m ≤ 2 * (m - 1) := by omega
      have hstep : ∀ p ∈ (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p),
          ((1 : ℝ) / (p : ℕ)) ≤
            (1 / (((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ))) * Real.log (p : ℕ) := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
        have hlp : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (p : ℕ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (by exact_mod_cast hp.2)
        have hden : 0 < ((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
          have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
          have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by exact_mod_cast hp.1.2.pos) hden, one_mul]
        calc ((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ)
            ≤ Real.log (p : ℕ) * ((2 ^ (m - 1) : ℕ) : ℝ) := by gcongr
          _ ≤ Real.log (p : ℕ) * (p : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2)
                (Real.log_nonneg (by exact_mod_cast hp.1.2.one_le))
      calc ∑ p ∈ (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p), ((1 : ℝ) / (p : ℕ))
          ≤ (1 / (((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ))) *
              ∑ p ∈ (2 ^ m).primesBelow.filter (fun p => 2 ^ (m - 1) ≤ p), Real.log (p : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
        _ ≤ (1 / (((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ))) *
              Chebyshev.theta ((2 ^ m : ℕ) : ℝ) := by
            gcongr
            rw [theta_eq_sum_primesBelow]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp ⊢
              exact ⟨Nat.lt_succ_of_lt hp.1.1, hp.1.2⟩
            · intro p hp _
              exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
        _ ≤ (1 / (((m - 1 : ℕ) : ℝ) * Real.log 2 * ((2 ^ (m - 1) : ℕ) : ℝ))) *
              (Real.log 4 * ((2 ^ m : ℕ) : ℝ)) := by
            gcongr; exact Chebyshev.theta_le_log4_mul_x (by positivity)
        _ = 4 / ((m - 1 : ℕ) : ℝ) := by
            have h4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
            have hpow : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
              have : 2 ^ m = 2 * 2 ^ (m - 1) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, _root_.pow_succ']
              exact_mod_cast this
            have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            rw [h4, hpow]; field_simp; ring
        _ ≤ 8 / (m : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < m - 1 by omega))
              (by exact_mod_cast (show 0 < m by omega))]
            have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
            linarith
  calc ∑ p ∈ (2 ^ M).primesBelow, ((1 : ℝ) / (p : ℕ))
      ≤ ∑ m ∈ Icc 1 M, (8 / (m : ℝ)) := h1.trans (Finset.sum_le_sum hblock)
    _ = 8 * ∑ m ∈ Icc 1 M, ((1 : ℝ) / (m : ℕ)) := by
        rw [Finset.mul_sum]; congr 1 with m; ring
    _ ≤ 8 * (Real.log M + 1) := by
        gcongr; exact sum_inv_Icc_le_log_add_one_of_pos hM
    _ = 8 * Real.log M + 8 := by ring

lemma sum_prime_inv_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ (⌊x⌋₊ + 1).primesBelow, ((1 : ℝ) / (p : ℕ)) ≤ 8 * Real.log (Real.log x + 2) + 16 := by
  let M := Nat.clog 2 (⌊x⌋₊ + 1)
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hM1 : 1 ≤ M := Nat.clog_pos (by norm_num) (by omega)
  have hsub : (⌊x⌋₊ + 1).primesBelow ⊆ (2 ^ M).primesBelow := by
    intro p hp
    simp only [Nat.mem_primesBelow] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.le_pow_clog (by norm_num) _), hp.2⟩
  have hle : ∑ p ∈ (⌊x⌋₊ + 1).primesBelow, ((1 : ℝ) / (p : ℕ)) ≤
      ∑ p ∈ (2 ^ M).primesBelow, ((1 : ℝ) / (p : ℕ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hdy := sum_prime_inv_le_dyadic M hM1
  have hlt : 2 ^ (M - 1) < ⌊x⌋₊ + 1 := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hle2 : (2 : ℝ) ^ (M - 1) ≤ x := by
    have : 2 ^ (M - 1) ≤ ⌊x⌋₊ := by omega
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
  have hlog : ((M - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hle2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hM_le : (M : ℝ) ≤ 2 * (Real.log x + 2) := by
    rw [Nat.cast_sub hM1, Nat.cast_one] at hlog
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    nlinarith
  have hlogM : Real.log M ≤ Real.log (Real.log x + 2) + 1 := by
    calc Real.log (M : ℝ)
        ≤ Real.log (2 * (Real.log x + 2)) :=
          Real.log_le_log (by positivity) hM_le
      _ = Real.log 2 + Real.log (Real.log x + 2) :=
          Real.log_mul (by norm_num) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)])
      _ ≤ Real.log (Real.log x + 2) + 1 := by
          linarith [Real.log_two_lt_d9]
  linarith

lemma prod_one_sub_inv_le {x : ℝ} (hx : 2 ≤ x) :
    ∏ p ∈ (⌊x⌋₊ + 1).primesBelow, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (16 * Real.log (Real.log x + 2) + 32) := by
  have hterm : ∀ p ∈ (⌊x⌋₊ + 1).primesBelow,
      (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (2 / (p : ℝ)) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have h1 : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by field_simp; ring
    have h3 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ hp1 hp_pos]
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    rw [h1]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr h3)
  calc ∏ p ∈ (⌊x⌋₊ + 1).primesBelow, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ (⌊x⌋₊ + 1).primesBelow, Real.exp (2 / (p : ℝ)) :=
        Finset.prod_le_prod (fun p hp => by
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
          have : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
          have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; exact this
          positivity) hterm
    _ = Real.exp (∑ p ∈ (⌊x⌋₊ + 1).primesBelow, 2 / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (2 * ∑ p ∈ (⌊x⌋₊ + 1).primesBelow, ((1 : ℝ) / (p : ℕ))) := by
        congr 1; rw [Finset.mul_sum]; congr 1 with p; ring
    _ ≤ Real.exp (16 * Real.log (Real.log x + 2) + 32) := by
        apply Real.exp_le_exp.mpr
        linarith [sum_prime_inv_le hx]

lemma prod_one_sub_inv_ge_log (Y : ℕ) (hY : 1 ≤ Y) :
    Real.log ((Y : ℝ) + 1) ≤ ∏ p ∈ (Y + 1).primesBelow, (1 - 1 / (p : ℝ))⁻¹ := by
  let P := (Y + 1).primesBelow
  have hgeom : ∀ p ∈ P, ∑ e ∈ range (Y + 1), (1 / (p : ℝ)) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hlt1 : 1 / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show 1 < p by omega)
    rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    have hpos : 0 < (1 - 1 / (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / p by positivity) (Y + 1)]
  have hprod_ge : ∏ p ∈ P, ∑ e ∈ range (Y + 1), (1 / (p : ℝ)) ^ e ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) hgeom
  let F := Fintype.piFinset (fun _ : P => range (Y + 1))
  have hexpand : ∏ p ∈ P, ∑ e ∈ range (Y + 1), (1 / (p : ℝ)) ^ e =
      ∑ f ∈ F, ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (f p) := by
    rw [← Finset.prod_attach P]
    exact Finset.prod_univ_sum (t := fun _ : P => range (Y + 1))
      (f := fun (p : P) (e : ℕ) => (1 / ((p : ℕ) : ℝ)) ^ e)
  let g : ℕ → (P → ℕ) := fun n p => padicValNat (p : ℕ) n
  have hg_mem : ∀ n ∈ Icc 1 Y, g n ∈ F := by
    intro n hn
    rw [mem_Icc] at hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [mem_range]
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primesBelow p.2
    have hne : n ≠ 0 := by omega
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    have hpow : (p : ℕ) ^ padicValNat (p : ℕ) n ≤ n :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : padicValNat (p : ℕ) n < (p : ℕ) ^ padicValNat (p : ℕ) n :=
      Nat.lt_pow_self hp.one_lt
    simp only [g]; omega
  have hg_prod : ∀ n ∈ Icc 1 Y, ∏ p : P, (p : ℕ) ^ (g n p) = n := by
    intro n hn
    rw [mem_Icc] at hn
    have hne : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Nat.mem_primesBelow]
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega) hp.2.1).trans hn.2), hp.1⟩
    calc ∏ p : P, (p : ℕ) ^ (g n p)
        = ∏ p ∈ P, p ^ padicValNat p n := Finset.prod_attach P (fun p => p ^ padicValNat p n)
      _ = ∏ p ∈ n.primeFactors, p ^ padicValNat p n := by
          symm
          apply Finset.prod_subset hsub
          intro p hp hnot
          have hp_pr : p.Prime := Nat.prime_of_mem_primesBelow hp
          have hndvd : ¬ p ∣ n := by
            intro hd
            exact hnot (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, hne⟩)
          simp [padicValNat.eq_zero_of_not_dvd hndvd]
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have : Fact p.Prime := ⟨hp_pr⟩
          rw [Nat.factorization_def n hp_pr]
      _ = n := Nat.prod_factorization_pow_eq_self hne
  have hg_inj : Set.InjOn g (Icc 1 Y) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [← hg_prod n₁ hn₁, ← hg_prod n₂ hn₂]
    exact Finset.prod_congr rfl fun p _ => by rw [congr_fun heq p]
  have hsum_le : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) ≤
      ∑ f ∈ F, ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (f p) := by
    have hterm : ∀ n ∈ Icc 1 Y,
        (1 / (n : ℝ)) = ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (g n p) := by
      intro n hn
      have hpr := hg_prod n hn
      have hcast : (n : ℝ) = ∏ p : P, ((p : ℕ) : ℝ) ^ (g n p) := by
        exact_mod_cast hpr.symm
      rw [hcast, one_div, ← Finset.prod_inv_distrib]
      congr 1 with p
      rw [one_div, inv_pow]
    calc ∑ n ∈ Icc 1 Y, (1 / (n : ℝ))
        = ∑ n ∈ Icc 1 Y, ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (g n p) := Finset.sum_congr rfl hterm
      _ = ∑ f ∈ (Icc 1 Y).image g, ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (f p) :=
          (Finset.sum_image (f := fun f : P → ℕ => ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (f p))
            (fun x hx y hy h => hg_inj hx hy h)).symm
      _ ≤ ∑ f ∈ F, ∏ p : P, (1 / ((p : ℕ) : ℝ)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  exact (sum_inv_Icc_ge_log Y hY).trans (hsum_le.trans (hexpand ▸ hprod_ge))


end PrimeEstimates

/-- The 7-dimensional sieve product `V7 P₀ w = ∏_{P₀ < p < w, p prime} (1 - 7/p)`. -/
noncomputable def V7 (P₀ w : ℕ) : ℝ :=
  ∏ p ∈ (Ioo P₀ w).filter Nat.Prime, (1 - 7 / (p : ℝ))

lemma V7_pos {P₀ w : ℕ} (hP₀ : 100 ≤ P₀) : 0 < V7 P₀ w := by
  unfold V7
  refine Finset.prod_pos fun p hp => ?_
  have hp100 : 100 < p := lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
  have hpr : (100 : ℝ) < p := by exact_mod_cast hp100
  have : 7 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith


private lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp ha hb => ?_
  exact (Nat.squarefree_iff_prime_squarefree.mp h p hp) (mul_dvd_mul ha hb)

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hpp : p.Prime := hS p (mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hTpos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hT q hq).pos
    rw [Finset.prod_insert hpT, Nat.primeFactors_mul hpp.ne_zero hTpos.ne', hpp.primeFactors, ih hT]
    ext q; simp

/-- Multiplicative root-count function: `ρ(p) = 7` for primes `p > P₀`, `0` for `p <= P₀`. -/
noncomputable def rho (P₀ d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p then (7 : ℝ) ^ d.primeFactors.card else 0

/-- `g(d) = ρ(d) / d`. -/
noncomputable def gFunc (P₀ d : ℕ) : ℝ := rho P₀ d / (d : ℝ)

/-- `h(d) = ∏_{p | d} (7 / (p - 7))` for squarefree `d` with all prime factors `> P₀`. -/
noncomputable def hFunc (P₀ d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p then
    ∏ p ∈ d.primeFactors, (7 / ((p : ℝ) - 7))
  else 0

/-- Support predicate: squarefree `d` with all prime factors in `(P₀, w)`. -/
def ValidDiv (P₀ w d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p ∧ p < w

lemma validDiv_one (P₀ w : ℕ) : ValidDiv P₀ w 1 := by
  refine ⟨by norm_num, squarefree_one, ?_⟩
  simp

lemma validDiv_of_dvd {P₀ w d e : ℕ} (hd : ValidDiv P₀ w d) (hed : e ∣ d) : ValidDiv P₀ w e := by
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos hed hd.1
  refine ⟨he0, hd.2.1.squarefree_of_dvd hed, fun p hp => hd.2.2 p ?_⟩
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hed, hd.1.ne'⟩

lemma validDiv_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : ValidDiv P₀ w (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, (Nat.squarefree_mul hcop).mpr ⟨ha.2.1, hb.2.1⟩, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', mem_union] at hp
  rcases hp with h | h
  · exact ha.2.2 p h
  · exact hb.2.2 p h

lemma validDiv_lcm {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b) :
    ValidDiv P₀ w (Nat.lcm a b) := by
  have hpos : 0 < Nat.lcm a b := Nat.lcm_pos ha.1 hb.1
  have hsf : Squarefree (Nat.lcm a b) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hdvd : p ^ 2 ∣ Nat.lcm a b := by simpa [pow_two] using hpp
    have hfac := Nat.factorization_lcm ha.1.ne' hb.1.ne'
    have hle := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
    rw [hfac, Finsupp.sup_apply] at hle
    rcases le_sup_iff.mp hle with h | h
    · have := (hp.pow_dvd_iff_le_factorization ha.1.ne').mpr h
      exact (Nat.squarefree_iff_prime_squarefree.mp ha.2.1 p hp) (by simpa [pow_two] using this)
    · have := (hp.pow_dvd_iff_le_factorization hb.1.ne').mpr h
      exact (Nat.squarefree_iff_prime_squarefree.mp hb.2.1 p hp) (by simpa [pow_two] using this)
  refine ⟨hpos, hsf, fun p hp => ?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hdivmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
  rcases hpr.dvd_mul.mp hdivmul with h | h
  · exact ha.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h, ha.1.ne'⟩)
  · exact hb.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h, hb.1.ne'⟩)

lemma gFunc_pos {P₀ w d : ℕ} (hd : ValidDiv P₀ w d) : 0 < gFunc P₀ d := by
  unfold gFunc rho
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  positivity

lemma hFunc_pos {P₀ w d : ℕ} (hP₀ : 100 ≤ P₀) (hd : ValidDiv P₀ w d) : 0 < hFunc P₀ d := by
  unfold hFunc
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  refine Finset.prod_pos fun p hp => ?_
  have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (hd.2.2 p hp).1
  exact div_pos (by norm_num) (by linarith)

lemma hFunc_nonneg {P₀ d : ℕ} (hP₀ : 100 ≤ P₀) : 0 ≤ hFunc P₀ d := by
  unfold hFunc
  split_ifs with h
  · refine Finset.prod_nonneg fun p hp => ?_
    have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (h.2 p hp)
    exact div_nonneg (by norm_num) (by linarith)
  · exact le_rfl

lemma gFunc_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : gFunc P₀ (a * b) = gFunc P₀ a * gFunc P₀ b := by
  have hab := validDiv_mul_of_coprime ha hb hcop
  unfold gFunc rho
  rw [if_pos ⟨hab.2.1, fun p hp => (hab.2.2 p hp).1⟩,
      if_pos ⟨ha.2.1, fun p hp => (ha.2.2 p hp).1⟩,
      if_pos ⟨hb.2.1, fun p hp => (hb.2.2 p hp).1⟩]
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      pow_add, Nat.cast_mul]
  ring

lemma hFunc_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : hFunc P₀ (a * b) = hFunc P₀ a * hFunc P₀ b := by
  have hab := validDiv_mul_of_coprime ha hb hcop
  unfold hFunc
  rw [if_pos ⟨hab.2.1, fun p hp => (hab.2.2 p hp).1⟩,
      if_pos ⟨ha.2.1, fun p hp => (ha.2.2 p hp).1⟩,
      if_pos ⟨hb.2.1, fun p hp => (hb.2.2 p hp).1⟩]
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', Finset.prod_union hcop.disjoint_primeFactors]

/-- The sum of the Selberg weights over the divisors of a squarefree modulus. -/
lemma sum_divisors_hFunc {P₀ w d : ℕ} (hP₀ : 100 ≤ P₀) (hd : ValidDiv P₀ w d) :
    ∑ r ∈ d.divisors, hFunc P₀ r = hFunc P₀ d / gFunc P₀ d := by
  have h1 : ∑ r ∈ d.divisors, hFunc P₀ r = ∏ p ∈ d.primeFactors, (1 + 7 / ((p : ℝ) - 7)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
    · intro r hr
      have hrd : r ∣ d := Nat.dvd_of_mem_divisors hr
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hrd hd.1.ne')
    · intro r1 hr1 r2 hr2 heq
      have hsf1 : Squarefree r1 := hd.2.1.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr1)
      have hsf2 : Squarefree r2 := hd.2.1.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr2)
      rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
    · intro S hS
      refine ⟨∏ p ∈ S, p, ?_, ?_⟩
      · have hSsub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
        have hprod_dvd : (∏ p ∈ S, p) ∣ d := by
          rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub
        exact Nat.mem_divisors.mpr ⟨hprod_dvd, hd.1.ne'⟩
      · have hSsub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
        have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
        exact primeFactors_prod_primes hprime
    · intro r hr
      have hrvalid := validDiv_of_dvd hd (Nat.dvd_of_mem_divisors hr)
      unfold hFunc
      rw [if_pos ⟨hrvalid.2.1, fun p hp => (hrvalid.2.2 p hp).1⟩]
  rw [h1]
  unfold hFunc gFunc rho
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩,
      if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have := Nat.prod_primeFactors_of_squarefree hd.2.1
    conv_lhs => rw [← this]
    push_cast; rfl
  have hpow : (7 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (7 : ℝ) := by
    simp
  rw [hd_eq, hpow, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (hd.2.2 p hp).1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp7 : (p : ℝ) - 7 ≠ 0 := by linarith
  field_simp; ring

/-- Key Selberg diagonalization identity:
`g([d1, d2]) = g(d1) * g(d2) * ∑_{r | gcd d1 d2} 1 / h(r)`! -/
lemma gFunc_lcm_eq {P₀ w d1 d2 : ℕ} (hP₀ : 100 ≤ P₀)
    (h1 : ValidDiv P₀ w d1) (h2 : ValidDiv P₀ w d2) :
    gFunc P₀ (Nat.lcm d1 d2) =
      gFunc P₀ d1 * gFunc P₀ d2 * ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ := by
  set g := Nat.gcd d1 d2
  have hg_dvd1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg_dvd2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  have hg_valid : ValidDiv P₀ w g := validDiv_of_dvd h1 hg_dvd1
  have hlcm_eq : gFunc P₀ (Nat.lcm d1 d2) * gFunc P₀ g = gFunc P₀ d1 * gFunc P₀ d2 := by
    set a := d1 / g
    set b := d2 / g
    have hga : g * a = d1 := Nat.mul_div_cancel' hg_dvd1
    have hgb : g * b = d2 := Nat.mul_div_cancel' hg_dvd2
    have ha_valid : ValidDiv P₀ w a := validDiv_of_dvd h1 ⟨g, by rw [mul_comm]; exact hga.symm⟩
    have hb_valid : ValidDiv P₀ w b := validDiv_of_dvd h2 ⟨g, by rw [mul_comm]; exact hgb.symm⟩
    have hcop_ga : g.Coprime a := by
      have hsf := h1.2.1; rw [← hga] at hsf; exact coprime_of_squarefree_mul hsf
    have hcop_gb : g.Coprime b := by
      have hsf := h2.2.1; rw [← hgb] at hsf; exact coprime_of_squarefree_mul hsf
    have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d2 h1.1)
    have hlcm_gab : Nat.lcm d1 d2 = g * (a * b) := by
      have hmul := Nat.gcd_mul_lcm d1 d2
      have : g * (g * (a * b)) = g * Nat.lcm d1 d2 := by
        calc g * (g * (a * b)) = (g * a) * (g * b) := by ring
          _ = d1 * d2 := by rw [hga, hgb]
          _ = g * Nat.lcm d1 d2 := hmul.symm
      exact (Nat.eq_of_mul_eq_mul_left hg_valid.1 this).symm
    have hcop_g_ab : g.Coprime (a * b) := hcop_ga.mul_right hcop_gb
    rw [hlcm_gab, gFunc_mul_of_coprime hg_valid (validDiv_mul_of_coprime ha_valid hb_valid hcop_ab) hcop_g_ab,
        gFunc_mul_of_coprime ha_valid hb_valid hcop_ab,
        ← hga, ← hgb,
        gFunc_mul_of_coprime hg_valid ha_valid hcop_ga,
        gFunc_mul_of_coprime hg_valid hb_valid hcop_gb]
    ring
  have hinv_g : (gFunc P₀ g)⁻¹ = ∑ r ∈ g.divisors, (hFunc P₀ r)⁻¹ := by
    have hsd := sum_divisors_hFunc hP₀ hg_valid
    have hhg : 0 < hFunc P₀ g := hFunc_pos hP₀ hg_valid
    have hgg : 0 < gFunc P₀ g := gFunc_pos hg_valid
    have hbij : ∑ r ∈ g.divisors, (hFunc P₀ r)⁻¹ = (∑ r ∈ g.divisors, hFunc P₀ r) / hFunc P₀ g := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun r _ => g / r) ?_ ?_ ?_ ?_
      · intro r hr
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), hg_valid.1.ne'⟩
      · intro r1 hr1 r2 hr2 heq
        have h1' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr1)
        have h2' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr2)
        have hd_pos : 0 < g / r1 := Nat.div_pos (Nat.le_of_dvd hg_valid.1 (Nat.dvd_of_mem_divisors hr1))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr1) hg_valid.1)
        rw [← heq] at h2'
        exact Nat.eq_of_mul_eq_mul_right hd_pos (h1'.trans h2'.symm)
      · intro s hs
        refine ⟨g / s, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hg_valid.1.ne'⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hg_valid.1.ne'
      · intro r hr
        have hrd := Nat.dvd_of_mem_divisors hr
        have hr_valid := validDiv_of_dvd hg_valid hrd
        have hgr_valid := validDiv_of_dvd hg_valid (Nat.div_dvd_of_dvd hrd)
        have hmul_eq : r * (g / r) = g := Nat.mul_div_cancel' hrd
        have hcop : r.Coprime (g / r) := by
          have hsf := hg_valid.2.1; rw [← hmul_eq] at hsf; exact coprime_of_squarefree_mul hsf
        have hhmul : hFunc P₀ g = hFunc P₀ r * hFunc P₀ (g / r) := by
          conv_lhs => rw [← hmul_eq]
          exact hFunc_mul_of_coprime hr_valid hgr_valid hcop
        have hrp := (hFunc_pos hP₀ hr_valid).ne'
        have hgrp := (hFunc_pos hP₀ hgr_valid).ne'
        rw [hhmul]
        field_simp
    rw [hbij, hsd]
    field_simp
  have hgg : gFunc P₀ g ≠ 0 := (gFunc_pos hg_valid).ne'
  rw [← hinv_g]
  calc gFunc P₀ (Nat.lcm d1 d2)
      = (gFunc P₀ (Nat.lcm d1 d2) * gFunc P₀ g) * (gFunc P₀ g)⁻¹ := by field_simp
    _ = gFunc P₀ d1 * gFunc P₀ d2 * (gFunc P₀ g)⁻¹ := by rw [hlcm_eq]

/-- The Selberg denominator `G_w(R) = ∑_{r <= R, ValidDiv P₀ w r} h(r)`. -/
noncomputable def GSum (P₀ w R : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r

lemma GSum_pos {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) : 0 < GSum P₀ w R := by
  unfold GSum
  have h1mem : 1 ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hR⟩, validDiv_one P₀ w⟩
  have h1val : hFunc P₀ 1 = 1 := by
    unfold hFunc
    rw [if_pos ⟨squarefree_one, by simp⟩]
    simp
  have hle := Finset.single_le_sum (f := hFunc P₀) (fun r _ => hFunc_nonneg hP₀) h1mem
  linarith

/-- Optimal Selberg weights `λ_d`: supported on `ValidDiv P₀ w d ∧ d <= R`, with `λ_1 = 1` and `|λ_d| <= 1`. -/
noncomputable def selbergLambda (P₀ w R d : ℕ) : ℝ :=
  if ValidDiv P₀ w d ∧ d ≤ R then
    ((-1 : ℝ) ^ d.primeFactors.card / (gFunc P₀ d * GSum P₀ w R)) *
      ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r
  else 0

lemma selbergLambda_one {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    selbergLambda P₀ w R 1 = 1 := by
  unfold selbergLambda
  rw [if_pos ⟨validDiv_one P₀ w, hR⟩]
  have hg1 : gFunc P₀ 1 = 1 := by
    unfold gFunc rho
    rw [if_pos ⟨squarefree_one, by simp⟩]
    simp
  have hfilt : ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => 1 ∣ r) =
      (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
    ext r; simp
  rw [hfilt, Nat.primeFactors_one, card_empty, pow_zero, hg1, one_mul]
  change 1 / GSum P₀ w R * GSum P₀ w R = 1
  have hG := (GSum_pos (w := w) hP₀ hR).ne'
  field_simp

lemma abs_selbergLambda_le_one {P₀ w R d : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    |selbergLambda P₀ w R d| ≤ 1 := by
  unfold selbergLambda
  split_ifs with hd
  · have hG := GSum_pos (w := w) hP₀ hR
    have hgd := gFunc_pos hd.1
    have hsum_nn : 0 ≤ ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r :=
      Finset.sum_nonneg fun r _ => hFunc_nonneg hP₀
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hgd hG),
        abs_of_nonneg hsum_nn, one_div, inv_mul_le_iff₀ (mul_pos hgd hG), mul_one]
    let U := ((Icc 1 (R / d)).filter (fun u => ValidDiv P₀ w u)).filter (fun u => u.Coprime d)
    have hsum_eq :
        ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r =
          hFunc P₀ d * ∑ u ∈ U, hFunc P₀ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        have hr1 := (mem_filter.mp (mem_filter.mp hr).1).1
        have hrv := (mem_filter.mp (mem_filter.mp hr).1).2
        have hrd := (mem_filter.mp hr).2
        have hu_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hrv.1 hrd) hd.1.1
        have hu_le : r / d ≤ R / d := Nat.div_le_div_right (mem_Icc.mp hr1).2
        have hu_valid := validDiv_of_dvd hrv (Nat.div_dvd_of_dvd hrd)
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hrd
        have hcop : (r / d).Coprime d := by
          have hsf := hrv.2.1; rw [← hmul] at hsf; exact (coprime_of_squarefree_mul hsf).symm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_valid⟩, hcop⟩
      · intro r1 hr1 r2 hr2 heq
        have h1' := Nat.mul_div_cancel' (mem_filter.mp hr1).2
        have h2' := Nat.mul_div_cancel' (mem_filter.mp hr2).2
        rw [← h1', ← h2', heq]
      · intro u hu
        have hu1 := (mem_filter.mp (mem_filter.mp hu).1).1
        have huv := (mem_filter.mp (mem_filter.mp hu).1).2
        have hcop := (mem_filter.mp hu).2
        refine ⟨d * u, ?_, Nat.mul_div_cancel_left u hd.1.1⟩
        have hdu_pos : 1 ≤ d * u := Nat.mul_pos hd.1.1 huv.1
        have hdu_le : d * u ≤ R :=
          (Nat.mul_le_mul_left d (mem_Icc.mp hu1).2).trans (Nat.mul_div_le R d)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdu_pos, hdu_le⟩,
          validDiv_mul_of_coprime hd.1 huv hcop.symm⟩, dvd_mul_right d u⟩
      · intro r hr
        have hrv := (mem_filter.mp (mem_filter.mp hr).1).2
        have hrd := (mem_filter.mp hr).2
        have hu_valid := validDiv_of_dvd hrv (Nat.div_dvd_of_dvd hrd)
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hrd
        have hcop : d.Coprime (r / d) := by
          have hsf := hrv.2.1; rw [← hmul] at hsf; exact coprime_of_squarefree_mul hsf
        conv_lhs => rw [← hmul]
        exact hFunc_mul_of_coprime hd.1 hu_valid hcop
    rw [hsum_eq]
    have hprod_le : (hFunc P₀ d / gFunc P₀ d) * ∑ u ∈ U, hFunc P₀ u ≤ GSum P₀ w R := by
      rw [← sum_divisors_hFunc hP₀ hd.1, Finset.sum_mul_sum, ← Finset.sum_product']
      unfold GSum
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ U) := by
        intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, mem_product] at hp1 hp2
        dsimp only at heq
        have ha1 : p1.1 ∣ d := Nat.dvd_of_mem_divisors hp1.1
        have ha2 : p2.1 ∣ d := Nat.dvd_of_mem_divisors hp2.1
        have hu1_cop : p1.2.Coprime d := (mem_filter.mp hp1.2).2
        have hu2_cop : p2.2.Coprime d := (mem_filter.mp hp2.2).2
        have ha1_dvd : p1.1 ∣ p2.1 :=
          (hu2_cop.coprime_dvd_right ha1).symm.dvd_of_dvd_mul_right ⟨p1.2, by rw [← heq]⟩
        have ha2_dvd : p2.1 ∣ p1.1 :=
          (hu1_cop.coprime_dvd_right ha2).symm.dvd_of_dvd_mul_right ⟨p2.2, by rw [heq]⟩
        have ha_eq : p1.1 = p2.1 := Nat.dvd_antisymm ha1_dvd ha2_dvd
        have ha1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos ha1 hd.1.1
        have hu_eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [← ha_eq] at heq; exact heq)
        exact Prod.ext ha_eq hu_eq
      have hsub : (d.divisors ×ˢ U).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆
          (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
        intro r hr
        obtain ⟨⟨a, u⟩, hau, rfl⟩ := mem_image.mp hr
        obtain ⟨ha, hu⟩ := mem_product.mp hau
        have had : a ∣ d := Nat.dvd_of_mem_divisors ha
        have hav := validDiv_of_dvd hd.1 had
        have hu1 := (mem_filter.mp (mem_filter.mp hu).1).1
        have huv := (mem_filter.mp (mem_filter.mp hu).1).2
        have hcop := (mem_filter.mp hu).2
        have ha_le : a ≤ d := Nat.le_of_dvd hd.1.1 had
        have hau_le : a * u ≤ R :=
          (Nat.mul_le_mul ha_le (mem_Icc.mp hu1).2).trans (Nat.mul_div_le R d)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hav.1 huv.1, hau_le⟩,
          validDiv_mul_of_coprime hav huv (hcop.coprime_dvd_right had).symm⟩
      calc ∑ x ∈ d.divisors ×ˢ U, hFunc P₀ x.1 * hFunc P₀ x.2
          = ∑ x ∈ d.divisors ×ˢ U, hFunc P₀ (x.1 * x.2) := by
            refine Finset.sum_congr rfl fun ⟨a, u⟩ hau => ?_
            obtain ⟨ha, hu⟩ := mem_product.mp hau
            have had := Nat.dvd_of_mem_divisors ha
            have hav := validDiv_of_dvd hd.1 had
            have huv := (mem_filter.mp (mem_filter.mp hu).1).2
            have hcop := (mem_filter.mp hu).2
            exact (hFunc_mul_of_coprime hav huv (hcop.coprime_dvd_right had).symm).symm
        _ = ∑ r ∈ (d.divisors ×ˢ U).image (fun p : ℕ × ℕ => p.1 * p.2), hFunc P₀ r :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hFunc_nonneg hP₀
    have := mul_le_mul_of_nonneg_left hprod_le hgd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hgd.ne'] at this
    exact this
  · simp

/-- Exact Selberg quadratic form evaluation:
`∑_{d1, d2} λ_{d1} * λ_{d2} * g([d1, d2]) = 1 / G_w(R)`! -/
lemma selberg_quad_eq {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    let D := (Icc 1 R).filter (fun d => ValidDiv P₀ w d)
    ∑ d1 ∈ D, ∑ d2 ∈ D,
      selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2) =
        1 / GSum P₀ w R := by
  intro D
  have hG := GSum_pos (w := w) hP₀ hR
  have hz : ∀ r ∈ D,
      ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
        (-1 : ℝ) ^ r.primeFactors.card * hFunc P₀ r / GSum P₀ w R := by
    intro r hr
    have hrv : ValidDiv P₀ w r := (mem_filter.mp hr).2
    have h1 : ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
        (1 / GSum P₀ w R) * ∑ d ∈ D.filter (fun d => r ∣ d),
          (-1 : ℝ) ^ d.primeFactors.card * ∑ s ∈ D.filter (fun s => d ∣ s), hFunc P₀ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdD := (mem_filter.mp hd).1
      have hdv := (mem_filter.mp hdD).2
      have hdR := (mem_Icc.mp (mem_filter.mp hdD).1).2
      unfold selbergLambda
      rw [if_pos ⟨hdv, hdR⟩]
      have hgd := (gFunc_pos hdv).ne'
      have hG0 := hG.ne'
      field_simp; rfl
    rw [h1]
    have hswap :
        ∑ d ∈ D.filter (fun d => r ∣ d),
          (-1 : ℝ) ^ d.primeFactors.card * ∑ s ∈ D.filter (fun s => d ∣ s), hFunc P₀ s =
        ∑ s ∈ D.filter (fun s => r ∣ s),
          hFunc P₀ s * ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => Sigma.mk x.2 x.1) ?_ ?_ ?_ ?_
      · intro ⟨d, s⟩ hds
        simp only [mem_sigma, mem_filter] at hds ⊢
        refine ⟨⟨hds.2.1, hds.1.2.trans hds.2.2⟩, ⟨Nat.mem_divisors.mpr ⟨hds.2.2, (mem_filter.mp hds.2.1).2.1.ne'⟩, hds.1.2⟩⟩
      · intro ⟨d1, s1⟩ _ ⟨d2, s2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext heq.2 (heq_of_eq heq.1)
      · intro ⟨s, d⟩ hsd
        simp only [mem_sigma, mem_filter] at hsd ⊢
        have hds : d ∣ s := Nat.dvd_of_mem_divisors hsd.2.1
        have hsD := hsd.1.1
        have hsv := (mem_filter.mp hsD).2
        have hsR := (mem_Icc.mp (mem_filter.mp hsD).1).2
        have hdv := validDiv_of_dvd hsv hds
        have hdD : d ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hdv.1, (Nat.le_of_dvd hsv.1 hds).trans hsR⟩, hdv⟩
        exact ⟨⟨d, s⟩, ⟨⟨hdD, hsd.2.2⟩, ⟨hsD, hds⟩⟩, rfl⟩
      · intro ⟨d, s⟩ _
        ring
    rw [hswap]
    have hmob : ∀ s ∈ D.filter (fun s => r ∣ s),
        ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
          if s = r then (-1 : ℝ) ^ r.primeFactors.card else 0 := by
      intro s hs
      have hsv := (mem_filter.mp (mem_filter.mp hs).1).2
      have hrs := (mem_filter.mp hs).2
      set q := s / r
      have hmul : r * q = s := Nat.mul_div_cancel' hrs
      have hq_valid := validDiv_of_dvd hsv (Nat.div_dvd_of_dvd hrs)
      have hcop : r.Coprime q := by
        have hsf := hsv.2.1; rw [← hmul] at hsf; exact coprime_of_squarefree_mul hsf
      have hbij : ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
          (-1 : ℝ) ^ r.primeFactors.card * ∑ u ∈ q.divisors, (-1 : ℝ) ^ u.primeFactors.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
        · intro d hd
          have hds := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
          have hrd := (mem_filter.mp hd).2
          have huq : d / r ∣ q := by
            obtain ⟨t, ht⟩ := hds
            refine ⟨t, ?_⟩
            apply Nat.eq_of_mul_eq_mul_left hrv.1
            calc r * q = s := hmul
              _ = d * t := ht
              _ = (r * (d / r)) * t := by rw [Nat.mul_div_cancel' hrd]
              _ = r * ((d / r) * t) := by ring
          exact Nat.mem_divisors.mpr ⟨huq, hq_valid.1.ne'⟩
        · intro d1 hd1 d2 hd2 heq
          rw [← Nat.mul_div_cancel' (mem_filter.mp hd1).2,
              ← Nat.mul_div_cancel' (mem_filter.mp hd2).2, heq]
        · intro u hu
          have huq := Nat.dvd_of_mem_divisors hu
          refine ⟨r * u, ?_, Nat.mul_div_cancel_left u hrv.1⟩
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul ▸ Nat.mul_dvd_mul_left r huq, hsv.1.ne'⟩,
            dvd_mul_right r u⟩
        · intro d hd
          have hrd := (mem_filter.mp hd).2
          have hu_valid := validDiv_of_dvd (validDiv_of_dvd hsv (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))
            (Nat.div_dvd_of_dvd hrd)
          have hdm : r * (d / r) = d := Nat.mul_div_cancel' hrd
          have hcop_ru : r.Coprime (d / r) := by
            have hsf := (validDiv_of_dvd hsv (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).2.1
            rw [← hdm] at hsf; exact coprime_of_squarefree_mul hsf
          conv_lhs => rw [← hdm]
          rw [Nat.primeFactors_mul hrv.1.ne' hu_valid.1.ne',
              Finset.card_union_of_disjoint hcop_ru.disjoint_primeFactors, pow_add]
      rw [hbij]
      change ValidDiv P₀ w q at hq_valid
      have hprod_mob : ∑ u ∈ q.divisors, (-1 : ℝ) ^ u.primeFactors.card =
          ∏ _p ∈ q.primeFactors, (1 + (-1 : ℝ)) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_bij (fun u _ => u.primeFactors) ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hu) hq_valid.1.ne')
        · intro u1 hu1 u2 hu2 heq
          have hs1 := hq_valid.2.1.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu1)
          have hs2 := hq_valid.2.1.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu2)
          rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
        · intro S hS
          have hSsub := Finset.mem_powerset.mp hS
          refine ⟨∏ p ∈ S, p, ?_, primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp))⟩
          have hdvd : (∏ p ∈ S, p) ∣ q := by
            rw [← Nat.prod_primeFactors_of_squarefree hq_valid.2.1]
            exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub
          exact Nat.mem_divisors.mpr ⟨hdvd, hq_valid.1.ne'⟩
        · intro u _; simp
      rw [hprod_mob]
      by_cases hsr : s = r
      · subst hsr
        have hq1 : q = 1 := Nat.div_self hrv.1
        rw [if_pos rfl, hq1, Nat.primeFactors_one, Finset.prod_empty, mul_one]
      · rw [if_neg hsr]
        have hqne1 : q ≠ 1 := fun h1 => hsr (by rw [← hmul, h1, mul_one])
        have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by have := hq_valid.1; omega)
        obtain ⟨p, hp⟩ := hne
        rw [Finset.prod_eq_zero hp (by norm_num), mul_zero]
    rw [Finset.sum_congr rfl (fun s hs => by rw [hmob s hs])]
    have hrmem : r ∈ D.filter (fun s => r ∣ s) := mem_filter.mpr ⟨hr, dvd_refl r⟩
    rw [Finset.sum_eq_single r (fun s _ hne => by rw [if_neg hne, mul_zero]) (fun h => absurd hrmem h),
        if_pos rfl]
    ring
  calc ∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          (selbergLambda P₀ w R d1 * gFunc P₀ d1) * (selbergLambda P₀ w R d2 * gFunc P₀ d2) *
            ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
        rw [gFunc_lcm_eq hP₀ (mem_filter.mp hd1).2 (mem_filter.mp hd2).2]
        ring
    _ = ∑ r ∈ D, (hFunc P₀ r)⁻¹ *
          (∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d) ^ 2 := by
        have hinner : ∀ d1 ∈ D, ∀ d2 ∈ D,
            ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ =
              ∑ r ∈ D, if r ∣ d1 ∧ r ∣ d2 then (hFunc P₀ r)⁻¹ else 0 := by
          intro d1 hd1 d2 hd2
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r
          simp only [Nat.mem_divisors, mem_filter, mem_Icc, D]
          have hd1v := (mem_filter.mp hd1).2
          have hd1R := (mem_Icc.mp (mem_filter.mp hd1).1).2
          have hd2v := (mem_filter.mp hd2).2
          constructor
          · rintro ⟨hrg, _⟩
            have hr1 := hrg.trans (Nat.gcd_dvd_left d1 d2)
            have hr2 := hrg.trans (Nat.gcd_dvd_right d1 d2)
            have hrv := validDiv_of_dvd hd1v hr1
            exact ⟨⟨⟨hrv.1, (Nat.le_of_dvd hd1v.1 hr1).trans hd1R⟩, hrv⟩, hr1, hr2⟩
          · rintro ⟨_, hr1, hr2⟩
            exact ⟨Nat.dvd_gcd hr1 hr2, (Nat.gcd_pos_of_pos_left d2 hd1v.1).ne'⟩
        simp_rw [Finset.mul_sum]
        calc ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ (Nat.gcd d1 d2).divisors,
              (selbergLambda P₀ w R d1 * gFunc P₀ d1) * (selbergLambda P₀ w R d2 * gFunc P₀ d2) *
                (hFunc P₀ r)⁻¹
            = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ D,
                if r ∣ d1 ∧ r ∣ d2 then
                  (hFunc P₀ r)⁻¹ * ((selbergLambda P₀ w R d1 * gFunc P₀ d1) *
                    (selbergLambda P₀ w R d2 * gFunc P₀ d2))
                else 0 := by
              refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
              rw [← Finset.mul_sum, hinner d1 hd1 d2 hd2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> ring
          _ = ∑ r ∈ D, (hFunc P₀ r)⁻¹ *
                (∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d) ^ 2 := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext d1; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hsf_r : ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
                  ∑ d ∈ D, if r ∣ d then selbergLambda P₀ w R d * gFunc P₀ d else 0 := Finset.sum_filter _ _
              rw [hsf_r, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              by_cases h1' : r ∣ d1 <;> by_cases h2' : r ∣ d2 <;> simp [h1', h2']
              left; ring
    _ = ∑ r ∈ D, hFunc P₀ r / (GSum P₀ w R) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hz r hr]
        have hhr := (hFunc_pos hP₀ (mem_filter.mp hr).2).ne'
        have hsq : ((-1 : ℝ) ^ r.primeFactors.card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        field_simp
        exact hsq
    _ = 1 / GSum P₀ w R := by
        rw [← Finset.sum_div]
        change GSum P₀ w R / (GSum P₀ w R) ^ 2 = 1 / GSum P₀ w R
        have hG0 := hG.ne'
        field_simp

/-- General Selberg upper bound sieve on any finite set `I` with integer sequence `F : ℕ → ℕ`. -/
theorem selberg_upper {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R)
    (I : Finset ℕ) (F : ℕ → ℕ) (X K_err : ℝ) (hK : 0 ≤ K_err)
    (happrox : ∀ d : ℕ, ValidDiv P₀ w d →
      |((I.filter (fun m => d ∣ F m)).card : ℝ) - gFunc P₀ d * X| ≤ K_err * rho P₀ d) :
    ((I.filter (fun m => ∀ p : ℕ, p.Prime → P₀ < p → p < w → ¬ p ∣ F m)).card : ℝ) ≤
      X / GSum P₀ w R + K_err * (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv P₀ w d), rho P₀ d) ^ 2 := by
  let D := (Icc 1 R).filter (fun d => ValidDiv P₀ w d)
  let S := I.filter (fun m => ∀ p : ℕ, p.Prime → P₀ < p → p < w → ¬ p ∣ F m)
  have hS_weight : ∀ m ∈ S, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 = 1 := by
    intro m hm
    have hm_rough := (mem_filter.mp hm).2
    have hfilt : D.filter (fun d => d ∣ F m) = {1} := by
      ext d
      simp only [mem_filter, mem_singleton, D, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hd1le, _⟩, hdv⟩, hdm⟩
        by_contra hd1
        have hdgt1 : 1 < d := by omega
        obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hdgt1
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hdm
        have hbounds := hdv.2.2 p hp
        exact hm_rough p hpr hbounds.1 hbounds.2 hpd
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hR⟩, validDiv_one P₀ w⟩, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, selbergLambda_one hP₀ hR, one_pow]
  have hstep1 : (S.card : ℝ) ≤ ∑ m ∈ I, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 := by
    have h1 : (S.card : ℝ) = ∑ m ∈ S, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 := by
      rw [Finset.sum_congr rfl hS_weight, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => sq_nonneg _
  have hstep2 :
      ∑ m ∈ I, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) := by
    have hsq : ∀ m ∈ I,
        (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 =
          ∑ d1 ∈ D, ∑ d2 ∈ D,
            if Nat.lcm d1 d2 ∣ F m then selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 else 0 := by
      intro m _
      have hsf_m : ∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d =
          ∑ d ∈ D, if d ∣ F m then selbergLambda P₀ w R d else 0 := Finset.sum_filter _ _
      rw [hsf_m, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases h1 : d1 ∣ F m <;> by_cases h2 : d2 ∣ F m <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hstep3 :
      ∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
          ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) ≤
      (∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X +
      K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := by
    have hsplit :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) -
        (∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => by ring
    suffices h :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X) ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, K_err * (rho P₀ d1 * rho P₀ d2) by
      have hmul_pull : ∑ d1 ∈ D, ∑ d2 ∈ D, K_err * (rho P₀ d1 * rho P₀ d2) =
          K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d1 _ => (Finset.mul_sum _ _ _).symm
      linarith
    refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
    have h1v := (mem_filter.mp hd1).2
    have h2v := (mem_filter.mp hd2).2
    have hlcmv := validDiv_lcm h1v h2v
    have hrem := happrox (Nat.lcm d1 d2) hlcmv
    have hlam1 := abs_selbergLambda_le_one (P₀ := P₀) (w := w) (R := R) (d := d1) hP₀ hR
    have hlam2 := abs_selbergLambda_le_one (P₀ := P₀) (w := w) (R := R) (d := d2) hP₀ hR
    have hrho_lcm : rho P₀ (Nat.lcm d1 d2) ≤ rho P₀ d1 * rho P₀ d2 := by
      unfold rho
      rw [if_pos ⟨hlcmv.2.1, fun p hp => (hlcmv.2.2 p hp).1⟩,
          if_pos ⟨h1v.2.1, fun p hp => (h1v.2.2 p hp).1⟩,
          if_pos ⟨h2v.2.1, fun p hp => (h2v.2.2 p hp).1⟩, ← pow_add]
      have hcard : (Nat.lcm d1 d2).primeFactors.card ≤ d1.primeFactors.card + d2.primeFactors.card := by
        have hsub : (Nat.lcm d1 d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          rw [mem_union]
          rcases hpr.dvd_mul.mp hdvd with h | h
          · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hpr, h, h1v.1.ne'⟩)
          · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, h, h2v.1.ne'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact pow_le_pow_right₀ (by norm_num) hcard
    calc selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X)
        ≤ |selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X)| :=
          le_abs_self _
      _ = |selbergLambda P₀ w R d1| * |selbergLambda P₀ w R d2| *
            |((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * (K_err * rho P₀ (Nat.lcm d1 d2)) := by
          have h12 : |selbergLambda P₀ w R d1| * |selbergLambda P₀ w R d2| ≤ 1 * 1 :=
            mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one
          exact mul_le_mul h12 hrem (abs_nonneg _) (by positivity)
      _ ≤ K_err * (rho P₀ d1 * rho P₀ d2) := by
          rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left hrho_lcm hK
  have hquad := selberg_quad_eq (P₀ := P₀) (w := w) (R := R) hP₀ hR
  have hsq_rho : ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 = (∑ d ∈ D, rho P₀ d) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  calc (S.card : ℝ)
      ≤ (∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X +
        K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := (hstep1.trans_eq hstep2).trans hstep3
    _ = 1 / GSum P₀ w R * X + K_err * (∑ d ∈ D, rho P₀ d) ^ 2 := by rw [hquad, hsq_rho]
    _ = X / GSum P₀ w R + K_err * (∑ d ∈ D, rho P₀ d) ^ 2 := by ring

/-- Rankin lower bound on the truncated Selberg denominator. -/
theorem rankin_GSum_lower {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) (α : ℝ) (hα : 0 < α) :
    1 - (R : ℝ) ^ (-α) * Real.exp
      (∑ p ∈ (Ioo P₀ w).filter Nat.Prime, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) ≤
    GSum P₀ w R * V7 P₀ w := by
  let Pset := (Ioo P₀ w).filter Nat.Prime
  have hV_inv : ∏ p ∈ Pset, (1 + 7 / ((p : ℝ) - 7)) = (V7 P₀ w)⁻¹ := by
    unfold V7
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp7 : (p : ℝ) - 7 ≠ 0 := by linarith
    field_simp; ring
  have hsum_all : ∑ S ∈ Pset.powerset, ∏ p ∈ S, (7 / ((p : ℝ) - 7)) = (V7 P₀ w)⁻¹ := by
    rw [← Finset.prod_one_add, hV_inv]
  let Good := Pset.powerset.filter (fun S => (∏ p ∈ S, p) ≤ R)
  let Bad := Pset.powerset.filter (fun S => R < ∏ p ∈ S, p)
  have hsplit :
      ∑ S ∈ Good, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) + ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) =
        (V7 P₀ w)⁻¹ := by
    rw [← hsum_all]
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_filter]
      intro S _ h1 h2; omega
    have hunion : Good ∪ Bad = Pset.powerset := by
      ext S; simp only [mem_union, mem_filter, Good, Bad]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : (∏ p ∈ S, p) ≤ R
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hgood_le : ∑ S ∈ Good, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) ≤ GSum P₀ w R := by
    unfold GSum
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (Good : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      have h1sub : S1 ⊆ Pset := Finset.mem_powerset.mp (mem_filter.mp hS1).1
      have h2sub : S2 ⊆ Pset := Finset.mem_powerset.mp (mem_filter.mp hS2).1
      have hp1 : ∀ p ∈ S1, p.Prime := fun p hp => (mem_filter.mp (h1sub hp)).2
      have hp2 : ∀ p ∈ S2, p.Prime := fun p hp => (mem_filter.mp (h2sub hp)).2
      dsimp only at heq
      rw [← primeFactors_prod_primes hp1, ← primeFactors_prod_primes hp2, heq]
    have hsub : Good.image (fun S => ∏ p ∈ S, p) ⊆ (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
      intro r hr
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
      have hSsub : S ⊆ Pset := Finset.mem_powerset.mp (mem_filter.mp hS).1
      have hS_le : (∏ p ∈ S, p) ≤ R := (mem_filter.mp hS).2
      have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
      have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hpS p hp).pos
      have hsf : Squarefree (∏ p ∈ S, p) := by
        clear hpos hr hS_le hS hSsub hinj
        induction S using Finset.induction_on with
        | empty => simp
        | insert p T hpT ih =>
          rw [Finset.prod_insert hpT]
          have hpp : p.Prime := hpS p (mem_insert_self p T)
          have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hpp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hT⟩
      have hval : ValidDiv P₀ w (∏ p ∈ S, p) := by
        refine ⟨hpos, hsf, fun p hp => ?_⟩
        rw [primeFactors_prod_primes hpS] at hp
        exact mem_Ioo.mp (mem_filter.mp (hSsub hp)).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hS_le⟩, hval⟩
    calc ∑ S ∈ Good, ∏ p ∈ S, (7 / ((p : ℝ) - 7))
        = ∑ S ∈ Good, hFunc P₀ (∏ p ∈ S, p) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSsub : S ⊆ Pset := Finset.mem_powerset.mp (mem_filter.mp hS).1
          have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
          have hsf : Squarefree (∏ p ∈ S, p) := by
            clear hS hSsub
            induction S using Finset.induction_on with
            | empty => simp
            | insert p T hpT ih =>
              rw [Finset.prod_insert hpT]
              have hpp : p.Prime := hpS p (mem_insert_self p T)
              have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
              have hcop : p.Coprime (∏ q ∈ T, q) :=
                Nat.Coprime.prod_right fun q hq =>
                  (Nat.coprime_primes hpp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
              exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hT⟩
          unfold hFunc
          rw [if_pos ⟨hsf, fun p hp => by
            rw [primeFactors_prod_primes hpS] at hp
            exact (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1⟩,
            primeFactors_prod_primes hpS]
      _ = ∑ r ∈ Good.image (fun S => ∏ p ∈ S, p), hFunc P₀ r := (Finset.sum_image hinj).symm
      _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hFunc_nonneg hP₀
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hbad_le :
      ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) ≤
        (R : ℝ) ^ (-α) * (V7 P₀ w)⁻¹ *
          Real.exp (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
    calc ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7)))
        ≤ ∑ S ∈ Bad, (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α * (∏ p ∈ S, (7 / ((p : ℝ) - 7))) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSsub : S ⊆ Pset := Finset.mem_powerset.mp (mem_filter.mp hS).1
          have hgt : (R : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast (mem_filter.mp hS).2
          have h1le : 1 ≤ (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α := by
            rw [Real.rpow_neg hRpos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hRpos α)]
            exact Real.rpow_le_rpow hRpos.le hgt.le hα.le
          have hprod_nn : 0 ≤ ∏ p ∈ S, (7 / ((p : ℝ) - 7)) := Finset.prod_nonneg fun p hp => by
            have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
            exact div_nonneg (by norm_num) (by linarith)
          simpa using mul_le_mul_of_nonneg_right h1le hprod_nn
      _ ≤ ∑ S ∈ Pset.powerset, (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α * (∏ p ∈ S, (7 / ((p : ℝ) - 7))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => by
            have hSsub : S ⊆ Pset := Finset.mem_powerset.mp hS
            have hprod_nn : 0 ≤ ∏ p ∈ S, (7 / ((p : ℝ) - 7)) := Finset.prod_nonneg fun p hp => by
              have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
              exact div_nonneg (by norm_num) (by linarith)
            positivity
      _ = (R : ℝ) ^ (-α) * ∏ p ∈ Pset, (1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, Finset.prod_one_add]
          congr 1
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Nat.cast_prod, ← Real.finsetProd_rpow S (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p),
              ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => by ring
      _ = (R : ℝ) ^ (-α) * (V7 P₀ w)⁻¹ *
            ∏ p ∈ Pset, ((1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) / (1 + 7 / ((p : ℝ) - 7))) := by
          rw [← hV_inv, mul_assoc]
          congr 1
          rw [Finset.prod_div_distrib, mul_div_cancel₀]
          exact (Finset.prod_pos fun p hp => by
            have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            linarith).ne'
      _ ≤ (R : ℝ) ^ (-α) * (V7 P₀ w)⁻¹ *
            Real.exp (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
          have hVpos := V7_pos (w := w) hP₀
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.exp_sum]
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have hhp : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            have h1 : 0 ≤ (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α := mul_nonneg hhp.le (Real.rpow_nonneg (by linarith) _)
            have h2 : 0 < 1 + 7 / ((p : ℝ) - 7) := by linarith
            exact div_nonneg (by linarith) h2.le
          · have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have hhp : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            have hden : 1 ≤ 1 + 7 / ((p : ℝ) - 7) := by linarith
            have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ α := Real.one_le_rpow (by linarith) hα.le
            have hfrac : (1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) / (1 + 7 / ((p : ℝ) - 7)) ≤
                1 + (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1) := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith [mul_nonneg hhp.le (sub_nonneg.mpr hp1)]
            exact hfrac.trans (by linarith [Real.add_one_le_exp ((7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1))])
  have hVpos := V7_pos (w := w) hP₀
  have hG_ge : (V7 P₀ w)⁻¹ -
      (R : ℝ) ^ (-α) * (V7 P₀ w)⁻¹ *
        Real.exp (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) ≤ GSum P₀ w R := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hG_ge hVpos.le
  have hsimp : ((V7 P₀ w)⁻¹ -
      (R : ℝ) ^ (-α) * (V7 P₀ w)⁻¹ *
        Real.exp (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1))) *
      V7 P₀ w =
    1 - (R : ℝ) ^ (-α) * Real.exp (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
    have hV0 := hVpos.ne'
    field_simp
  linarith

/-- Exact count of integers in `Icc 1 X` congruent to `r` mod `d` is within `1` of `X / d`. -/
lemma card_mod_Icc_bound (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  set S := (Icc 1 X).filter (fun m => m % d = r)
  have hlo : X / d ≤ S.card := by
    by_cases hr0 : r = 0
    · subst hr0
      have hinj : Set.InjOn (fun k : ℕ => k * d) ↑(Icc 1 (X / d)) := by
        intro a _ b _ heq; exact Nat.eq_of_mul_eq_mul_right hd heq
      have hsub : (Icc 1 (X / d)).image (fun k => k * d) ⊆ S := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk1 := (mem_Icc.mp hk).1
        have hk2 := (mem_Icc.mp hk).2
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 hd, ?_⟩, Nat.mul_mod_left k d⟩
        exact (Nat.mul_le_mul_right d hk2).trans (Nat.div_mul_le_self X d)
      calc X / d = (Icc 1 (X / d)).card := by simp
        _ = ((Icc 1 (X / d)).image (fun k => k * d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
    · -- 1 <= r < d: map k ∈ range (X / d) to k * d + r ∈ S!
      have hinj : Set.InjOn (fun k : ℕ => k * d + r) ↑(range (X / d)) := by
        intro a _ b _ heq
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel heq)
      have hsub : (range (X / d)).image (fun k => k * d + r) ⊆ S := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk2 : k < X / d := mem_range.mp hk
        have hle : k * d + r ≤ X := by
          have h1 : (k + 1) * d ≤ (X / d) * d := Nat.mul_le_mul_right d hk2
          have h2 : (X / d) * d ≤ X := Nat.div_mul_le_self X d
          nlinarith
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      calc X / d = (range (X / d)).card := by simp
        _ = ((range (X / d)).image (fun k => k * d + r)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
  have hhi : S.card ≤ X / d + 1 := by
    have hinj : Set.InjOn (fun m : ℕ => m / d) ↑S := by
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hm1).2
      have h2 := (mem_filter.mp hm2).2
      have hd1 := Nat.div_add_mod m1 d
      have hd2 := Nat.div_add_mod m2 d
      rw [heq] at hd1
      omega
    have hsub : S.image (fun m => m / d) ⊆ range (X / d + 1) := by
      intro q hq
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
      have hmX := (mem_Icc.mp (mem_filter.mp hm).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmX))
    calc S.card = (S.image (fun m => m / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (X / d + 1)).card := Finset.card_le_card hsub
      _ = X / d + 1 := by simp
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Nat.div_mul_le_self X d
  have hdiv_lt : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    have hlt : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d
      have := Nat.mod_lt X hd
      nlinarith
    have hlt' : (X : ℝ) < (((X / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    linarith
  have hlo' : ((X / d : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlo
  have hhi' : (S.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith


/-- The divisibility classes of a sequence of products with seven roots at each sieving prime. -/
structure Forms where
  P₀ : ℕ
  F : ℕ → ℕ
  periodic : ∀ {d n : ℕ}, 0 < d → (d ∣ F n ↔ d ∣ F (n % d))
  roots : ∀ p : ℕ, p.Prime → P₀ < p → ((range p).filter (fun r => p ∣ F r)).card = 7

/-- A squarefree modulus supported on the sieving primes has seven roots per prime factor. -/
lemma card_roots_squarefree (fm : Forms) {d : ℕ}
    (hd0 : 0 < d) (hsf : Squarefree d) (hgt : ∀ p ∈ d.primeFactors, fm.P₀ < p) :
    ((range d).filter (fun r => d ∣ fm.F r)).card = 7 ^ d.primeFactors.card := by
  induction hd_card : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra hne
      have hne' := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
      have := Finset.card_pos.mpr hne'
      omega
    subst hd1
    simp
  | succ k ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpP : fm.P₀ < p := hgt p hp
    set q := d / p
    have hmul : p * q = d := Nat.mul_div_cancel' hpd
    have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hpr.pos
    have hqsf : Squarefree q := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hcop : p.Coprime q := by
      refine Nat.coprime_of_dvd fun l hl hlp hlq => ?_
      have : l * l ∣ d := by rw [← hmul]; exact mul_dvd_mul hlp hlq
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf l hl) this
    have hqgt : ∀ l ∈ q.primeFactors, fm.P₀ < l := fun l hl =>
      hgt l (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpd) hd0.ne' hl)
    have hpf_eq : d.primeFactors = insert p q.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hpr.ne_zero hq0.ne', hpr.primeFactors]
      ext l; simp
    have hp_not_q : p ∉ q.primeFactors := by
      intro hmem
      have : p ∣ q := Nat.dvd_of_mem_primeFactors hmem
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) this)
    have hqcard : q.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_q] at hd_card
      omega
    have ihq := ih hq0 hqsf hqgt hqcard
    have ihp := fm.roots p hpr hpP
    set Rd := (range d).filter (fun r => d ∣ fm.F r)
    set Rp := (range p).filter (fun r => p ∣ fm.F r)
    set Rq := (range q).filter (fun r => q ∣ fm.F r)
    have hbij : Rd.card = (Rp ×ˢ Rq).card := by
      refine Finset.card_bij (fun r _ => (r % p, r % q)) ?_ ?_ ?_
      · intro r hr
        have hdr := (mem_filter.mp hr).2
        have hpr' : p ∣ fm.F (r % p) := (fm.periodic hpr.pos).mp (hpd.trans hdr)
        have hqr' : q ∣ fm.F (r % q) := (fm.periodic hq0).mp ((Nat.div_dvd_of_dvd hpd).trans hdr)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hpr.pos), hpr'⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hq0), hqr'⟩⟩
      · intro r1 hr1 r2 hr2 heq
        have h1lt : r1 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr1).1
        have h2lt : r2 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr2).1
        have hp_eq : r1 ≡ r2 [MOD p] := congrArg Prod.fst heq
        have hq_eq : r1 ≡ r2 [MOD q] := congrArg Prod.snd heq
        have hpq_eq : r1 ≡ r2 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hq_eq⟩
        change r1 % (p * q) = r2 % (p * q) at hpq_eq
        rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hpq_eq
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        let c := Nat.chineseRemainder hcop a b
        have hc_lt : c.val < d := by rw [← hmul]; exact Nat.chineseRemainder_lt_mul hcop a b hpr.ne_zero hq0.ne'
        have hca : c.val % p = a := by
          have := c.property.1; change c.val % p = a % p at this
          rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)] at this
        have hcb : c.val % q = b := by
          have := c.property.2; change c.val % q = b % q at this
          rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at this
        have hpc : p ∣ fm.F c.val := (fm.periodic hpr.pos).mpr (by rw [hca]; exact (mem_filter.mp ha).2)
        have hqc : q ∣ fm.F c.val := (fm.periodic hq0).mpr (by rw [hcb]; exact (mem_filter.mp hb).2)
        have hdc : d ∣ fm.F c.val := hmul ▸ hcop.mul_dvd_of_dvd_of_dvd hpc hqc
        exact ⟨c.val, mem_filter.mpr ⟨mem_range.mpr hc_lt, hdc⟩, Prod.ext hca hcb⟩
    rw [hbij, Finset.card_product, ihp, ihq, pow_succ']

/-- Each residue class contributes at most one unit of error to the interval count. -/
lemma count_dvd_approx (fm : Forms) (X d : ℕ)
    (hd0 : 0 < d) (hsf : Squarefree d) (hgt : ∀ p ∈ d.primeFactors, fm.P₀ < p) :
    |(((Icc 1 X).filter (fun m => d ∣ fm.F m)).card : ℝ) - gFunc fm.P₀ d * (X : ℝ)| ≤ rho fm.P₀ d := by
  set R := (range d).filter (fun r => d ∣ fm.F r)
  have hRcard : R.card = 7 ^ d.primeFactors.card := card_roots_squarefree fm hd0 hsf hgt
  have hpart : ((Icc 1 X).filter (fun m => d ∣ fm.F m)).card =
      ∑ r ∈ R, ((Icc 1 X).filter (fun m => m % d = r)).card := by
    have hbij : (Icc 1 X).filter (fun m => d ∣ fm.F m) =
        R.biUnion (fun r => (Icc 1 X).filter (fun m => m % d = r)) := by
      ext m
      simp only [mem_filter, mem_biUnion, R, mem_range]
      constructor
      · rintro ⟨hm, hdvd⟩
        exact ⟨m % d, ⟨Nat.mod_lt m hd0, (fm.periodic hd0).mp hdvd⟩, hm, rfl⟩
      · rintro ⟨r, ⟨_, hr⟩, hm, rfl⟩
        exact ⟨hm, (fm.periodic hd0).mpr hr⟩
    rw [hbij, Finset.card_biUnion]
    intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((mem_filter.mp hm1).2.symm.trans (mem_filter.mp hm2).2)
  have hrho : rho fm.P₀ d = (R.card : ℝ) := by
    unfold rho
    rw [if_pos ⟨hsf, hgt⟩, hRcard]
    push_cast; rfl
  have hg : gFunc fm.P₀ d * (X : ℝ) = ∑ _r ∈ R, ((X : ℝ) / (d : ℝ)) := by
    unfold gFunc
    rw [hrho, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpart, Nat.cast_sum, hg, ← Finset.sum_sub_distrib, hrho]
  calc |∑ r ∈ R, ((((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R, |(((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => card_mod_Icc_bound X d r hd0 (mem_range.mp (mem_filter.mp hr).1)
    _ = (R.card : ℝ) := by simp


private theorem rho_le_nat {P w d : ℕ} (hP : 100 ≤ P) (hd : ValidDiv P w d) :
    rho P d ≤ d := by
  rw [rho, if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  calc
    (7 : ℝ) ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (7 : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
      exact_mod_cast (show 7 ≤ p from (by omega : 7 ≤ P).trans (hd.2.2 p hp).1.le)
    _ = d := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.2.1]

private theorem sieve_error_le {P w R : ℕ} (hP : 100 ≤ P) :
    (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv P w d), rho P d) ^ 2 ≤ (R : ℝ) ^ 4 := by
  let D := (Icc 1 R).filter (fun d => ValidDiv P w d)
  have hcard : D.card ≤ R := (Finset.card_filter_le _ _).trans (by simp)
  have hs : ∑ d ∈ D, rho P d ≤ (R : ℝ) ^ 2 := calc
    ∑ d ∈ D, rho P d ≤ ∑ _d ∈ D, (R : ℝ) :=
      Finset.sum_le_sum fun d hd => (rho_le_nat hP (mem_filter.mp hd).2).trans
        (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2)
    _ = (D.card : ℝ) * R := by simp
    _ ≤ (R : ℝ) ^ 2 := by rw [pow_two]; gcongr
  calc
    (∑ d ∈ D, rho P d) ^ 2 ≤ ((R : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => by unfold rho; split_ifs <;> positivity) hs _
    _ = (R : ℝ) ^ 4 := by ring

private theorem rankin_sum_le {P k : ℕ} (hP : 100 ≤ P) (hk : 0 < k) :
    let w : ℕ := 2 ^ k
    ∑ p ∈ (Ioo P w).filter Nat.Prime,
        (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ ((Real.log w)⁻¹) - 1) ≤ 168 := by
  let w : ℕ := 2 ^ k
  let S := (Ioo P w).filter Nat.Prime
  change ∑ p ∈ S, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ ((Real.log w)⁻¹) - 1) ≤ 168
  have hwlog : Real.log w = (k : ℝ) * Real.log 2 := by simp [w, Real.log_pow]
  have hwpos : 0 < Real.log w := by rw [hwlog]; exact mul_pos (by exact_mod_cast hk) (by positivity)
  have hterm : ∀ p ∈ S,
      (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ ((Real.log w)⁻¹) - 1) ≤
        (42 / Real.log w) * (Real.log p / p) := by
    intro p hp
    have hpw : P < p ∧ p < w := mem_Ioo.mp (mem_filter.mp hp).1
    have hp100 : (100 : ℝ) < p := by exact_mod_cast hP.trans_lt hpw.1
    have hp0 : (0 : ℝ) < p := by linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hlogle : Real.log p ≤ Real.log w := Real.log_le_log hp0 (by exact_mod_cast hpw.2.le)
    let t := Real.log p / Real.log w
    have ht0 : 0 ≤ t := div_nonneg hlog0 hwpos.le
    have ht1 : t ≤ 1 := (div_le_one hwpos).mpr hlogle
    have hexp : Real.exp t - 1 ≤ t * Real.exp t := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    have hsmall : (p : ℝ) ^ ((Real.log w)⁻¹) - 1 ≤ 3 * t := by
      rw [Real.rpow_def_of_pos hp0, ← div_eq_mul_inv]
      change Real.exp t - 1 ≤ 3 * t
      have h := (Real.exp_le_exp.mpr ht1).trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      exact hexp.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h ht0)
    have hcoeff : (7 : ℝ) / ((p : ℝ) - 7) ≤ 14 / p := by
      rw [div_le_div_iff₀ (by linarith) hp0]
      linarith
    calc
      (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ ((Real.log w)⁻¹) - 1)
          ≤ (7 / ((p : ℝ) - 7)) * (3 * t) :=
        mul_le_mul_of_nonneg_left hsmall (div_nonneg (by norm_num) (by linarith))
      _ ≤ (14 / (p : ℝ)) * (3 * t) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (42 / Real.log w) * (Real.log p / p) := by dsimp [t]; ring
  have hsub : S ⊆ w.primesBelow := by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨(mem_Ioo.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hsum : ∑ p ∈ S, Real.log p / (p : ℝ) ≤ 4 * Real.log w := by
    rw [hwlog, ← mul_assoc]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => div_nonneg
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)) (by positivity))).trans
      (sum_prime_log_div_le_dyadic k)
  calc
    _ ≤ ∑ p ∈ S, (42 / Real.log w) * (Real.log p / p) := Finset.sum_le_sum hterm
    _ = (42 / Real.log w) * ∑ p ∈ S, Real.log p / p := (Finset.mul_sum _ _ _).symm
    _ ≤ (42 / Real.log w) * (4 * Real.log w) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 168 := by field_simp; norm_num

private theorem half_le_GSum_mul {P k : ℕ} (hP : 100 ≤ P) (hk : 0 < k) :
    1 / 2 ≤ GSum P (2 ^ k) (2 ^ (1000 * k)) * V7 P (2 ^ k) := by
  let w : ℕ := 2 ^ k
  let R : ℕ := 2 ^ (1000 * k)
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hwlog : Real.log w = (k : ℝ) * Real.log 2 := by simp [w, Real.log_pow]
  have hRlog : Real.log R = 1000 * Real.log w := by
    rw [hwlog]
    simp only [R, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    ring
  have hwpos : 0 < Real.log w := by rw [hwlog]; exact mul_pos (by exact_mod_cast hk) (by positivity)
  let α := (Real.log w)⁻¹
  have hrank := rankin_GSum_lower hP hR (w := w) α (by dsimp [α]; positivity)
  have hpow : (R : ℝ) ^ (-α) = Real.exp (-1000) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < R), hRlog]
    congr 1
    dsimp [α]
    field_simp
  rw [hpow, ← Real.exp_add] at hrank
  have hsum := rankin_sum_le (k := k) hP hk
  change ∑ p ∈ (Ioo P w).filter Nat.Prime,
      (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1) ≤ 168 at hsum
  have htail : Real.exp (-1000 + ∑ p ∈ (Ioo P w).filter Nat.Prime,
      (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    apply Real.exp_le_exp.mpr
    linarith [Real.log_two_lt_d9]
  change 1 / 2 ≤ GSum P w R * V7 P w
  linarith

private theorem sifted_interval (fm : Forms) (X k : ℕ) (hP : 100 ≤ fm.P₀) (hk : 0 < k) :
    let w : ℕ := 2 ^ k
    let R : ℕ := 2 ^ (1000 * k)
    (((Icc 1 X).filter (fun n => ∀ p : ℕ, p.Prime → fm.P₀ < p → p < w →
        ¬ p ∣ fm.F n)).card : ℝ) ≤ 2 * X * V7 fm.P₀ w + (R : ℝ) ^ 4 := by
  let w : ℕ := 2 ^ k
  let R : ℕ := 2 ^ (1000 * k)
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have happ (d : ℕ) (hd : ValidDiv fm.P₀ w d) :
      |(((Icc 1 X).filter (fun n => d ∣ fm.F n)).card : ℝ) - gFunc fm.P₀ d * X| ≤
        1 * rho fm.P₀ d := by
    rw [one_mul]
    exact count_dvd_approx fm X d hd.1 hd.2.1 (fun p hp => (hd.2.2 p hp).1)
  have hbound := selberg_upper hP hR (Icc 1 X) fm.F X 1 (by norm_num) happ
  rw [one_mul] at hbound
  change _ ≤ 2 * (X : ℝ) * V7 fm.P₀ w + (R : ℝ) ^ 4
  refine hbound.trans (add_le_add ?_ (sieve_error_le (w := w) (R := R) hP))
  have hg := GSum_pos (w := w) hP hR
  have hhalf := half_le_GSum_mul hP hk
  change 1 / 2 ≤ GSum fm.P₀ w R * V7 fm.P₀ w at hhalf
  rw [div_le_iff₀ hg]
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * (X : ℝ))
  linarith only [hmul, show 2 * (X : ℝ) * V7 fm.P₀ w * GSum fm.P₀ w R =
    2 * X * (GSum fm.P₀ w R * V7 fm.P₀ w) by ring]

private theorem V7_le_euler {P w : ℕ} (hP : 100 ≤ P) (hPw : P < w) :
    V7 P w ≤ (Real.exp 32 * (Real.log P + 2) ^ 16 / Real.log w) ^ 7 := by
  let S := (Ioo P w).filter Nat.Prime
  let f (p : ℕ) := 1 - 1 / (p : ℝ)
  let A := ∏ p ∈ S, f p
  let E (v : ℕ) := ∏ p ∈ v.primesBelow, (f p)⁻¹
  have hf (p : ℕ) (hp : p.Prime) : 0 < f p := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have hS (p : ℕ) (hp : p ∈ S) : P < p ∧ p < w ∧ p.Prime := by
    obtain ⟨hl, hh⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioo.mp hl).1, (mem_Ioo.mp hl).2, hh⟩
  have hA : 0 < A := Finset.prod_pos fun p hp => hf p (hS p hp).2.2
  have hV : V7 P w ≤ A ^ 7 := by
    change (∏ p ∈ S, (1 - 7 / (p : ℝ))) ≤ A ^ 7
    rw [show A ^ 7 = ∏ p ∈ S, f p ^ 7 by rw [Finset.prod_pow]]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp100 : (100 : ℝ) < p := by exact_mod_cast hP.trans_lt (hS p hp).1
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · have h0 : 0 ≤ (1 : ℝ) / p := by positivity
      have h1 : (1 : ℝ) / p ≤ 1 := by linarith [hf p (hS p hp).2.2]
      have hBernoulli (n : ℕ) : 1 - (n : ℝ) * (1 / (p : ℝ)) ≤ f p ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.cast_succ]
          calc
            1 - ((n : ℝ) + 1) * (1 / (p : ℝ)) ≤
                (1 - (n : ℝ) * (1 / (p : ℝ))) * f p := by
              dsimp [f]
              nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ((1 : ℝ) / p))]
            _ ≤ f p ^ n * f p := mul_le_mul_of_nonneg_right ih (hf p (hS p hp).2.2).le
      simpa only [Nat.cast_ofNat, mul_one_div] using hBernoulli 7
  have hdis : Disjoint (P + 1).primesBelow S := by
    rw [Finset.disjoint_left]
    intro p hp hps
    have := (Nat.mem_primesBelow.mp hp).1
    have := (hS p hps).1
    omega
  have hsplit : w.primesBelow = (P + 1).primesBelow ∪ S := by
    ext p
    simp only [mem_union, Nat.mem_primesBelow, S, mem_filter, mem_Ioo]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases hh : p ≤ P
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, hlt⟩, hp⟩
    · rintro (⟨hl, hp⟩ | ⟨⟨_, hl⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hl, hp⟩
  have hEeq : E w = E (P + 1) * A⁻¹ := by
    simp only [E, hsplit, Finset.prod_union hdis, A, Finset.prod_inv_distrib, mul_inv]
  have hwsub : w - 1 + 1 = w := by omega
  have hEw : Real.log w ≤ E w := by
    have h := prod_one_sub_inv_ge_log (w - 1) (by omega)
    have hcast : ((w - 1 : ℕ) : ℝ) + 1 = w := by exact_mod_cast hwsub
    rw [hcast, hwsub] at h
    exact h
  have hEP : E (P + 1) ≤ Real.exp 32 * (Real.log P + 2) ^ 16 := by
    have h := prod_one_sub_inv_le (x := (P : ℝ)) (by exact_mod_cast (show 2 ≤ P by omega))
    have he : Real.exp (16 * Real.log (Real.log P + 2)) = (Real.log P + 2) ^ 16 := by
      have hpos : 0 < Real.log (P : ℝ) + 2 := by
        linarith [Real.log_natCast_nonneg P]
      simpa only [Nat.cast_ofNat, Real.exp_log hpos] using Real.exp_nat_mul (Real.log (Real.log P + 2)) 16
    rw [Nat.floor_natCast, Real.exp_add, he, mul_comm] at h
    exact h
  have hwpos : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hAub : A ≤ Real.exp 32 * (Real.log P + 2) ^ 16 / Real.log w := by
    rw [le_div_iff₀ hwpos, mul_comm A]
    have h := mul_le_mul_of_nonneg_right hEw hA.le
    rw [hEeq, mul_assoc, inv_mul_cancel₀ hA.ne', mul_one] at h
    exact h.trans hEP
  exact hV.trans (pow_le_pow_left₀ hA.le hAub _)

private def scaledOffsets (a b c t : ℕ) : Fin 7 → ℕ :=
  ![33, 90 * a + 39, 90 * a + 90 * b + 51, 90 * a + 90 * b + 90 * c + 57,
    30 * a + 35, 90 * a + 90 * b + 60 * c + 55, 33 + 3 * t]

private def primeValues (a b c t n : ℕ) : Fin 7 → ℕ :=
  ![30 * n + 11, 30 * n + 30 * a + 13, 30 * n + 30 * a + 30 * b + 17,
    30 * n + 30 * a + 30 * b + 30 * c + 19, 18 * n + 6 * a + 7,
    18 * n + 18 * a + 18 * b + 12 * c + 11, 30 * n + 11 + t]

private def scale : Fin 7 → ℕ := ![3, 3, 3, 3, 5, 5, 3]

private theorem scale_mul_value (a b c t n : ℕ) (i : Fin 7) :
    scale i * primeValues a b c t n i = 90 * n + scaledOffsets a b c t i := by
  fin_cases i <;> simp [scale, primeValues, scaledOffsets] <;> ring

private theorem scale_le (i : Fin 7) : 0 < scale i ∧ scale i ≤ 5 := by
  fin_cases i <;> decide

private theorem self_le_primeValues (a b c t n : ℕ) (i : Fin 7) :
    n ≤ primeValues a b c t n i := by
  fin_cases i <;> simp [primeValues] <;> omega

private theorem offsets_injective {a b c t : ℕ}
    (ht : 0 < t) (ht' : t < 30 * a + 30 * b + 30 * c + 8)
    (htq : t ≠ 30 * a + 2) (htr : t ≠ 30 * a + 30 * b + 6) :
    Function.Injective (scaledOffsets a b c t) := by
  intro i j h
  by_contra hij
  fin_cases i <;> fin_cases j <;> simp [scaledOffsets] at h hij ⊢ <;> omega

private theorem offsets_le {a b c t m : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (ht : t < 90 * m) (i : Fin 7) :
    scaledOffsets a b c t i ≤ 100 + 300 * m := by
  fin_cases i <;> simp [scaledOffsets] <;> omega

private def affineProduct (C : Fin 7 → ℕ) (u n : ℕ) : ℕ :=
  ∏ i : Fin 7, (90 * (n + u) + C i)

private theorem affineProduct_periodic (C : Fin 7 → ℕ) (u : ℕ) {d n : ℕ} (_hd : 0 < d) :
    d ∣ affineProduct C u n ↔ d ∣ affineProduct C u (n % d) := by
  have hn : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have hprod (S : Finset (Fin 7)) :
      (∏ i ∈ S, (90 * (n + u) + C i)) ≡
      (∏ i ∈ S, (90 * (n % d + u) + C i)) [MOD d] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ((((hn.add_right u).mul_left 90).add_right (C i))).mul ih
  have hf : affineProduct C u n ≡ affineProduct C u (n % d) [MOD d] :=
    hprod Finset.univ
  simp only [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => hf.symm.trans h, fun h => hf.trans h⟩

private theorem affineProduct_prime_roots {C : Fin 7 → ℕ} {u P p : ℕ} (hP : 100 ≤ P)
    (hC : ∀ i, C i ≤ P) (hInj : Function.Injective C) (hp : p.Prime) (hpP : P < p) :
    ((range p).filter (fun n => p ∣ affineProduct C u n)).card = 7 := by
  let : Fact p.Prime := ⟨hp⟩
  have h90 : (90 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 90 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 90) hd
    omega
  let root (i : Fin 7) : ZMod p := -(90 * (u : ZMod p) + (C i : ZMod p)) / 90
  have hroot (i : Fin 7) (n : ℕ) :
      p ∣ 90 * (n + u) + C i ↔ (n : ZMod p) = root i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [mul_add, add_assoc, ← eq_neg_iff_add_eq_zero]
    dsimp [root]
    rw [eq_div_iff h90, mul_comm (n : ZMod p)]
  let rv (i : Fin 7) : ℕ := (root i).val
  have hlt : ∀ i, rv i < p := fun i => ZMod.val_lt _
  have hrv (i : Fin 7) (n : ℕ) (hn : n < p) :
      p ∣ 90 * (n + u) + C i ↔ n = rv i := by
    rw [hroot]
    constructor
    · intro h
      simpa [rv, ZMod.val_natCast_of_lt hn] using congrArg ZMod.val h
    · rintro rfl
      exact ZMod.natCast_zmod_val _
  have hrvInj : Function.Injective rv := by
    intro i j h
    have hz : root i = root j := by
      simpa only [rv, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod p)) h
    have hz' := congrArg (fun z : ZMod p => z * 90) hz
    dsimp [root] at hz'
    rw [div_mul_cancel₀ _ h90, div_mul_cancel₀ _ h90] at hz'
    have hcast : (C i : ZMod p) = (C j : ZMod p) :=
      add_left_cancel (neg_injective hz')
    apply hInj
    simpa only [ZMod.val_natCast_of_lt ((hC i).trans_lt hpP),
      ZMod.val_natCast_of_lt ((hC j).trans_lt hpP)] using congrArg ZMod.val hcast
  have hset : (range p).filter (fun n => p ∣ affineProduct C u n) = univ.image rv := by
    apply Finset.ext
    intro n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    simp only [mem_univ, true_and, affineProduct]
    constructor
    · rintro ⟨hn, hd⟩
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      exact ⟨i, ((hrv i n hn).mp hi).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨hlt i, (hp.prime.dvd_finsetProd_iff _).mpr ⟨i, mem_univ _, ?_⟩⟩
      exact (hrv i (rv i) (hlt i)).mpr rfl
  rw [hset, Finset.card_image_of_injective _ hrvInj, Finset.card_univ, Fintype.card_fin]

private def boxLength (m : ℕ) : ℕ := 2 ^ (m ^ 4)
private def sieveExponent (m : ℕ) : ℕ := m ^ 4 / 10000
private def sieveCutoff (m : ℕ) : ℕ := 100 + 300 * m
private def sievePrimeLimit (m : ℕ) : ℕ := 2 ^ sieveExponent m
private def sieveLevel (m : ℕ) : ℕ := 2 ^ (1000 * sieveExponent m)

private theorem eventual_log_power (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, C * (Real.log (sieveCutoff m) + 2) ^ 112 ≤ (m : ℝ) / 2 := by
  have hlo : (fun x : ℝ => Real.log x ^ (112 : ℕ)) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) ((112 : ℕ) : ℝ) (by norm_num)
  have hc : 0 < (2 * C * 2 ^ 112)⁻¹ := by positivity
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := hcast.eventually (hlo.bound hc)
  have hlarge := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (Real.log 400 + 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hh, hlarge] with m hm hsmall hlog
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog0 := Real.log_natCast_nonneg m
  have hlim : Real.log (sieveCutoff m) + 2 ≤ 2 * Real.log m := by
    have hcut : (sieveCutoff m : ℝ) ≤ 400 * (m : ℝ) := by
      exact_mod_cast (show sieveCutoff m ≤ 400 * m by dsimp [sieveCutoff]; omega)
    have hcut0 : (0 : ℝ) < sieveCutoff m := by
      exact_mod_cast (show 0 < sieveCutoff m by dsimp [sieveCutoff]; omega)
    have h := Real.log_le_log hcut0 hcut
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h
    change Real.log 400 + 2 ≤ Real.log m at hlog
    linarith
  change ‖Real.log (m : ℝ) ^ (112 : ℕ)‖ ≤ (2 * C * 2 ^ 112)⁻¹ * ‖(m : ℝ)‖ at hsmall
  rw [Real.norm_of_nonneg (pow_nonneg hlog0 _), Real.norm_of_nonneg hmpos.le] at hsmall
  calc
    C * (Real.log (sieveCutoff m) + 2) ^ 112 ≤ C * (2 * Real.log m) ^ 112 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (sieveCutoff m)]) hlim _) hC.le
    _ = (C * 2 ^ 112) * (Real.log m) ^ 112 := by rw [mul_pow, mul_assoc]
    _ ≤ (C * 2 ^ 112) * ((2 * C * 2 ^ 112)⁻¹ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (m : ℝ) / 2 := by field_simp

private theorem eventual_pow_le_two_pow :
    ∀ᶠ m : ℕ in atTop, (1000 : ℝ) * (m : ℝ) ^ 27 ≤ (2 : ℝ) ^ m := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog0 : 0 < Real.log 2 := by linarith
  have ht : Tendsto (fun m : ℕ => Real.log 2 * (m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlog0
  have hb := ht.eventually ((Real.isLittleO_pow_exp_atTop (n := 27)).bound
    (c := (1000 * 2 ^ (27 : ℕ))⁻¹) (by positivity))
  filter_upwards [hb] with m hm
  let t := Real.log 2 * (m : ℝ)
  have ht0 : 0 ≤ t := by positivity
  change ‖t ^ (27 : ℕ)‖ ≤ (1000 * 2 ^ (27 : ℕ))⁻¹ * ‖Real.exp t‖ at hm
  rw [Real.norm_of_nonneg (pow_nonneg ht0 _), Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  have hmt : (m : ℝ) ≤ 2 * t := by
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) m)
    dsimp [t]
    linarith
  calc
    (1000 : ℝ) * (m : ℝ) ^ 27 ≤ 1000 * (2 * t) ^ 27 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmt _) (by norm_num)
    _ = (1000 * 2 ^ 27) * t ^ 27 := by rw [mul_pow, mul_assoc]
    _ ≤ (1000 * 2 ^ 27) * ((1000 * 2 ^ (27 : ℕ))⁻¹ * Real.exp t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = Real.exp t := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ = (2 : ℝ) ^ m := by
      dsimp [t]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem sieveExponent_ge {m : ℕ} (hm : 10000 ≤ m) : m ≤ sieveExponent m := by
  rw [sieveExponent, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
  have h3 := hm.trans (Nat.le_self_pow (n := 3) (by decide) m)
  calc
    m * 10000 ≤ m * m ^ 3 := Nat.mul_le_mul_left m h3
    _ = m ^ 4 := by ring

private theorem sievePrimeLimit_le_boxLength (m : ℕ) : sievePrimeLimit m ≤ boxLength m := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _)

private theorem eventual_sieve_bound :
    ∀ᶠ m : ℕ in atTop, 0 < sieveExponent m ∧
      90 * (m : ℝ) ^ 27 *
        (2 * (boxLength m : ℝ) * V7 (sieveCutoff m) (sievePrimeLimit m) +
          (sieveLevel m : ℝ) ^ 4) ≤ boxLength m := by
  let C : ℝ := 180 * (40000 * Real.exp 32) ^ 7
  filter_upwards [eventually_ge_atTop (10000 : ℕ), eventual_pow_le_two_pow,
    eventual_log_power C (by positivity)] with m hm hpow hlog
  let k := sieveExponent m
  let X := boxLength m
  let w := sievePrimeLimit m
  let R := sieveLevel m
  let P := sieveCutoff m
  change C * (Real.log (P : ℝ) + 2) ^ 112 ≤ (m : ℝ) / 2 at hlog
  have hmk : m ≤ k := sieveExponent_ge hm
  have hk : 0 < k := by omega
  refine ⟨hk, ?_⟩
  change 90 * (m : ℝ) ^ 27 * (2 * (X : ℝ) * V7 P w + (R : ℝ) ^ 4) ≤ (X : ℝ)
  have hpoww : (1000 : ℝ) * (m : ℝ) ^ 27 ≤ w := by
    apply hpow.trans
    have h : (2 : ℕ) ^ m ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hmk
    exact_mod_cast h
  have hPw : P < w := by
    have h : (m : ℝ) ≤ (m : ℝ) ^ 27 := by exact_mod_cast Nat.le_self_pow (n := 27) (by decide) m
    have h' : (10000 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : (P : ℝ) < (1000 : ℝ) * (m : ℝ) ^ 27 := by
      dsimp [P, sieveCutoff]
      push_cast
      linarith
    exact_mod_cast hp.trans_le hpoww
  have hm4 : m ^ 4 ≤ 20000 * k := by
    have h := Nat.div_add_mod (m ^ 4) 10000
    have hrem := Nat.mod_lt (m ^ 4) (by decide : 0 < 10000)
    change 10000 * k + m ^ 4 % 10000 = m ^ 4 at h
    omega
  have hwlog : Real.log (w : ℝ) = (k : ℝ) * Real.log 2 := by simp [w, k, sievePrimeLimit, Real.log_pow]
  have hlog_lower : (m : ℝ) ^ 4 / 40000 ≤ Real.log (w : ℝ) := by
    have h4 : (m : ℝ) ^ 4 ≤ 20000 * (k : ℝ) := by exact_mod_cast hm4
    have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)
    rw [hwlog]
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hP : 100 ≤ P := by dsimp [P, sieveCutoff]; omega
  have hV := V7_le_euler hP hPw
  have hV' : V7 P w ≤ ((40000 * Real.exp 32) * (Real.log (P : ℝ) + 2) ^ 16 /
      (m : ℝ) ^ 4) ^ 7 := by
    refine hV.trans (pow_le_pow_left₀ (by
      have hwpos : 0 < Real.log (w : ℝ) := lt_of_lt_of_le (by positivity) hlog_lower
      positivity) ?_ _)
    calc
      Real.exp 32 * (Real.log (P : ℝ) + 2) ^ 16 / Real.log (w : ℝ)
          ≤ Real.exp 32 * (Real.log (P : ℝ) + 2) ^ 16 / ((m : ℝ) ^ 4 / 40000) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_lower
      _ = (40000 * Real.exp 32) * (Real.log (P : ℝ) + 2) ^ 16 / (m : ℝ) ^ 4 := by ring
  have hmain : 180 * (m : ℝ) ^ 27 * V7 P w ≤ 1 / 2 := calc
    _ ≤ 180 * (m : ℝ) ^ 27 * (((40000 * Real.exp 32) * (Real.log (P : ℝ) + 2) ^ 16) /
        (m : ℝ) ^ 4) ^ 7 := mul_le_mul_of_nonneg_left hV' (by positivity)
    _ = C * (Real.log (P : ℝ) + 2) ^ 112 / (m : ℝ) := by
      dsimp [C]
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
      field_simp
      ring
    _ ≤ 1 / 2 := (div_le_iff₀ hmpos).mpr (by linarith only [hlog])
  have hwR : (w : ℝ) * (R : ℝ) ^ 4 ≤ X := by
    have h : w * R ^ 4 ≤ X := calc
      w * R ^ 4 = 2 ^ (4001 * k) := by
        change 2 ^ k * (2 ^ (1000 * k)) ^ 4 = _
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ ≤ X := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        exact (Nat.mul_le_mul_right k (by decide : 4001 ≤ 10000)).trans (Nat.mul_div_le _ _)
    exact_mod_cast h
  have herr : 90 * (m : ℝ) ^ 27 * (R : ℝ) ^ 4 ≤ (X : ℝ) / 2 := by
    have hsmall : 2 * (90 * (m : ℝ) ^ 27) ≤ (w : ℝ) := by
      linarith only [hpoww, pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 27]
    have h := (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (R : ℝ) ^ 4)).trans hwR
    linarith
  have hmainX := mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg (α := ℝ) X)
  linarith only [herr, hmainX, show
    90 * (m : ℝ) ^ 27 * (2 * (X : ℝ) * V7 P w + (R : ℝ) ^ 4) =
      (180 * (m : ℝ) ^ 27 * V7 P w) * X + 90 * (m : ℝ) ^ 27 * (R : ℝ) ^ 4 by ring]

private def parameters (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range m).product ((range m).product ((range m).product (range (90 * m))))

private def validOffset (a b c t : ℕ) : Prop :=
  0 < t ∧ t < 30 * a + 30 * b + 30 * c + 8 ∧
    t ≠ 30 * a + 2 ∧ t ≠ 30 * a + 30 * b + 6

private noncomputable def primeRows (X : ℕ) (g : ℕ × ℕ × ℕ × ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n =>
    validOffset g.1 g.2.1 g.2.2.1 g.2.2.2 ∧
      ∀ i, (primeValues g.1 g.2.1 g.2.2.1 g.2.2.2 (n + (X - 1)) i).Prime

private theorem fixed_offsets_bound (m : ℕ) {g : ℕ × ℕ × ℕ × ℕ} (hg : g ∈ parameters m)
    (hk : 0 < sieveExponent m) :
    ((primeRows (boxLength m) g).card : ℝ) ≤
      2 * (boxLength m : ℝ) * V7 (sieveCutoff m) (sievePrimeLimit m) +
        (sieveLevel m : ℝ) ^ 4 := by
  rcases g with ⟨a, b, c, t⟩
  have ⟨ha, hb, hc, ht⟩ : a < m ∧ b < m ∧ c < m ∧ t < 90 * m := by
    simpa [parameters] using hg
  let X := boxLength m
  let P := sieveCutoff m
  let w := sievePrimeLimit m
  have hP : 100 ≤ P := by dsimp [P, sieveCutoff]; omega
  by_cases hv : validOffset a b c t
  · obtain ⟨ht0, ht1, htq, htr⟩ := hv
    let C := scaledOffsets a b c t
    let fm : Forms :=
      ⟨P, affineProduct C (X - 1), affineProduct_periodic C (X - 1),
        fun _ hp hpP => affineProduct_prime_roots hP (offsets_le ha hb hc ht)
          (offsets_injective ht0 ht1 htq htr) hp hpP⟩
    have hsub : primeRows X (a, b, c, t) ⊆
        (Icc 1 X).filter (fun n => ∀ p : ℕ, p.Prime → P < p → p < w → ¬ p ∣ fm.F n) := by
      intro n hn
      obtain ⟨hnI, _, hnpr⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      intro p hp hpP hpw hd
      change p ∣ ∏ i : Fin 7, (90 * (n + (X - 1)) + C i) at hd
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      change p ∣ 90 * (n + (X - 1)) + scaledOffsets a b c t i at hi
      rw [← scale_mul_value a b c t _ i] at hi
      rcases hp.dvd_mul.mp hi with hdscale | hdvalue
      · have hb := scale_le i
        have hle := Nat.le_of_dvd hb.1 hdscale
        omega
      · have heq := (Nat.prime_dvd_prime_iff_eq hp (hnpr i)).mp hdvalue
        have hn1 := (Finset.mem_Icc.mp hnI).1
        have hXn : X ≤ n + (X - 1) := by omega
        have hlarge := (sievePrimeLimit_le_boxLength m).trans
          (hXn.trans (self_le_primeValues a b c t _ i))
        exact (not_lt_of_ge hlarge) (heq ▸ hpw)
    exact (by exact_mod_cast Finset.card_le_card hsub :
      ((primeRows X (a, b, c, t)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => ∀ p : ℕ, p.Prime → P < p → p < w → ¬ p ∣ fm.F n)).card : ℝ)).trans
      (sifted_interval fm X (sieveExponent m) hP hk)
  · have hzero : primeRows X (a, b, c, t) = ∅ := by
      simp [primeRows, hv]
    change ((primeRows X (a, b, c, t)).card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    have hV : 0 < V7 (sieveCutoff m) (sievePrimeLimit m) := V7_pos hP
    positivity

end A358149

open A358149 Finset Nat Filter in
theorem OMA.solution : OMA.R_oeis_a358149_R1.H2 := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp eventual_sieve_bound
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hk, hbd⟩ := hM m hm
  let X := boxLength m
  let p (z : ℕ × ℕ × ℕ × ℕ) := 30 * z.1 + 11
  let q (z : ℕ × ℕ × ℕ × ℕ) := p z + 30 * z.2.1 + 2
  let r (z : ℕ × ℕ × ℕ × ℕ) := q z + 30 * z.2.2.1 + 4
  let s (z : ℕ × ℕ × ℕ × ℕ) := r z + 30 * z.2.2.2 + 2
  let B := (Ico X (2 * X)).product ((range m).product ((range m).product (range m)))
  let T := B.filter fun z => (p z).Prime ∧ (q z).Prime ∧ (r z).Prime ∧ (s z).Prime ∧
    (18 * z.1 + 6 * z.2.1 + 7).Prime ∧
    (18 * z.1 + 18 * z.2.1 + 18 * z.2.2.1 + 12 * z.2.2.2 + 11).Prime
  let E (z : ℕ × ℕ × ℕ × ℕ) := (Ioo (p z) (s z)).filter
    fun d => d.Prime ∧ d ≠ q z ∧ d ≠ r z
  change m ^ 23 * (∑ z ∈ T, (E z).card) ≤ X
  let relabel : (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) → (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) :=
    fun u => ⟨(u.1.2.1, u.1.2.2.1, u.1.2.2.2, u.2 - p u.1), u.1.1 + 1 - X⟩
  have hcount : (T.sigma E).card ≤ ((parameters m).sigma (primeRows X)).card := by
    apply Finset.card_le_card_of_injOn relabel
    · rintro ⟨⟨n, a, b, c⟩, d⟩ hu
      obtain ⟨hT, hE⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hB, hp0, hq0, hr0, hs0, hl0, hu0⟩ := Finset.mem_filter.mp hT
      obtain ⟨hI, haB, hbB, hcB⟩ := Finset.mem_product.mp hB |>.imp_right
        (fun hh => Finset.mem_product.mp hh |>.imp_right Finset.mem_product.mp)
      have ⟨hn0, hn1⟩ := Finset.mem_Ico.mp hI
      have ha := Finset.mem_range.mp haB
      have hb := Finset.mem_range.mp hbB
      have hc := Finset.mem_range.mp hcB
      change X ≤ n at hn0
      change n < 2 * X at hn1
      change a < m at ha
      change b < m at hb
      change c < m at hc
      obtain ⟨hgap, hd0, hdq, hdr⟩ := Finset.mem_filter.mp hE
      obtain ⟨hdlo, hdhi⟩ := Finset.mem_Ioo.mp hgap
      dsimp [p, q, r, s] at hp0 hq0 hr0 hs0 hdlo hdhi hdq hdr
      let t := d - p (n, a, b, c)
      let j := n + 1 - X
      have hj : j + (X - 1) = n := by
        have hXpos : 0 < X := by dsimp [X, boxLength]; positivity
        dsimp [j]
        omega
      have hjmem : j ∈ Icc 1 X := by
        dsimp [j]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have ht0 : 0 < t := by dsimp [t, p]; omega
      have ht1 : t < 30 * a + 30 * b + 30 * c + 8 := by dsimp [t, p]; omega
      have htq : t ≠ 30 * a + 2 := by dsimp [t, p]; omega
      have htr : t ≠ 30 * a + 30 * b + 6 := by dsimp [t, p]; omega
      have ht : t < 90 * m := by omega
      change (⟨(a, b, c, t), j⟩ : Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) ∈
        (parameters m).sigma (primeRows X)
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · simp [parameters, ha, hb, hc, ht]
      · classical
        refine Finset.mem_filter.mpr ⟨hjmem, ⟨ht0, ht1, htq, htr⟩, ?_⟩
        intro i
        change (primeValues a b c t (j + (X - 1)) i).Prime
        rw [hj]
        fin_cases i <;> simp [primeValues]
        · exact hp0
        · convert hq0 using 1
          omega
        · convert hr0 using 1
          omega
        · convert hs0 using 1
          omega
        · exact hl0
        · exact hu0
        · convert hd0 using 1
          dsimp [t, p]
          omega
    · have hsource (u : Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) (hu : u ∈ T.sigma E) :
          X ≤ u.1.1 ∧ p u.1 ≤ u.2 := by
        obtain ⟨hz, hd⟩ := Finset.mem_sigma.mp hu
        exact ⟨(Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).1,
          (Finset.mem_Ioo.mp (Finset.mem_filter.mp hd).1).1.le⟩
      intro u hu v hv he
      obtain ⟨hun, hup⟩ := hsource u hu
      obtain ⟨hvn, hvp⟩ := hsource v hv
      have eg := congrArg Sigma.fst he
      have ej := congrArg (fun x : Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ => x.2) he
      change u.1.1 + 1 - X = v.1.1 + 1 - X at ej
      have en : u.1.1 = v.1.1 := by omega
      have ea : u.1.2.1 = v.1.2.1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.1) eg
      have eb : u.1.2.2.1 = v.1.2.2.1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) eg
      have ec : u.1.2.2.2 = v.1.2.2.2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) eg
      have ez : u.1 = v.1 := Prod.ext en (Prod.ext ea (Prod.ext eb ec))
      have et := congrArg (fun x => x.2.2.2) eg
      change u.2 - p u.1 = v.2 - p v.1 at et
      have ed : u.2 = v.2 := by
        rw [ez] at et hup
        omega
      exact Sigma.ext ez (heq_of_eq ed)
  let U := 2 * (X : ℝ) * V7 (sieveCutoff m) (sievePrimeLimit m) + (sieveLevel m : ℝ) ^ 4
  have hcard : ((parameters m).card : ℝ) = 90 * (m : ℝ) ^ 4 := by
    simp [parameters, Finset.card_product]
    ring
  have hsum : ((∑ z ∈ T, (E z).card : ℕ) : ℝ) ≤ 90 * (m : ℝ) ^ 4 * U := calc
    _ = ((T.sigma E).card : ℝ) := by rw [Finset.card_sigma]
    _ ≤ (((parameters m).sigma (primeRows X)).card : ℝ) := by exact_mod_cast hcount
    _ = ∑ g ∈ parameters m, ((primeRows X g).card : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _g ∈ parameters m, U :=
      Finset.sum_le_sum fun g hg => fixed_offsets_bound m hg hk
    _ = 90 * (m : ℝ) ^ 4 * U := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hscaled := mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 23)
  have heq : (m : ℝ) ^ 23 * (90 * (m : ℝ) ^ 4 * U) = 90 * (m : ℝ) ^ 27 * U := by ring
  rw [heq] at hscaled
  exact_mod_cast hscaled.trans hbd
