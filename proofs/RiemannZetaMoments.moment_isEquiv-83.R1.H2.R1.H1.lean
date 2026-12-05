import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1
import Mathlib

/-! Step H1 of reduction RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1 (off-diagonal terms).

Everything in the namespace `ZetaMomentsH2Proof` up to `offDiag_sum_bound` is copied unchanged
from the merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean` on main (the
proof of the parent step; credit to its author). That lemma bounds the off-diagonal sum by
`200 N (log 2N + 1)^3` with `N = ⌊T/(2π)⌋`; the last theorem below rewrites the step's sum into
that form and concludes `o(T log⁴ T)` as the parent proof does. -/

/-!
# Proof of `RiemannZetaMoments.moment_isEquiv-83.R1.H2`

We prove off-diagonal and oscillatory cross-term cancellation for the balanced
approximate functional equation model of `ζ(1/2 + it)²`:
`(∫₀ᵀ ‖M t‖² - 2 ∫₀ᵀ ∑_{1 ≤ n ≤ ⌊t/(2π)⌋₊} d(n)² / n) =o[atTop] (T * (log T)⁴)`.
-/

namespace ZetaMomentsH2Proof

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

/- ### Section 1: Elementary Harmonic, Square-Root, and Divisor Bounds -/

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by linarith
      have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((Real.sqrt (n : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (Real.sqrt ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N / a : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N : ℝ) / (a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact Nat.cast_div_le
    _ = 2 * Real.sqrt (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
        have hne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : Nat.sqrt x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ Nat.sqrt x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ Nat.sqrt x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun a => a ≤ Nat.sqrt x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine Finset.card_le_card_of_injOn (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, sHi, sLo, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : Nat.sqrt x < a := Nat.lt_of_not_ge hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : Nat.sqrt x < x / a := Nat.lt_of_not_ge hle
      have hprod : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [Nat.mul_div_cancel' ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, sHi, Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := Nat.mul_div_cancel' ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := Nat.mul_div_cancel' ha₂.1.1
      have hpos : 0 < x / a₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ha₁.1.1)
        (Nat.pos_of_dvd_of_pos ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (Finset.Icc 1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((Finset.Icc 1 R).filter (fun a => a ∣ x)).card := by
    have hsub := Finset.card_le_card hlo_sub
    omega
  have hrw : (((Finset.Icc 1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (Finset.range (N / L + 1)).card = N / L + 1 := Finset.card_range _
        rw [← hcard_range]
        refine Finset.card_le_card_of_injOn (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm'
          have hle : m₀ ≤ m := Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe, Finset.mem_range]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have hle₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.mem_coe.mp hm₁)
          have hle₂ : m₀ ≤ m₂ := Finset.min'_le S m₂ (Finset.mem_coe.mp hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := Nat.mul_div_cancel' hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    Finset.sum_le_sum fun a ha => hfg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₁).2
      a₂ (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact he_maps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := Nat.sqrt (2 * N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (Nat.sqrt_le_sqrt (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2 : ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_boole]
  have h3 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact card_shifted_congruence_le (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := Nat.sqrt_le (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R))
    have hLHS : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, Nat.div_le_self p.1 _ |>.trans haR⟩,
          ⟨hb_div1, Nat.div_le_self p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (Nat.le_of_dvd (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (Nat.mul_le_mul_left g hrN).trans (Nat.mul_div_le N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_mul]; ring
    _ ≤ ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log hpos hle]
    _ = (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (Real.log (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        set L := Real.log (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : Real.log (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith

/- ### Section 2: Model Definitions, Unimodularity, and Indicator Integrals -/

private noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

private lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop

private lemma dirTerm_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * star (dirTerm n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma norm_integral_cexp_linear_le {a b ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ ≤ 2 / |ω| := by
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
  have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((ω * u : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have hmul : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ)) (ω : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).ofReal_comp
      exact hmul.const_mul Complex.I
    have h2 := h1.cexp.div_const (Complex.I * (ω : ℂ))
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hIω]
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable a b)]
  dsimp [F]
  rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have hnorm1 : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
    intro r
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp
  calc ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm1, hnorm1]; norm_num

private lemma offDiag_sum_bound {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    let N := ⌊T / (2 * Real.pi)⌋₊
    |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  intro N
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.floor_eq_zero.mp h0
    have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr hT
    linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Symmetry: bound by 2 * ∑_{1 ≤ m < n ≤ N} |∫|
  have hsym : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| =
      |∫ t in (max (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (m : ℝ)))..T,
        (dirTerm n t * star (dirTerm m t)).re| := by
    intro m n _ _
    rw [max_comm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hconj : (dirTerm m t * star (dirTerm n t)).re =
        (star (dirTerm m t * star (dirTerm n t))).re := by
      simp
    rw [hconj, star_mul', star_star, mul_comm]
  have htri : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0 := by
    have h1 : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| =
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp
      · simp [hgt, hgt.ne', hgt.not_gt]
    have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      by_cases h : m < n
      · simp only [if_pos h]
        exact hsym n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      · simp [h]
    linarith
  -- Bound each term m < n
  have hpair : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, m < n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
      (if 2 * m ≤ n then 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) else 0) +
      (if n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
    intro m hm n hn hlt
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
      sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
    have hre_le : |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
        (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
      set a := max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))
      have hC : ∫ t in a..T, (dirTerm m t * star (dirTerm n t)).re =
          (∫ t in a..T, dirTerm m t * star (dirTerm n t)).re := by
        have hcont : Continuous (fun t => dirTerm m t * star (dirTerm n t)) :=
          (continuous_dirTerm hm1).mul (continuous_star.comp (continuous_dirTerm hn1))
        exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a T)
      rw [hC]
      refine (Complex.abs_re_le_norm _).trans ?_
      have heq : (fun t => dirTerm m t * star (dirTerm n t)) =
          fun t => ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) :=
        funext (dirTerm_mul_star hm1 hn1)
      rw [heq, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb := norm_integral_cexp_linear_le (a := a) (b := T) hlog_pos.ne'
      rwa [abs_of_pos hlog_pos] at hb
    refine hre_le.trans ?_
    by_cases h2m : 2 * m ≤ n
    · simp only [if_pos h2m, if_neg (by omega : ¬ n < 2 * m), add_zero]
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne']
        have h1 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; exact_mod_cast h2m
        linarith [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 := by
        rw [div_le_iff₀ hlog_pos]; linarith
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
      calc (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) * 4 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by ring
    · have hlt2m : n < 2 * m := by omega
      simp only [if_neg h2m, if_pos hlt2m, zero_add]
      set k : ℕ := n - m
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : k < m := by omega
      have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
        have : n = m + k := by omega
        exact_mod_cast this
      have hlog_ge : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne', hn_eq, add_div, div_self hm_pos.ne']
        set x : ℝ := (k : ℝ) / (m : ℝ)
        have hx_le1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
        have hx_nn : 0 ≤ x := by positivity
        have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
          have h := Real.add_one_le_exp (-(x / (1 + x)))
          have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
            field_simp [show (1 + x) ≠ 0 by linarith]; ring
          linarith
        have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
        rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
          Real.log_exp] at hlog
        have h2 : x / 2 ≤ x / (1 + x) := by
          rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]; nlinarith
        dsimp [x] at h2 ⊢
        linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 * (m : ℝ) / (k : ℝ) := by
        calc 2 / (Real.log (n : ℝ) - Real.log (m : ℝ))
            ≤ 2 / ((k : ℝ) / (2 * (m : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
          _ = 4 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
      have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
        rw [Real.le_sqrt hm_pos.le (by positivity)]
        have : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
        rw [sq]; exact_mod_cast this
      calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (m : ℝ)) * (4 * (m : ℝ) / (k : ℝ)) := by
            refine mul_le_mul ?_ hfrac (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
              hm_pos hsqrt_ge
        _ = 4 * divFn m * divFn n / (k : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']
  -- Sum the two regimes
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0) ≤
      (4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n ∧ n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hlt : m < n
      · rw [if_pos hlt]
        refine (hpair m hm n hn hlt).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2 : n < 2 * m
          · simp [hlt, h2]
          · simp [hlt, h2]
      · rw [if_neg hlt]
        have hnot : ¬ (m < n ∧ n < 2 * m) := fun h => hlt h.1
        rw [if_neg hnot, add_zero]
        positivity
    refine hstep1.trans (add_le_add ?_ ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · -- Reindex (m, n) with m < n < 2m to (k, m) with k = n - m ∈ Icc 1 N
      rw [← Finset.sum_product']
      have hRHS : 4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
            4 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hcond : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 < p₁.2 ∧ p₁.2 < 2 * p₁.1 := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 < p₂.2 ∧ p₂.2 < 2 * p₂.1 := by
          by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤
      4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have h1 := sum_divFn_div_sqrt_le hN1
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      refine h1.trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    calc (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
          pow_le_pow_left₀ hnn h2 2
      _ = 4 * (Real.sqrt (N : ℝ) ^ 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ = 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt hN_nn]
  have hb2 := shifted_divFn_sum_le hN1
  nlinarith

theorem offDiag_littleO : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H1 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H1
  intro A
  let F : ℝ → ℝ := fun T => ∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0
  have hbound : ∀ᶠ T : ℝ in atTop, ‖F T‖ ≤ 1600 * T * Real.log T ^ 3 := by
    filter_upwards [eventually_ge_atTop (10000 : ℝ)] with T hT
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ge : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    set N := ⌊T / (2 * Real.pi)⌋₊ with hNdef
    have hN_le_T : (N : ℝ) ≤ T / 6 := by
      have h1 : (N : ℝ) ≤ T / (2 * Real.pi) := Nat.floor_le (by positivity)
      have h2 : T / (2 * Real.pi) ≤ T / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi_ge
      linarith
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.floor_eq_zero.mp h0
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr (by linarith)
      linarith)
    have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hlogT_ge : 2 ≤ Real.log T := by
      have hexp2 : Real.exp 2 ≤ 10000 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hle : Real.exp 2 ≤ T := hexp2.trans hT
      have h := Real.log_le_log (Real.exp_pos 2) hle
      rwa [Real.log_exp] at h
    have hlog2N_bound : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * Real.log T := by
      have h1 : 2 * (N : ℝ) ≤ T := by linarith
      have h2 : Real.log (2 * (N : ℝ)) ≤ Real.log T := Real.log_le_log (by positivity) h1
      linarith
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
      linarith [Real.log_nonneg this]
    have hcube1 : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 8 * Real.log T ^ 3 := by
      have := pow_le_pow_left₀ hlog2N_nn hlog2N_bound 3
      linarith [show (2 * Real.log T) ^ 3 = 8 * Real.log T ^ 3 by ring]
    have hoff := offDiag_sum_bound (show 2 * Real.pi ≤ T by linarith [Real.pi_lt_four])
    have hb_off : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 1600 * T * Real.log T ^ 3 := by
      have h1 : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 200 * T * (8 * Real.log T ^ 3) :=
        mul_le_mul (by linarith) hcube1 (by positivity) (by positivity)
      linarith
    rw [Real.norm_eq_abs]
    exact hoff.trans hb_off
  have hF : F =o[atTop] fun T : ℝ => T * Real.log T ^ 4 := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h2 : Tendsto (fun T : ℝ => (1600 : ℝ) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hev2 : ∀ᶠ T : ℝ in atTop, (1600 : ℝ) / Real.log T < c :=
      h2.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hbound, hev2, eventually_gt_atTop (2 : ℝ)] with T hT hT2 hTgt2
    have hTpos : 0 < T := by linarith
    have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hden_pos : 0 < T * Real.log T ^ 4 := by positivity
    rw [Real.norm_eq_abs (T * Real.log T ^ 4), abs_of_pos hden_pos]
    have hC2 : 1600 * T * Real.log T ^ 3 < c * (T * Real.log T ^ 4) := by
      have hlt := (div_lt_iff₀ hlog_pos).mp hT2
      have hmul := mul_lt_mul_of_pos_right hlt (show 0 < T * Real.log T ^ 3 by positivity)
      linarith [show c * Real.log T * (T * Real.log T ^ 3) = c * (T * Real.log T ^ 4) by ring,
        show (1600 : ℝ) * (T * Real.log T ^ 3) = 1600 * T * Real.log T ^ 3 by ring]
    linarith
  refine hF.congr_left ?_
  intro T
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_pos hij]
    have hmax : max (2 * Real.pi * (i : ℝ)) (2 * Real.pi * (j : ℝ)) = (max (i : ℝ) j) * (2 * Real.pi) := by
      rw [max_mul_of_nonneg _ _ (by positivity), mul_comm (i : ℝ), mul_comm (j : ℝ)]
    rw [hmax]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [if_neg hij]
    rfl

end ZetaMomentsH2Proof

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H2_R1.H1 :=
  ZetaMomentsH2Proof.offDiag_littleO
