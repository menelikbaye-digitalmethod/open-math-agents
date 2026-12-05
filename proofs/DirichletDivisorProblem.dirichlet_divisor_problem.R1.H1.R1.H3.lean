import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1
import Mathlib

/-!
# Stationary-phase and van der Corput evaluation for Voronoï's truncated formula

This file proves step `H3` of the depth-2 reduction
`DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1`.

For `0 < ε ≤ 1 / 8`, `N = ⌊√x⌋`, and `T = 2 * π * √((N + 1 / 2) * x)`, we evaluate the
oscillatory Dirichlet series
`(1 / (2 * π ^ 2 * x ^ ε)) * ∑' n, (d(n) / n ^ (1 + ε)) * ∫ t in 1..T, (t / (2 * π)) ^ (2 * ε) * cos (φ_n(t))`
up to `O_ε(x ^ (1 / 4 + ε))`, where `φ_n(t) = t * log (4 * π ^ 2 * e ^ 2 * n * x / t ^ 2)`.

Key ingredients:
1. Elementary divisor and harmonic sum bounds (`d(n) ≤ 2 * √n` and summability of `d(n) / n ^ (1 + ε)`).
2. Monotone van der Corput first-derivative oscillatory integral bounds via integration by parts.
3. Complex Gaussian integral limit yielding the Fresnel integral with explicit cutoff error `1 / A + 1 / B`.
4. Exact real-analytic Morse change of variables `v(s) ^ 2 = 2 * (1 - s + s * log s)` via `dslope`,
   eliminating phase-approximation errors completely and reducing the non-Fresnel remainder to a
   single integration by parts on the compact interval `[1 / 2, 2]`.
-/

-- Credit: @carterleffen

open Filter MeasureTheory Set Topology Real
open scoped Real

namespace DirichletDivisorH3

/- ### Section 1: Elementary arithmetic, divisor, and harmonic bounds -/

private lemma divisors_card_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  set m : ℕ := Nat.sqrt n
  have hsub : n.divisors ⊆
      (n.divisors.filter (· ≤ m)) ∪ (n.divisors.filter (m < ·)) := by
    intro a ha
    by_cases h : a ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, not_le.mp h⟩)
  have h1 : (n.divisors.filter (· ≤ m)).card ≤ m := by
    calc (n.divisors.filter (· ≤ m)).card
        ≤ (Finset.Icc 1 m).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
          exact ⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2⟩
      _ = m := by simp
  have h2 : (n.divisors.filter (m < ·)).card ≤ m := by
    have hinj : Set.InjOn (fun a => n / a) (n.divisors.filter (m < ·)) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at ha hb
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
      have hmul_a : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have hmul_b : b * (n / b) = n := Nat.mul_div_cancel' hb.1.1
      have hq_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.1) ha0
      rw [hab] at hmul_a
      exact Nat.eq_of_mul_eq_mul_right (hab ▸ hq_pos) (hmul_a.trans hmul_b.symm)
    have hmaps : Set.MapsTo (fun a => n / a) (n.divisors.filter (m < ·)) (Finset.Icc 1 m) := by
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.1) ha0, ?_⟩
      have hlt : n < (m + 1) * (m + 1) := by
        simpa [sq] using Nat.lt_succ_sqrt' n
      have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have hle : m + 1 ≤ a := ha.2
      by_contra hgt
      have hgt' : m + 1 ≤ n / a := by omega
      have hge : (m + 1) * (m + 1) ≤ a * (n / a) := Nat.mul_le_mul hle hgt'
      omega
    calc (n.divisors.filter (m < ·)).card
        ≤ (Finset.Icc 1 m).card := Finset.card_le_card_of_injOn (fun a => n / a) hmaps hinj
      _ = m := by simp
  have hcard : n.divisors.card ≤ 2 * m := by
    calc n.divisors.card
        ≤ ((n.divisors.filter (· ≤ m)) ∪ (n.divisors.filter (m < ·))).card :=
          Finset.card_le_card hsub
      _ ≤ (n.divisors.filter (· ≤ m)).card + (n.divisors.filter (m < ·)).card :=
          Finset.card_union_le _ _
      _ ≤ m + m := add_le_add h1 h2
      _ = 2 * m := by ring
  have hm_le : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg n), sq]
    exact_mod_cast Nat.sqrt_le n
  calc (n.divisors.card : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hcard
    _ = 2 * (m : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith

private lemma summable_divisors_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine summable_of_sum_le hnonneg (c := (∑' k : ℕ, ((k : ℝ) ^ (1 + ε))⁻¹) ^ 2) fun s => ?_
  set M : ℕ := s.sup id + 1
  have hsM : ∀ n ∈ s, n < M := fun n hn =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  have hstep :
      ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) ≤
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ := by
    have hrewrite :
        ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) =
          ∑ x ∈ s.sigma (fun n => n.divisors),
            ((x.2 : ℝ) ^ (1 + ε))⁻¹ * (((x.1 / x.2 : ℕ) : ℝ) ^ (1 + ε))⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hterm : ∀ d ∈ n.divisors,
          ((d : ℝ) ^ (1 + ε))⁻¹ * (((n / d : ℕ) : ℝ) ^ (1 + ε))⁻¹ =
            1 / (n : ℝ) ^ (1 + ε) := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hd.1
        rw [one_div, ← mul_inv, ← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d)), hmul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hrewrite]
    let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hinj : Set.InjOn e ↑(s.sigma fun n => n.divisors) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx hy
      have h1' : x.2 = y.2 := congrArg Prod.fst hxy
      have h2' : x.1 / x.2 = y.1 / y.2 := congrArg Prod.snd hxy
      have hx_eq : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx.2.1).symm
      have hy_eq : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' hy.2.1).symm
      have hfst : x.1 = y.1 := by rw [hx_eq, hy_eq, h2', h1']
      exact Sigma.ext hfst (heq_of_eq h1')
    have himg :
        ∑ x ∈ s.sigma (fun n => n.divisors),
            ((x.2 : ℝ) ^ (1 + ε))⁻¹ * (((x.1 / x.2 : ℕ) : ℝ) ^ (1 + ε))⁻¹ =
          ∑ p ∈ (s.sigma (fun n => n.divisors)).image e,
            ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹)
        (g := e) fun x hx y hy hxy => hinj hx hy hxy).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      simp only [e, Finset.mem_product, Finset.mem_range]
      have hnM : x.1 < M := hsM x.1 hx.1
      have hn0 : 0 < x.1 := Nat.pos_of_ne_zero hx.2.2
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hn0 hx.2.1) hnM,
        lt_of_le_of_lt (Nat.div_le_self x.1 x.2) hnM⟩
    · intro p _ _
      exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
      ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ := hstep
    _ = (∑ a ∈ Finset.range M, ((a : ℝ) ^ (1 + ε))⁻¹) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← Finset.mul_sum]
    _ ≤ (∑' k : ℕ, ((k : ℝ) ^ (1 + ε))⁻¹) ^ 2 := by
        gcongr
        exact h1.sum_le_tsum (Finset.range M) fun k _ =>
          inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div, Real.log_div (by positivity) hm_pos.ne'] at h1
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [hcast]
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) = 1 - (m : ℝ) / ((m : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

private lemma sum_inv_add_half_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 3 + Real.log (N : ℝ) := by
  have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : (1 : ℝ) / ((0 : ℕ) + 1 / 2 : ℝ) = 2 := by norm_num
  rw [h0]
  have hle1 : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact one_div_le_one_div_of_le hk_pos (by linarith)
  have hle2 : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  linarith [sum_inv_Icc_le N hN]

private lemma log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)) (by linarith)
  rw [Real.log_rpow hx0] at h1
  exact (le_div_iff₀ hε).mpr (by linarith)

/- ### Section 2: Van der Corput first-derivative oscillatory integral bounds -/

private lemma abs_integral_cos_le_of_deriv_antitone
    {a b : ℝ} (hab : a ≤ b) {w w' φ φ' φ'' : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_deriv : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Icc a b, 0 ≤ w' t)
    (hw'_cont : ContinuousOn w' (Icc a b))
    (hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφ'_pos : ∀ t ∈ Icc a b, 0 < φ' t)
    (hφ'_deriv : ∀ t ∈ Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_nonpos : ∀ t ∈ Icc a b, φ'' t ≤ 0)
    (hφ''_cont : ContinuousOn φ'' (Icc a b)) :
    |∫ t in a..b, w t * Real.cos (φ t)| ≤ 2 * w b / φ' b := by
  set g : ℝ → ℝ := fun t => w t / φ' t
  set g' : ℝ → ℝ := fun t => (w' t * φ' t - w t * φ'' t) / φ' t ^ 2
  have hg_deriv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hw_deriv t ht).div (hφ'_deriv t ht) (hφ'_pos t ht).ne'
  have hsin_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * φ' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hφ_deriv t ht).sin
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun t ht =>
    (hφ'_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc a b) := by
    refine ((hw'_cont.mul hφ'_cont).sub (hw_cont.mul hφ''_cont)).div (hφ'_cont.pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (hφ'_pos t ht).ne'
  have hg'_int : IntervalIntegrable g' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hg'_cont.integrableOn_Icc
  have hsin'_int : IntervalIntegrable (fun t => Real.cos (φ t) * φ' t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((Real.continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont).integrableOn_Icc
  have heq : (∫ t in a..b, w t * Real.cos (φ t)) =
      ∫ t in a..b, g t * (Real.cos (φ t) * φ' t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hne : φ' t ≠ 0 := (hφ'_pos t ht).ne'
    dsimp only [g]
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hsin_deriv hg'_int hsin'_int]
  have hg'_nonneg : ∀ t ∈ Icc a b, 0 ≤ g' t := by
    intro t ht
    have h1 : 0 ≤ w' t * φ' t := mul_nonneg (hw'_nonneg t ht) (hφ'_pos t ht).le
    have h2 : w t * φ'' t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_nonneg t ht) (hφ''_nonpos t ht)
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht =>
    div_nonneg (hw_nonneg t ht) (hφ'_pos t ht).le
  have hint_bound : |∫ t in a..b, g' t * Real.sin (φ t)| ≤ g b - g a := by
    have hftc : (∫ t in a..b, g' t) = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
    calc |∫ t in a..b, g' t * Real.sin (φ t)|
        = ‖∫ t in a..b, g' t * Real.sin (φ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in a..b, ‖g' t * Real.sin (φ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, g' t := by
          refine intervalIntegral.integral_mono_on hab ?_ hg'_int fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
            exact (hg'_cont.mul (Real.continuous_sin.comp_continuousOn hφ_cont)).norm.integrableOn_Icc
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg'_nonneg t ht)]
            calc g' t * |Real.sin (φ t)| ≤ g' t * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hg'_nonneg t ht)
              _ = g' t := mul_one _
      _ = g b - g a := hftc
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hterm_b : |g b * Real.sin (φ b)| ≤ g b := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg b hb_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ b)) (hg_nonneg b hb_mem)
  have hterm_a : |g a * Real.sin (φ a)| ≤ g a := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg a ha_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ a)) (hg_nonneg a ha_mem)
  calc |g b * Real.sin (φ b) - g a * Real.sin (φ a) - ∫ t in a..b, g' t * Real.sin (φ t)|
      ≤ |g b * Real.sin (φ b) - g a * Real.sin (φ a)| + |∫ t in a..b, g' t * Real.sin (φ t)| :=
        abs_sub _ _
    _ ≤ |g b * Real.sin (φ b)| + |g a * Real.sin (φ a)| + (g b - g a) := by
        linarith [abs_sub (g b * Real.sin (φ b)) (g a * Real.sin (φ a))]
    _ ≤ g b + g a + (g b - g a) := by linarith
    _ = 2 * w b / φ' b := by dsimp only [g]; ring

private lemma abs_integral_cos_le_of_deriv_monotone
    {a b : ℝ} (hab : a ≤ b) {w w' φ φ' φ'' : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_deriv : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Icc a b, 0 ≤ w' t)
    (hw'_cont : ContinuousOn w' (Icc a b))
    (hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφ'_pos : ∀ t ∈ Icc a b, 0 < φ' t)
    (hφ'_deriv : ∀ t ∈ Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_nonneg : ∀ t ∈ Icc a b, 0 ≤ φ'' t)
    (hφ''_cont : ContinuousOn φ'' (Icc a b)) :
    |∫ t in a..b, w t * Real.cos (φ t)| ≤ 2 * w b / φ' a := by
  set h : ℝ → ℝ := fun t => (φ' t)⁻¹
  set h' : ℝ → ℝ := fun t => -(φ'' t / φ' t ^ 2)
  set g : ℝ → ℝ := fun t => w t * h t
  set g' : ℝ → ℝ := fun t => w' t * h t + w t * h' t
  have hh_deriv : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t := by
    intro t ht
    exact ((hφ'_deriv t ht).inv (hφ'_pos t ht).ne').congr_deriv (by dsimp only [h']; ring)
  have hg_deriv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hw_deriv t ht).mul (hh_deriv t ht)
  have hsin_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * φ' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hφ_deriv t ht).sin
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun t ht =>
    (hφ'_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc a b) :=
    hφ'_cont.inv₀ fun t ht => (hφ'_pos t ht).ne'
  have hh'_cont : ContinuousOn h' (Icc a b) :=
    (hφ''_cont.div (hφ'_cont.pow 2) fun t ht => pow_ne_zero 2 (hφ'_pos t ht).ne').neg
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    (hw'_cont.mul hh_cont).add (hw_cont.mul hh'_cont)
  have hg'_int : IntervalIntegrable g' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hg'_cont.integrableOn_Icc
  have hsin'_int : IntervalIntegrable (fun t => Real.cos (φ t) * φ' t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((Real.continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont).integrableOn_Icc
  have heq : (∫ t in a..b, w t * Real.cos (φ t)) =
      ∫ t in a..b, g t * (Real.cos (φ t) * φ' t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hne : φ' t ≠ 0 := (hφ'_pos t ht).ne'
    dsimp only [g, h]
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hsin_deriv hg'_int hsin'_int]
  have hw_mono : MonotoneOn w (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hw_cont
      (fun t ht => (hw_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hw'_nonneg t (interior_subset ht))
  have hh_anti : AntitoneOn h (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hh_cont
      (fun t ht => (hh_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        dsimp only [h']
        exact neg_nonpos.mpr (div_nonneg (hφ''_nonneg t ht') (sq_nonneg _)))
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht =>
    mul_nonneg (hw_nonneg t ht) (inv_nonneg.mpr (hφ'_pos t ht).le)
  have hint_bound :
      |∫ t in a..b, g' t * Real.sin (φ t)| ≤
        h a * (w b - w a) + w b * (h a - h b) := by
    have hdom1 : IntervalIntegrable (fun t => h a * w' t) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (continuousOn_const.mul hw'_cont).integrableOn_Icc
    have hdom2 : IntervalIntegrable (fun t => w b * (-h' t)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (continuousOn_const.mul hh'_cont.neg).integrableOn_Icc
    have hdom_int : IntervalIntegrable (fun t => h a * w' t + w b * (-h' t)) volume a b :=
      hdom1.add hdom2
    have hftc_w : (∫ t in a..b, w' t) = w b - w a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hw_deriv t (uIcc_of_le hab ▸ ht))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw'_cont.integrableOn_Icc)
    have hftc_h : (∫ t in a..b, -h' t) = h a - h b := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hh_deriv t (uIcc_of_le hab ▸ ht))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hh'_cont.integrableOn_Icc)]
      ring
    calc |∫ t in a..b, g' t * Real.sin (φ t)|
        = ‖∫ t in a..b, g' t * Real.sin (φ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in a..b, ‖g' t * Real.sin (φ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (h a * w' t + w b * (-h' t)) := by
          refine intervalIntegral.integral_mono_on hab ?_ hdom_int fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
            exact (hg'_cont.mul (Real.continuous_sin.comp_continuousOn hφ_cont)).norm.integrableOn_Icc
          · rw [Real.norm_eq_abs, abs_mul]
            have h1 : |g' t| * |Real.sin (φ t)| ≤ |g' t| := by
              simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ t)) (abs_nonneg (g' t))
            have hh_le : h t ≤ h a := hh_anti ha_mem ht ht.1
            have hw_le : w t ≤ w b := hw_mono ht hb_mem ht.2
            have hh'_nonpos : h' t ≤ 0 := by
              dsimp only [h']
              exact neg_nonpos.mpr (div_nonneg (hφ''_nonneg t ht) (sq_nonneg _))
            have h2 : |g' t| ≤ h a * w' t + w b * (-h' t) := by
              calc |w' t * h t + w t * h' t|
                  ≤ |w' t * h t| + |w t * h' t| := abs_add_le _ _
                _ = w' t * h t + w t * (-h' t) := by
                    rw [abs_of_nonneg (mul_nonneg (hw'_nonneg t ht) (inv_nonneg.mpr (hφ'_pos t ht).le)),
                      abs_mul, abs_of_nonneg (hw_nonneg t ht), abs_of_nonpos hh'_nonpos]
                _ ≤ w' t * h a + w b * (-h' t) := by
                    gcongr
                    · exact hw'_nonneg t ht
                    · linarith
                _ = h a * w' t + w b * (-h' t) := by ring
            exact h1.trans h2
      _ = h a * (w b - w a) + w b * (h a - h b) := by
          rw [intervalIntegral.integral_add hdom1 hdom2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hftc_w, hftc_h]
  have hterm_b : |g b * Real.sin (φ b)| ≤ g b := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg b hb_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ b)) (hg_nonneg b hb_mem)
  have hterm_a : |g a * Real.sin (φ a)| ≤ g a := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg a ha_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ a)) (hg_nonneg a ha_mem)
  calc |g b * Real.sin (φ b) - g a * Real.sin (φ a) - ∫ t in a..b, g' t * Real.sin (φ t)|
      ≤ |g b * Real.sin (φ b) - g a * Real.sin (φ a)| + |∫ t in a..b, g' t * Real.sin (φ t)| :=
        abs_sub _ _
    _ ≤ g b + g a + (h a * (w b - w a) + w b * (h a - h b)) := by
        linarith [abs_sub (g b * Real.sin (φ b)) (g a * Real.sin (φ a))]
    _ = 2 * w b / φ' a := by dsimp only [g, h]; ring

/- ### Section 3: Fresnel integral with explicit cutoff error -/

private lemma norm_intervalIntegral_cexp_neg_mul_sq_le
    {δ A M : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hAM : A ≤ M) :
    ‖∫ u in A..M, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ 1 / A := by
  set z : ℂ := (δ : ℂ) + Complex.I
  have hz_ne : z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [z] at this
  have hz_norm : 1 ≤ ‖z‖ := by
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    simpa [z] using him
  have hexp_norm : ∀ u : ℝ, ‖Complex.exp (-z * (u : ℂ) ^ 2)‖ ≤ 1 := by
    intro u
    rw [Complex.norm_exp]
    have hre : (-z * (u : ℂ) ^ 2).re = -(δ * u ^ 2) := by
      simp [z, sq]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  set F : ℝ → ℂ := fun u => -(Complex.exp (-z * (u : ℂ) ^ 2) / (2 * z * (u : ℂ)))
  set R : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) ^ 2) / (2 * z * (u : ℂ) ^ 2)
  have hF_deriv : ∀ u ∈ uIcc A M,
      HasDerivAt F (Complex.exp (-z * (u : ℂ) ^ 2) + R u) u := by
    intro u hu
    rw [uIcc_of_le hAM] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ) ^ 2))
        (Complex.exp (-z * (u : ℂ) ^ 2) * (-z * (2 * (u : ℂ)))) u := by
      have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => -z * (t : ℂ) ^ 2) (-z * (2 * (u : ℂ))) u := by
        simpa [pow_one, mul_one] using (hd1.pow 2).const_mul (-z)
      exact hd2.cexp
    have hd_den : HasDerivAt (fun t : ℝ => 2 * z * (t : ℂ)) (2 * z) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * z)
    have hd_div := (hd_exp.div hd_den (mul_ne_zero (mul_ne_zero two_ne_zero hz_ne) hu_ne)).neg
    exact hd_div.congr_deriv (by
      dsimp only [R]
      field_simp [hz_ne, hu_ne]
      ring)
  have hcont_exp : ContinuousOn (fun u : ℝ => Complex.exp (-z * (u : ℂ) ^ 2)) (Icc A M) := by
    fun_prop
  have hcont_R : ContinuousOn R (Icc A M) := by
    refine hcont_exp.div ?_ ?_
    · fun_prop
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
      exact mul_ne_zero (mul_ne_zero two_ne_zero hz_ne) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
  have hint_exp : IntervalIntegrable (fun u : ℝ => Complex.exp (-z * (u : ℂ) ^ 2)) volume A M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_exp.integrableOn_Icc
  have hint_R : IntervalIntegrable R volume A M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_R.integrableOn_Icc
  have hftc : (∫ u in A..M, (Complex.exp (-z * (u : ℂ) ^ 2) + R u)) = F M - F A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_exp.add hint_R)
  have hsplit : (∫ u in A..M, Complex.exp (-z * (u : ℂ) ^ 2)) =
      (F M - F A) - ∫ u in A..M, R u := by
    rw [intervalIntegral.integral_add hint_exp hint_R] at hftc
    exact eq_sub_of_add_eq hftc
  rw [hsplit]
  have hFM : ‖F M‖ ≤ 1 / (2 * M) := by
    have hM_pos : 0 < M := lt_of_lt_of_le hA hAM
    simp only [F, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
    calc ‖Complex.exp (-z * (M : ℂ) ^ 2)‖ / (2 * ‖z‖ * M)
        ≤ 1 / (2 * 1 * M) := by
          gcongr
          · exact hexp_norm M
      _ = 1 / (2 * M) := by ring
  have hFA : ‖F A‖ ≤ 1 / (2 * A) := by
    simp only [F, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hA]
    calc ‖Complex.exp (-z * (A : ℂ) ^ 2)‖ / (2 * ‖z‖ * A)
        ≤ 1 / (2 * 1 * A) := by
          gcongr
          · exact hexp_norm A
      _ = 1 / (2 * A) := by ring
  have hR_bound : ‖∫ u in A..M, R u‖ ≤ 1 / (2 * A) - 1 / (2 * M) := by
    have hdom_int : IntervalIntegrable (fun u : ℝ => 1 / (2 * u ^ 2)) volume A M := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAM]
      refine (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) ?_).integrableOn_Icc
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
      exact ne_of_gt (by positivity : (0 : ℝ) < 2 * u ^ 2)
    have hdom_eval : (∫ u in A..M, (1 : ℝ) / (2 * u ^ 2)) = 1 / (2 * A) - 1 / (2 * M) := by
      have hd : ∀ u ∈ uIcc A M, HasDerivAt (fun t : ℝ => -(1 / (2 * t))) (1 / (2 * u ^ 2)) u := by
        intro u hu
        rw [uIcc_of_le hAM] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h2 := ((hasDerivAt_const u (1 : ℝ)).div h1 (ne_of_gt (by positivity : (0 : ℝ) < 2 * u))).neg
        exact h2.congr_deriv (by
          have hu0 : u ≠ 0 := hu_pos.ne'
          field_simp [hu0]
          ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom_int]
      ring
    calc ‖∫ u in A..M, R u‖
        ≤ ∫ u in A..M, ‖R u‖ := intervalIntegral.norm_integral_le_integral_norm hAM
      _ ≤ ∫ u in A..M, (1 : ℝ) / (2 * u ^ 2) := by
          refine intervalIntegral.integral_mono_on hAM
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_R.norm.integrableOn_Icc)
            hdom_int fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
          simp only [R, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hu_pos]
          calc ‖Complex.exp (-z * (u : ℂ) ^ 2)‖ / (2 * ‖z‖ * u ^ 2)
              ≤ 1 / (2 * 1 * u ^ 2) := by
                gcongr
                · exact hexp_norm u
            _ = 1 / (2 * u ^ 2) := by ring
      _ = 1 / (2 * A) - 1 / (2 * M) := hdom_eval
  calc ‖(F M - F A) - ∫ u in A..M, R u‖
      ≤ ‖F M - F A‖ + ‖∫ u in A..M, R u‖ := norm_sub_le _ _
    _ ≤ ‖F M‖ + ‖F A‖ + (1 / (2 * A) - 1 / (2 * M)) := by
        linarith [norm_sub_le (F M) (F A)]
    _ ≤ 1 / (2 * M) + 1 / (2 * A) + (1 / (2 * A) - 1 / (2 * M)) := by linarith
    _ = 1 / A := by ring

private lemma norm_setIntegral_cexp_neg_mul_sq_Ioi_le
    {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ‖∫ u in Ioi A, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ 1 / A := by
  have hint : Integrable (fun u : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq (by simpa using hδ)
  have htend : Tendsto
      (fun M : ℝ => ∫ u in A..M, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
      atTop (𝓝 (∫ u in Ioi A, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi A hint.integrableOn tendsto_id
  refine le_of_tendsto htend.norm ?_
  filter_upwards [eventually_ge_atTop A] with M hAM
  exact norm_intervalIntegral_cexp_neg_mul_sq_le hδ hA hAM

private lemma norm_intervalIntegral_cexp_neg_mul_sq_sub_le
    {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) -
      ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)‖ ≤ 1 / A + 1 / B := by
  set z : ℂ := (δ : ℂ) + Complex.I
  set f : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) ^ 2)
  have hz_re : 0 < z.re := by simpa [z] using hδ
  have hint : Integrable f := integrable_cexp_neg_mul_sq hz_re
  have hfull : (∫ u : ℝ, f u) = ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) :=
    integral_gaussian_complex hz_re
  have hAB : -A ≤ B := by linarith
  have hsplit1 : (∫ u : ℝ, f u) = (∫ u in Iic (-A), f u) + ∫ u in Ioi (-A), f u := by
    rw [← compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint).symm
  have hsplit2 : (∫ u in Ioi (-A), f u) = (∫ u in Ioc (-A) B, f u) + ∫ u in Ioi B, f u := by
    have hu : Ioi (-A) = Ioc (-A) B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hAB).symm
    rw [hu, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hinterval : (∫ u in (-A)..B, f u) = ∫ u in Ioc (-A) B, f u :=
    intervalIntegral.integral_of_le hAB
  have hdiff : (∫ u in (-A)..B, f u) - ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) =
      -((∫ u in Iic (-A), f u) + ∫ u in Ioi B, f u) := by
    rw [← hfull, hsplit1, hsplit2, hinterval]
    ring
  rw [hdiff, norm_neg]
  have hleft : ‖∫ u in Iic (-A), f u‖ ≤ 1 / A := by
    have hsymm : (∫ u in Iic (-A), f u) = ∫ u in Ioi A, f u := by
      have h1 : (∫ u in Iic (-A), f u) = ∫ u in Ioi A, f (-u) := by
        simp [integral_comp_neg_Ioi]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [f]
    rw [hsymm]
    exact norm_setIntegral_cexp_neg_mul_sq_Ioi_le hδ hA
  have hright : ‖∫ u in Ioi B, f u‖ ≤ 1 / B :=
    norm_setIntegral_cexp_neg_mul_sq_Ioi_le hδ hB
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

private lemma cpow_pi_div_I_half :
    ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (Real.pi : ℂ) / Complex.I = (Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.div_I]
    have hexp : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [← Complex.ofReal_neg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    rw [hexp]
    ring
  rw [h1]
  have hpi_c : (Real.pi : ℂ) = Complex.exp (Real.log Real.pi : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hpi]
  have hlog : Complex.log ((Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I)) =
      (Real.log Real.pi : ℂ) + (-(Real.pi / 2 : ℝ) * Complex.I) := by
    rw [hpi_c, ← Complex.exp_add]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.neg_im, Complex.neg_re]
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.neg_im, Complex.neg_re]
      linarith
  have hne : (Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  have hsqrt : (Real.sqrt Real.pi : ℂ) = Complex.exp (((Real.log Real.pi : ℝ) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi]
    congr 1
    ring
  rw [hsqrt, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma abs_intervalIntegral_cos_sub_sq_le
    (θ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |(∫ u in (-A)..B, Real.cos (θ - u ^ 2)) - Real.sqrt Real.pi * Real.cos (θ - Real.pi / 4)| ≤
      1 / A + 1 / B := by
  have hAB : -A ≤ B := by linarith
  have hlim_int : Tendsto
      (fun δ : ℝ => ∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2))) := by
    have hcont_at : ContinuousAt
        (fun δ : ℝ => ∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) (0 : ℝ) := by
      have hmeas : ∀ᶠ (δ : ℝ) in 𝓝 (0 : ℝ), AEStronglyMeasurable
          (fun u : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
          (volume.restrict (uIoc (-A) B)) :=
        Eventually.of_forall fun δ => (by fun_prop : Continuous _).aestronglyMeasurable
      have hbound : ∀ᶠ (δ : ℝ) in 𝓝 (0 : ℝ), ∀ᵐ (u : ℝ), u ∈ uIoc (-A) B →
          ‖Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ Real.exp (max A B ^ 2) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with δ hδ
        refine Eventually.of_forall fun u hu => ?_
        rw [uIoc_of_le hAB] at hu
        rw [Complex.norm_exp]
        have hre : (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2).re = -(δ * u ^ 2) := by
          simp [sq]
        rw [hre]
        apply Real.exp_le_exp.mpr
        have hu_sq : u ^ 2 ≤ max A B ^ 2 := by
          have habs : |u| ≤ max A B := by
            rw [abs_le]
            exact ⟨by linarith [le_max_left A B, hu.1], le_trans hu.2 (le_max_right A B)⟩
          nlinarith [abs_nonneg u, sq_abs u]
        nlinarith [sq_nonneg u, hδ.1]
      have hlim_pt : ∀ᵐ (u : ℝ), u ∈ uIoc (-A) B →
          ContinuousAt (fun δ : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) (0 : ℝ) :=
        Eventually.of_forall fun u _ =>
          (by fun_prop : Continuous fun δ : ℝ =>
            Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)).continuousAt
      have hint_bound : IntervalIntegrable (fun _ : ℝ => Real.exp (max A B ^ 2)) volume (-A) B :=
        intervalIntegrable_const
      exact intervalIntegral.continuousAt_of_dominated_interval hmeas hbound hint_bound hlim_pt
    have h0 : (∫ u in (-A)..B, Complex.exp (-(((0 : ℝ) : ℂ) + Complex.I) * (u : ℂ) ^ 2)) =
        ∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2) := by
      simp
    rw [← h0]
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun δ : ℝ => ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ))) := by
    have hslit : ((Real.pi : ℂ) / Complex.I) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      rw [Complex.div_I]
      simp [Real.pi_pos.ne']
    have hcont1 : ContinuousAt (fun δ : ℝ => (Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) (0 : ℝ) := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact (Complex.continuous_ofReal.continuousAt).add continuousAt_const
      · simp [Complex.I_ne_zero]
    have hcont_pow : ContinuousAt
        (fun δ : ℝ => ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)) (0 : ℝ) := by
      refine hcont1.cpow continuousAt_const ?_
      simpa using hslit
    have h0 : (((Real.pi : ℂ) / (((0 : ℝ) : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)) =
        ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ) := by
      simp
    rw [← h0]
    exact hcont_pow.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_lim :
      ‖(∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
        ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ)‖ ≤ 1 / A + 1 / B := by
    refine le_of_tendsto (hlim_int.sub hlim_rhs).norm ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact norm_intervalIntegral_cexp_neg_mul_sq_sub_le hδ hA hB
  rw [cpow_pi_div_I_half] at hnorm_lim
  have hmul_norm :
      ‖Complex.exp ((θ : ℂ) * Complex.I) *
        ((∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
          (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I))‖ ≤
        1 / A + 1 / B := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hnorm_lim
  have hre_eq :
      (Complex.exp ((θ : ℂ) * Complex.I) *
        ((∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
          (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I))).re =
      (∫ u in (-A)..B, Real.cos (θ - u ^ 2)) - Real.sqrt Real.pi * Real.cos (θ - Real.pi / 4) := by
    rw [mul_sub, ← intervalIntegral.integral_const_mul, Complex.sub_re]
    congr 1
    · have hint_c : IntervalIntegrable
          (fun u : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (u : ℂ) ^ 2))
          volume (-A) B :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_c
      dsimp only [Complex.reCLM_apply] at hre_int
      rw [← hre_int]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← Complex.exp_add]
      have hexp_eq : (θ : ℂ) * Complex.I + -Complex.I * (u : ℂ) ^ 2 = ((θ - u ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_eq, Complex.exp_ofReal_mul_I_re]
    · have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
          ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)) =
          (Real.sqrt Real.pi : ℂ) * Complex.exp (((θ - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
  rw [← hre_eq]
  exact (Complex.abs_re_le_norm _).trans hmul_norm

/- ### Section 4: Exact real-analytic Morse change of variables -/

private lemma analyticAt_dslope_of_analyticAt {f : ℝ → ℝ} {a x : ℝ}
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (dslope f a) x := by
  rcases eq_or_ne x a with rfl | hne
  · rcases hf with ⟨p, hp⟩
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have heq : dslope f a =ᶠ[𝓝 x] fun y => (f y - f a) / (y - a) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with y hy
      rw [dslope_of_ne _ hy, slope_def_field]
    have hana : AnalyticAt ℝ (fun y => (f y - f a) / (y - a)) x :=
      (hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)
    exact hana.congr heq.symm

private lemma analyticAt_rpow_const_of_pos {f : ℝ → ℝ} {x c : ℝ}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => f y ^ c) x := by
  have hana : AnalyticAt ℝ (fun y => Real.exp (c * Real.log (f y))) x :=
    (analyticAt_const.mul (hf.log hpos)).rexp'
  have heq : (fun y => Real.exp (c * Real.log (f y))) =ᶠ[𝓝 x] fun y => f y ^ c := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
    rw [Real.rpow_def_of_pos hy, mul_comm]
  exact hana.congr heq

private lemma analyticAt_sqrt_of_pos {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
  have h := analyticAt_rpow_const_of_pos (c := (1 : ℝ) / 2) hf hpos
  exact h.congr (Eventually.of_forall fun y => (Real.sqrt_eq_rpow (f y)).symm)

private noncomputable def morseG (s : ℝ) : ℝ :=
  2 * (1 - s + s * Real.log s)

private noncomputable def morseB (s : ℝ) : ℝ :=
  dslope Real.log 1 s

private noncomputable def morseA (s : ℝ) : ℝ :=
  dslope (dslope morseG 1) 1 s

private noncomputable def morseV (s : ℝ) : ℝ :=
  (s - 1) * Real.sqrt (morseA s)

private noncomputable def morseQ (ε s : ℝ) : ℝ :=
  dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s / (2 * morseB s)

private lemma morseG_one : morseG 1 = 0 := by
  simp [morseG]

private lemma hasDerivAt_morseG {s : ℝ} (hs : 0 < s) :
    HasDerivAt morseG (2 * Real.log s) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
    (hasDerivAt_id s).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log s + s * s⁻¹) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')
  have h3 := (h1.add h2).const_mul (2 : ℝ)
  exact h3.congr_deriv (by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp [hs0]
    ring)

private lemma analyticAt_morseG {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseG s := by
  unfold morseG
  exact analyticAt_const.mul
    ((analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul (analyticAt_id.log hs)))

private lemma morseG_pos_of_ne_one {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) : 0 < morseG s := by
  have h1 : Real.log s⁻¹ < s⁻¹ - 1 := by
    have hinv : s⁻¹ ≠ 1 := by
      intro h
      exact hne (inv_eq_one.mp h)
    exact Real.log_lt_sub_one_of_pos (inv_pos.mpr hs) hinv
  rw [Real.log_inv] at h1
  have h2 : 0 < 1 - s + s * Real.log s := by
    have hmul := mul_lt_mul_of_pos_left h1 hs
    have hinv_mul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    nlinarith
  dsimp only [morseG]
  linarith

private lemma morseG_ge_half_sq {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    (s - 1) ^ 2 / 2 ≤ morseG s := by
  set h : ℝ → ℝ := fun t => morseG t - (t - 1) ^ 2 / 2
  set h' : ℝ → ℝ := fun t => 2 * Real.log t - (t - 1)
  have hh_deriv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt h (h' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 := hasDerivAt_morseG ht0
    have hd2 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have ha : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact ((ha.pow 2).div_const 2).congr_deriv (by ring)
    exact hd1.sub hd2
  have hh'_deriv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt h' (2 / t - 1) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul 2
    have hd2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hh'_cont : ContinuousOn h' (Icc 1 2) := fun t ht =>
    (hh'_deriv t ht).continuousAt.continuousWithinAt
  have hh'_mono : MonotoneOn h' (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2) hh'_cont
      (fun t ht => (hh'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht'.1
        rw [sub_nonneg, le_div_iff₀ ht0]
        linarith [ht'.2])
  have hh'_nonneg : ∀ t ∈ Icc (1 : ℝ) 2, 0 ≤ h' t := by
    intro t ht
    have h1_val : h' 1 = 0 := by simp [h']
    rw [← h1_val]
    exact hh'_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hh_cont : ContinuousOn h (Icc 1 2) := fun t ht =>
    (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_mono : MonotoneOn h (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2) hh_cont
      (fun t ht => (hh_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hh'_nonneg t (interior_subset ht))
  have h1_val : h 1 = 0 := by simp [h, morseG]
  have hge : 0 ≤ h s := by
    rw [← h1_val]
    exact hh_mono ⟨le_rfl, by norm_num⟩ ⟨hs1, hs2⟩ hs1
  dsimp only [h] at hge
  linarith

private lemma morseG_half_gt : (1 : ℝ) / 4 < morseG (1 / 2) := by
  have heq : morseG (1 / 2) = 1 - Real.log 2 := by
    dsimp only [morseG]
    rw [one_div, Real.log_inv]
    ring
  rw [heq]
  have hlog2 := Real.log_two_lt_d9
  linarith

private lemma analyticAt_morseB {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseB s :=
  analyticAt_dslope_of_analyticAt (analyticAt_id.log hs)

private lemma sub_one_mul_morseB (s : ℝ) : (s - 1) * morseB s = Real.log s := by
  have h := sub_smul_dslope Real.log 1 s
  simpa [morseB, smul_eq_mul] using h

private lemma morseB_pos {s : ℝ} (hs : 0 < s) : 0 < morseB s := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp only [morseB, dslope_same]
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    rw [hd.deriv]
    exact zero_lt_one
  · rw [morseB, dslope_of_ne _ hne, slope_def_field, Real.log_one, sub_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_pos_of_neg_of_neg (Real.log_neg hs hlt) (sub_neg.mpr hlt)
    · exact div_pos (Real.log_pos hgt) (sub_pos.mpr hgt)

private lemma analyticAt_morseA {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseA s :=
  analyticAt_dslope_of_analyticAt (analyticAt_dslope_of_analyticAt (analyticAt_morseG hs))

private lemma sq_sub_one_mul_morseA (s : ℝ) : (s - 1) ^ 2 * morseA s = morseG s := by
  have h1 : (s - 1) * dslope morseG 1 s = morseG s := by
    have h := sub_smul_dslope morseG 1 s
    rw [smul_eq_mul, morseG_one, sub_zero] at h
    exact h
  have hd1 : dslope morseG 1 1 = 0 := by
    rw [dslope_same, (hasDerivAt_morseG zero_lt_one).deriv, Real.log_one, mul_zero]
  have h2 : (s - 1) * morseA s = dslope morseG 1 s := by
    have h := sub_smul_dslope (dslope morseG 1) 1 s
    rw [smul_eq_mul, hd1, sub_zero] at h
    exact h
  calc (s - 1) ^ 2 * morseA s = (s - 1) * ((s - 1) * morseA s) := by ring
    _ = (s - 1) * dslope morseG 1 s := by rw [h2]
    _ = morseG s := h1

private lemma morseA_one : morseA 1 = 1 := by
  set h : ℝ → ℝ := dslope morseG 1
  have hh_ana : ∀ s : ℝ, 0 < s → AnalyticAt ℝ h s := fun s hs =>
    analyticAt_dslope_of_analyticAt (analyticAt_morseG hs)
  have hmul_eq : ∀ s : ℝ, morseG s = (s - 1) * h s := fun s => by
    simpa [h, smul_eq_mul, morseG_one] using (sub_smul_dslope morseG 1 s).symm
  have hlog_eq : ∀ s : ℝ, 0 < s → 2 * Real.log s = h s + (s - 1) * deriv h s := by
    intro s hs
    have hd1 : HasDerivAt morseG (2 * Real.log s) s := hasDerivAt_morseG hs
    have hd2 : HasDerivAt (fun t => (t - 1) * h t) (1 * h s + (s - 1) * deriv h s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (hh_ana s hs).differentiableAt.hasDerivAt
    have hd2' : HasDerivAt morseG (h s + (s - 1) * deriv h s) s := by
      have : (fun t => (t - 1) * h t) = morseG := funext fun t => (hmul_eq t).symm
      rw [this] at hd2
      simpa using hd2
    exact hd1.unique hd2'
  have hev : (fun s => 2 * Real.log s) =ᶠ[𝓝 (1 : ℝ)] fun s => h s + (s - 1) * deriv h s := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact hlog_eq s hs
  have hd_lhs : HasDerivAt (fun s => 2 * Real.log s) 2 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).const_mul (2 : ℝ)
  have hd_rhs : HasDerivAt (fun s => h s + (s - 1) * deriv h s) (2 * deriv h 1) 1 := by
    have hdh : HasDerivAt h (deriv h 1) 1 := (hh_ana 1 zero_lt_one).differentiableAt.hasDerivAt
    have hdh' : HasDerivAt (deriv h) (deriv (deriv h) 1) 1 :=
      (hh_ana 1 zero_lt_one).deriv.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun s => (s - 1) * deriv h s)
        (1 * deriv h 1 + (1 - 1) * deriv (deriv h) 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hdh'
    exact (hdh.add hprod).congr_deriv (by ring)
  have h2eq : 2 = 2 * deriv h 1 := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hmA : morseA 1 = deriv h 1 := dslope_same h 1
  linarith

private lemma morseA_pos {s : ℝ} (hs : 0 < s) : 0 < morseA s := by
  rcases eq_or_ne s 1 with rfl | hne
  · rw [morseA_one]; exact zero_lt_one
  · have hmul : (s - 1) ^ 2 * morseA s = morseG s := sq_sub_one_mul_morseA s
    have hsq : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hg : 0 < morseG s := morseG_pos_of_ne_one hs hne
    nlinarith

private lemma analyticAt_morseV {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseV s :=
  (analyticAt_id.sub analyticAt_const).mul
    (analyticAt_sqrt_of_pos (analyticAt_morseA hs) (morseA_pos hs))

private lemma morseV_sq {s : ℝ} (hs : 0 < s) : morseV s ^ 2 = morseG s := by
  dsimp only [morseV]
  rw [mul_pow, Real.sq_sqrt (morseA_pos hs).le]
  exact sq_sub_one_mul_morseA s

private lemma deriv_morseV_one : deriv morseV 1 = 1 := by
  have hsqrt_diff : DifferentiableAt ℝ (fun t => Real.sqrt (morseA t)) 1 :=
    (analyticAt_sqrt_of_pos (analyticAt_morseA zero_lt_one) (morseA_pos zero_lt_one)).differentiableAt
  have hd : HasDerivAt morseV (1 * Real.sqrt (morseA 1) + (1 - 1) * deriv (fun t => Real.sqrt (morseA t)) 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hsqrt_diff.hasDerivAt
  rw [hd.deriv, morseA_one]
  simp

private lemma morseV_half_lt : morseV (1 / 2) < -(1 / 2 : ℝ) := by
  have hposA : 0 < Real.sqrt (morseA (1 / 2)) :=
    Real.sqrt_pos.mpr (morseA_pos (by norm_num))
  have hneg : morseV (1 / 2) < 0 := by
    dsimp only [morseV]
    nlinarith
  have hsq : (1 / 4 : ℝ) < morseV (1 / 2) ^ 2 := by
    rw [morseV_sq (by norm_num)]
    exact morseG_half_gt
  nlinarith

private lemma morseV_ge_of_Ioc {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (s - 1) / Real.sqrt 2 ≤ morseV s := by
  have hs0 : 0 < s := by linarith
  have hpos : 0 < morseV s := by
    dsimp only [morseV]
    exact mul_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr (morseA_pos hs0))
  have hsq : ((s - 1) / Real.sqrt 2) ^ 2 ≤ morseV s ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), morseV_sq hs0]
    exact morseG_ge_half_sq hs1.le hs2
  have hnonneg : 0 ≤ (s - 1) / Real.sqrt 2 := by positivity
  nlinarith

private lemma analyticAt_morseQ {ε s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (morseQ ε) s := by
  have hf : AnalyticAt ℝ (fun u => u ^ (2 * ε) - deriv morseV u) s :=
    (analyticAt_rpow_const_of_pos analyticAt_id hs).sub (analyticAt_morseV hs).deriv
  have hnum : AnalyticAt ℝ (dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1) s :=
    analyticAt_dslope_of_analyticAt hf
  have hden : AnalyticAt ℝ (fun u => 2 * morseB u) s :=
    analyticAt_const.mul (analyticAt_morseB hs)
  exact hnum.div hden (mul_ne_zero two_ne_zero (morseB_pos hs).ne')

private lemma morseQ_mul_two_log {ε s : ℝ} (hs : 0 < s) :
    morseQ ε s * (2 * Real.log s) = s ^ (2 * ε) - deriv morseV s := by
  dsimp only [morseQ]
  rw [← sub_one_mul_morseB s]
  have hB0 : morseB s ≠ 0 := (morseB_pos hs).ne'
  have hsimp :
      dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s / (2 * morseB s) *
        (2 * ((s - 1) * morseB s)) =
      (s - 1) * dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s := by
    field_simp [hB0]
  rw [hsimp]
  have hds := sub_smul_dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s
  rw [smul_eq_mul, Real.one_rpow, deriv_morseV_one, sub_self, sub_zero] at hds
  exact hds

private lemma exists_morseQ_bound (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C := by
  have hcontQ : ContinuousOn (morseQ ε) (Icc (1 / 2) 2) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hcontQ' : ContinuousOn (deriv (morseQ ε)) (Icc (1 / 2) 2) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontQ
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontQ'
  refine ⟨max 0 (max C1 C2), le_max_left _ _, fun s hs => ?_⟩
  have h1 : |morseQ ε s| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 s hs
  have h2 : |deriv (morseQ ε) s| ≤ C2 := by simpa [Real.norm_eq_abs] using hC2 s hs
  exact ⟨h1.trans ((le_max_left C1 C2).trans (le_max_right _ _)),
    h2.trans ((le_max_right C1 C2).trans (le_max_right _ _))⟩

/- ### Section 5: Oscillatory integral bounds and stationary-phase evaluation -/

private noncomputable def oscPhase (n : ℕ) (x t : ℝ) : ℝ :=
  t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)

private noncomputable def oscWeight (ε t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) ^ (2 * ε)

private noncomputable def oscInt (ε : ℝ) (n : ℕ) (x T : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, oscWeight ε t * Real.cos (oscPhase n x t)

private lemma oscPhase_eq {n : ℕ} {x t : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) :
    oscPhase n x t =
      2 * t * (1 + Real.log (2 * Real.pi * Real.sqrt ((n : ℝ) * x) / t)) := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  have htn_sq : tn ^ 2 = 4 * Real.pi ^ 2 * ((n : ℝ) * x) := by
    dsimp only [tn]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * x)]
    ring
  have harg :
      4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2 = (Real.exp 1 * (tn / t)) ^ 2 := by
    rw [mul_pow, div_pow, ← Real.exp_nat_mul, htn_sq]
    norm_num
    ring
  dsimp only [oscPhase]
  rw [harg, Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  push_cast
  ring

private lemma oscPhase_comp_mul {n : ℕ} {x s : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hs : 0 < s) :
    oscPhase n x (2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s) =
      2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) -
        (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) * morseG s := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  rw [oscPhase_eq hn hx (mul_pos htn_pos hs)]
  have hdiv : tn / (tn * s) = s⁻¹ := by
    field_simp [htn_pos.ne', hs.ne']
  rw [hdiv, Real.log_inv]
  dsimp only [morseG]
  ring

private lemma oscWeight_comp_mul {ε : ℝ} {n : ℕ} {x s : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hs : 0 < s) :
    oscWeight ε (2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s) =
      ((n : ℝ) * x) ^ ε * s ^ (2 * ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  dsimp only [oscWeight]
  have harg : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s / (2 * Real.pi) =
      Real.sqrt ((n : ℝ) * x) * s := by
    field_simp [hpi]
  rw [harg, Real.mul_rpow (Real.sqrt_nonneg _) hs.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * x)]
  congr 2
  ring

private lemma hasDerivAt_oscPhase {n : ℕ} {x t : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (oscPhase n x) (2 * Real.log (2 * Real.pi * Real.sqrt ((n : ℝ) * x) / t)) t := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  have hev : oscPhase n x =ᶠ[𝓝 t] fun s => 2 * s * (1 + Real.log tn - Real.log s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [oscPhase_eq hn hx hs, Real.log_div htn_pos.ne' hs.ne']
    ring
  have hd1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hd2 : HasDerivAt (fun s : ℝ => 1 + Real.log tn - Real.log s) (-t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_sub (1 + Real.log tn)
  have hprod := hd1.mul hd2
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.log_div htn_pos.ne' ht.ne']
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]
  ring

private lemma hasDerivAt_oscPhase_deriv {tn t : ℝ} (htn : 0 < tn) (ht : 0 < t) :
    HasDerivAt (fun s => 2 * Real.log (tn / s)) (-(2 / t)) t := by
  have hev : (fun s => 2 * Real.log (tn / s)) =ᶠ[𝓝 t] fun s => 2 * (Real.log tn - Real.log s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.log_div htn.ne' hs.ne']
  have hd : HasDerivAt (fun s => 2 * (Real.log tn - Real.log s)) (2 * (-t⁻¹)) t :=
    ((Real.hasDerivAt_log ht.ne').const_sub (Real.log tn)).const_mul 2
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_oscWeight {ε t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscWeight ε)
      ((2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi))) t := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have hpos : 0 < t / (2 * Real.pi) := div_pos ht hpi
  have hrpow := hdiv.rpow_const (Or.inl hpos.ne') (p := 2 * ε)
  exact hrpow.congr_deriv (by ring)

private lemma floor_sqrt_ge_four {x : ℝ} (hx : 16 ≤ x) : 4 ≤ ⌊Real.sqrt x⌋₊ := by
  rw [Nat.le_floor_iff (Real.sqrt_nonneg x)]
  have h4 : ((4 : ℕ) : ℝ) = Real.sqrt 16 := by norm_num
  rw [h4]
  exact Real.sqrt_le_sqrt hx

private lemma abs_oscInt_le_of_gt {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |oscInt ε n x T| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hN_ge : 4 ≤ N := floor_sqrt_ge_four hx
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hT_gt : 1 ≤ T := by
    dsimp only [T]
    have h1 : (1 : ℝ) ≤ Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      nlinarith
    nlinarith [Real.pi_gt_three]
  have hn1 : 1 ≤ n := by omega
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have htn_pos : 0 < tn := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hT_lt_tn : T < tn := by
    dsimp only [T, tn]
    have hlt : ((N : ℝ) + 1 / 2) * x < (n : ℝ) * x := by
      have hn' : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hlt) (by positivity)
  have hbound := abs_integral_cos_le_of_deriv_antitone hT_gt
    (w := oscWeight ε)
    (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
    (φ := oscPhase n x)
    (φ' := fun t => 2 * Real.log (tn / t))
    (φ'' := fun t => -(2 / t))
    (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
    (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
        Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
      positivity)
    (by
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne')
    (fun t ht => hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hgt1 : 1 < tn / t := (one_lt_div ht0).mpr (lt_of_le_of_lt ht.2 hT_lt_tn)
      exact mul_pos two_pos (Real.log_pos hgt1))
    (fun t ht => hasDerivAt_oscPhase_deriv htn_pos (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      exact neg_nonpos.mpr (by positivity))
    ((continuousOn_const (c := (2 : ℝ)).div continuousOn_id
      fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0)).neg)
  have hlog_eq : 2 * Real.log (tn / T) = Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
    have hT0 : 0 < T := by linarith
    have hsq : (tn / T) ^ 2 = (n : ℝ) / ((N : ℝ) + 1 / 2) := by
      dsimp only [tn, T]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hdiv : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) /
          (2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)) =
          Real.sqrt ((n : ℝ) * x) / Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
        field_simp [hpi]
      rw [hdiv, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hx0.ne']
    rw [← hsq, Real.log_pow]
    push_cast
    ring
  simpa only [oscInt, oscWeight, hlog_eq] using hbound

private lemma abs_oscInt_le_far_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : 2 * ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    |oscInt ε n x (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x))| ≤
      (2 / Real.log 2) *
        (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) / (2 * Real.pi)) ^ (2 * ε) := by
  set N : ℕ := ⌊Real.sqrt x⌋₊
  set T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
  have hgt : N + 1 ≤ n := by omega
  have hb := abs_oscInt_le_of_gt hε hx hgt
  dsimp only at hb
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1 / 2) := by
    rw [le_div_iff₀ hN_pos]
    have hn' : (2 * N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) :=
    Real.log_le_log (by norm_num) hge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw_nonneg : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
  calc |oscInt ε n x T|
      ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := hb
    _ ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log 2 := by gcongr
    _ = (2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) := by ring

private lemma abs_oscInt_le_near_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |oscInt ε n x T| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
  intro N T
  have hb := abs_oscInt_le_of_gt hε hx hn
  dsimp only at hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hdiff_pos : 0 < (n : ℝ) - ((N : ℝ) + 1 / 2) := by
    have hn' : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge : ((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ) ≤
      Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hN_pos)
    rw [inv_div] at h1
    have h2 : ((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ) = 1 - ((N : ℝ) + 1 / 2) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hw_nonneg : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
  calc |oscInt ε n x T|
      ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := hb
    _ ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / (((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ)) := by
        gcongr
    _ = 2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
        field_simp [hn_pos.ne', hdiff_pos.ne']

private lemma abs_oscInt_left_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x) (hn1 : 1 ≤ n) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    |∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)| ≤
      2 * ((n : ℝ) * x) ^ ε := by
  intro tn
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_ge : 2 ≤ tn := by
    dsimp only [tn]
    have hsq : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    nlinarith [Real.pi_gt_three]
  have htn_pos : 0 < tn := by linarith
  have hhalf_ge : (1 : ℝ) ≤ tn / 2 := by linarith
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hb := abs_integral_cos_le_of_deriv_antitone hhalf_ge
    (w := oscWeight ε)
    (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
    (φ := oscPhase n x)
    (φ' := fun t => 2 * Real.log (tn / t))
    (φ'' := fun t => -(2 / t))
    (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
    (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
        Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
      positivity)
    (by
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne')
    (fun t ht => hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hgt1 : 1 < tn / t := (one_lt_div ht0).mpr (by linarith [ht.2])
      exact mul_pos two_pos (Real.log_pos hgt1))
    (fun t ht => hasDerivAt_oscPhase_deriv htn_pos (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      exact neg_nonpos.mpr (by positivity))
    ((continuousOn_const (c := (2 : ℝ)).div continuousOn_id
      fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0)).neg)
  have hdiv2 : tn / (tn / 2) = 2 := by field_simp [htn_pos.ne']
  have hw_le : oscWeight ε (tn / 2) ≤ ((n : ℝ) * x) ^ ε := by
    have h1 : oscWeight ε (tn / 2) = oscWeight ε (tn * (1 / 2)) := by ring_nf
    rw [h1, oscWeight_comp_mul hn1 hx0 (by norm_num)]
    have hpow : ((1 : ℝ) / 2) ^ (2 * ε) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hnx : 0 ≤ ((n : ℝ) * x) ^ ε := Real.rpow_nonneg (by positivity) _
    nlinarith
  rw [hdiv2] at hb
  calc |∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)|
      ≤ 2 * oscWeight ε (tn / 2) / (2 * Real.log 2) := hb
    _ = oscWeight ε (tn / 2) / Real.log 2 := by ring
    _ ≤ ((n : ℝ) * x) ^ ε / (1 / 2) := by gcongr
    _ = 2 * ((n : ℝ) * x) ^ ε := by ring

private lemma abs_oscInt_right_tail {ε x T : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x) (hn1 : 1 ≤ n)
    (hT_gt : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) < T) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    let sPlus : ℝ := min 2 (T / tn)
    |∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) := by
  intro tn sPlus
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_pos : 0 < tn := by dsimp only [tn]; positivity
  have hT_pos : 0 < T := lt_trans htn_pos hT_gt
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  by_cases hbn2 : T / tn ≤ 2
  · have hs_eq : sPlus = T / tn := min_eq_right hbn2
    have hT_eq : tn * sPlus = T := by rw [hs_eq]; exact mul_div_cancel₀ T htn_pos.ne'
    rw [hT_eq, intervalIntegral.integral_same, abs_zero]
    have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
      Real.rpow_nonneg (div_nonneg hT_pos.le (by positivity)) _
    linarith
  · push Not at hbn2
    have hs_eq : sPlus = 2 := min_eq_left hbn2.le
    rw [hs_eq]
    have h2tn_le_T : tn * 2 ≤ T := by
      calc tn * 2 ≤ tn * (T / tn) := mul_le_mul_of_nonneg_left hbn2.le htn_pos.le
        _ = T := mul_div_cancel₀ T htn_pos.ne'
    have hneg_eq :
        (∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (oscPhase n x t)) =
          ∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (-oscPhase n x t) :=
      intervalIntegral.integral_congr fun t _ => by rw [Real.cos_neg]
    rw [hneg_eq]
    have hb := abs_integral_cos_le_of_deriv_monotone h2tn_le_T
      (w := oscWeight ε)
      (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
      (φ := fun t => -oscPhase n x t)
      (φ' := fun t => 2 * Real.log (t / tn))
      (φ'' := fun t => 2 / t)
      (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
      (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
          Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
        positivity)
      (by
        refine ((continuousOn_const.mul ?_).mul continuousOn_const)
        refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
        have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos ht0 (by positivity)).ne')
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        exact (hasDerivAt_oscPhase hn1 hx0 ht0).neg.congr_deriv (by
          rw [Real.log_div htn_pos.ne' ht0.ne', Real.log_div ht0.ne' htn_pos.ne']
          ring))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hgt1 : 1 < t / tn := (one_lt_div htn_pos).mpr (by linarith [ht.1])
        exact mul_pos two_pos (Real.log_pos hgt1))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hev : (fun s => 2 * Real.log (s / tn)) =ᶠ[𝓝 t]
            fun s => 2 * (Real.log s - Real.log tn) := by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          rw [Real.log_div hs.ne' htn_pos.ne']
        have hd : HasDerivAt (fun s => 2 * (Real.log s - Real.log tn)) (2 * t⁻¹) t :=
          ((Real.hasDerivAt_log ht0.ne').sub_const (Real.log tn)).const_mul 2
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        positivity)
      (continuousOn_const (c := (2 : ℝ)).div continuousOn_id
        fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0))
    have hdiv2 : tn * 2 / tn = 2 := by field_simp [htn_pos.ne']
    rw [hdiv2] at hb
    have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
      Real.rpow_nonneg (div_nonneg hT_pos.le (by positivity)) _
    calc |∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (-oscPhase n x t)|
        ≤ 2 * oscWeight ε T / (2 * Real.log 2) := hb
      _ = (T / (2 * Real.pi)) ^ (2 * ε) / Real.log 2 := by dsimp only [oscWeight]; ring
      _ ≤ (T / (2 * Real.pi)) ^ (2 * ε) / (1 / 2) := by gcongr
      _ = 2 * (T / (2 * Real.pi)) ^ (2 * ε) := by ring

private lemma abs_morse_ibp_remainder {ε C tn sPlus : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (htn_pos : 0 < tn) (hs1 : 1 < sPlus) (hs2 : sPlus ≤ 2) :
    |tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
      morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))| ≤
      7 / 2 * C := by
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  set F : ℝ → ℝ := fun s => -(Real.sin (2 * tn - tn * morseG s) / tn)
  have hF_deriv : ∀ s ∈ uIcc ((1 : ℝ) / 2) sPlus,
      HasDerivAt F (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)) s := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun u => 2 * tn - tn * morseG u) (-(tn * (2 * Real.log s))) s :=
      ((hasDerivAt_morseG hs0).const_mul tn).const_sub (2 * tn)
    have hd2 := ((hd1.sin).div_const tn).neg
    exact hd2.congr_deriv (by field_simp [htn_pos.ne'])
  have hQ_deriv : ∀ s ∈ uIcc ((1 : ℝ) / 2) sPlus,
      HasDerivAt (morseQ ε) (deriv (morseQ ε) s) s := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    exact (analyticAt_morseQ (by linarith [hs.1])).differentiableAt.hasDerivAt
  have hcontG : ContinuousOn morseG (Icc (1 / 2) sPlus) := fun s hs =>
    (analyticAt_morseG (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hcontQ' : ContinuousOn (deriv (morseQ ε)) (Icc (1 / 2) sPlus) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
  have hcontF : ContinuousOn F (Icc (1 / 2) sPlus) :=
    ((Real.continuous_sin.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul hcontG))).div_const tn).neg
  have hcontF' : ContinuousOn (fun s => 2 * Real.log s * Real.cos (2 * tn - tn * morseG s))
      (Icc (1 / 2) sPlus) :=
    (continuousOn_const.mul (continuousOn_id.log fun s hs => (by linarith [hs.1] : s ≠ 0))).mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hcontG)))
  have hQ'_int : IntervalIntegrable (deriv (morseQ ε)) volume (1 / 2) sPlus :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hcontQ'.integrableOn_Icc
  have hF'_int : IntervalIntegrable (fun s => 2 * Real.log s * Real.cos (2 * tn - tn * morseG s))
      volume (1 / 2) sPlus :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hcontF'.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hQ_deriv hF_deriv hQ'_int hF'_int
  have hF_abs : ∀ s : ℝ, |F s| ≤ 1 / tn := by
    intro s
    dsimp only [F]
    rw [abs_neg, abs_div, abs_of_pos htn_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) htn_pos.le
  have hInt_bound : |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s| ≤
      3 / 2 * C / tn := by
    calc |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s|
        = ‖∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in ((1 : ℝ) / 2)..sPlus, ‖deriv (morseQ ε) s * F s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ _ in ((1 : ℝ) / 2)..sPlus, C / tn := by
          refine intervalIntegral.integral_mono_on hle
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
              (hcontQ'.mul hcontF).norm.integrableOn_Icc)
            intervalIntegrable_const fun s hs => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hs2' : s ∈ Icc ((1 : ℝ) / 2) 2 := ⟨hs.1, le_trans hs.2 hs2⟩
          calc |deriv (morseQ ε) s| * |F s|
              ≤ C * (1 / tn) :=
                mul_le_mul (hC s hs2').2 (hF_abs s) (abs_nonneg _) hC_nonneg
            _ = C / tn := by ring
      _ = (sPlus - 1 / 2) * (C / tn) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (2 - 1 / 2) * (C / tn) := by gcongr
      _ = 3 / 2 * C / tn := by ring
  have hsP_mem : sPlus ∈ Icc ((1 : ℝ) / 2) 2 := ⟨hle, hs2⟩
  have hhalf_mem : ((1 : ℝ) / 2) ∈ Icc ((1 : ℝ) / 2) 2 := ⟨le_rfl, by norm_num⟩
  have hJ2_raw :
      |∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))| ≤
        7 / 2 * C / tn := by
    rw [hibp]
    have h1 : |morseQ ε sPlus * F sPlus| ≤ C / tn := by
      rw [abs_mul]
      calc |morseQ ε sPlus| * |F sPlus| ≤ C * (1 / tn) :=
            mul_le_mul (hC sPlus hsP_mem).1 (hF_abs sPlus) (abs_nonneg _) hC_nonneg
        _ = C / tn := by ring
    have h2 : |morseQ ε (1 / 2) * F (1 / 2)| ≤ C / tn := by
      rw [abs_mul]
      calc |morseQ ε (1 / 2)| * |F (1 / 2)| ≤ C * (1 / tn) :=
            mul_le_mul (hC (1 / 2) hhalf_mem).1 (hF_abs (1 / 2)) (abs_nonneg _) hC_nonneg
        _ = C / tn := by ring
    calc |morseQ ε sPlus * F sPlus - morseQ ε (1 / 2) * F (1 / 2) -
            ∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s|
        ≤ |morseQ ε sPlus * F sPlus - morseQ ε (1 / 2) * F (1 / 2)| +
            |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s| := abs_sub _ _
      _ ≤ |morseQ ε sPlus * F sPlus| + |morseQ ε (1 / 2) * F (1 / 2)| + 3 / 2 * C / tn := by
          linarith [abs_sub (morseQ ε sPlus * F sPlus) (morseQ ε (1 / 2) * F (1 / 2))]
      _ ≤ C / tn + C / tn + 3 / 2 * C / tn := by linarith
      _ = 7 / 2 * C / tn := by ring
  rw [abs_mul, abs_of_pos htn_pos]
  calc tn * |∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))|
      ≤ tn * (7 / 2 * C / tn) := mul_le_mul_of_nonneg_left hJ2_raw htn_pos.le
    _ = 7 / 2 * C := by field_simp [htn_pos.ne']

private lemma abs_morse_fresnel_main {tn sPlus : ℝ}
    (htn_pos : 0 < tn) (hs1 : 1 < sPlus) (hs2 : sPlus ≤ 2) :
    |tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
      Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)| ≤
      2 + 2 / (sPlus - 1) := by
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  have hJ1_eq1 :
      (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) =
        ∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2) := by
    have hcongr :
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) =
          ∫ s in ((1 : ℝ) / 2)..sPlus, Real.cos (2 * tn - tn * morseV s ^ 2) * deriv morseV s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hle] at hs
      rw [morseV_sq (by linarith [hs.1]), mul_comm]
    rw [hcongr]
    refine intervalIntegral.integral_comp_mul_deriv
      (f := morseV) (f' := deriv morseV) (g := fun v => Real.cos (2 * tn - tn * v ^ 2))
      (fun s hs => by
        rw [uIcc_of_le hle] at hs
        exact (analyticAt_morseV (by linarith [hs.1])).differentiableAt.hasDerivAt)
      (fun s hs => by
        rw [uIcc_of_le hle] at hs
        exact (analyticAt_morseV (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt)
      (by fun_prop)
  set A : ℝ := -(Real.sqrt tn * morseV (1 / 2))
  set B : ℝ := Real.sqrt tn * morseV sPlus
  have hsqrt_tn_pos : 0 < Real.sqrt tn := Real.sqrt_pos.mpr htn_pos
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith [morseV_half_lt]
  have hv_sPlus_ge : (sPlus - 1) / Real.sqrt 2 ≤ morseV sPlus := morseV_ge_of_Ioc hs1 hs2
  have hv_sPlus_pos : 0 < morseV sPlus := by
    have : 0 < (sPlus - 1) / Real.sqrt 2 := div_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr two_pos)
    linarith
  have hB_pos : 0 < B := mul_pos hsqrt_tn_pos hv_sPlus_pos
  have hJ1_eq2 :
      (∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2)) =
        (Real.sqrt tn)⁻¹ * ∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u => Real.cos (2 * tn - u ^ 2))
      (a := morseV (1 / 2)) (b := morseV sPlus) (c := Real.sqrt tn) hsqrt_tn_pos.ne'
    have hcongr :
        (∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2)) =
          ∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - (Real.sqrt tn * v) ^ 2) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt htn_pos.le]
    rw [hcongr, hcomp, smul_eq_mul]
    have hnegA : Real.sqrt tn * morseV (1 / 2) = -A := by dsimp only [A]; ring
    rw [hnegA]
  have htn_inv : tn * (Real.sqrt tn)⁻¹ = Real.sqrt tn := by
    calc tn * (Real.sqrt tn)⁻¹ = (Real.sqrt tn * Real.sqrt tn) * (Real.sqrt tn)⁻¹ := by
          rw [Real.mul_self_sqrt htn_pos.le]
      _ = Real.sqrt tn := mul_inv_cancel_right₀ hsqrt_tn_pos.ne' (Real.sqrt tn)
  have hJ1_mul :
      tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4) =
      Real.sqrt tn *
        ((∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2)) -
          Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) := by
    rw [hJ1_eq1, hJ1_eq2, ← mul_assoc, htn_inv]
    ring
  rw [hJ1_mul, abs_mul, abs_of_pos hsqrt_tn_pos]
  have hfresnel := abs_intervalIntegral_cos_sub_sq_le (2 * tn) hA_pos hB_pos
  have hinvA : Real.sqrt tn * (1 / A) ≤ 2 := by
    have h1 : Real.sqrt tn * (1 / A) = 1 / (-morseV (1 / 2)) := by
      dsimp only [A]
      field_simp [hsqrt_tn_pos.ne', (show -morseV (1 / 2) ≠ 0 by linarith [morseV_half_lt])]
    rw [h1, div_le_iff₀ (by linarith [morseV_half_lt])]
    linarith [morseV_half_lt]
  have hinvB : Real.sqrt tn * (1 / B) ≤ 2 / (sPlus - 1) := by
    have h1 : Real.sqrt tn * (1 / B) = 1 / morseV sPlus := by
      dsimp only [B]
      field_simp [hsqrt_tn_pos.ne', hv_sPlus_pos.ne']
    rw [h1]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc 1 / morseV sPlus
        ≤ 1 / ((sPlus - 1) / Real.sqrt 2) :=
          one_div_le_one_div_of_le (div_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr two_pos)) hv_sPlus_ge
      _ = Real.sqrt 2 / (sPlus - 1) := one_div_div (sPlus - 1) (Real.sqrt 2)
      _ ≤ 2 / (sPlus - 1) := by gcongr
  calc Real.sqrt tn *
        |(∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2)) -
          Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)|
      ≤ Real.sqrt tn * (1 / A + 1 / B) := mul_le_mul_of_nonneg_left hfresnel hsqrt_tn_pos.le
    _ = Real.sqrt tn * (1 / A) + Real.sqrt tn * (1 / B) := mul_add _ _ _
    _ ≤ 2 + 2 / (sPlus - 1) := add_le_add hinvA hinvB

private lemma abs_oscInt_sub_main_le {ε C x : ℝ} {n : ℕ}
    (hε : 0 < ε) (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (hx : 16 ≤ x) (hn1 : 1 ≤ n) (hnN : n ≤ ⌊Real.sqrt x⌋₊) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    |oscInt ε n x T -
      ((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi *
        Real.cos (2 * tn - Real.pi / 4)| ≤
      (6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
        2 * (T / (2 * Real.pi)) ^ (2 * ε) +
        6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
  intro N T tn
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_ge : 2 ≤ tn := by
    dsimp only [tn]
    have hsq : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    nlinarith [Real.pi_gt_three]
  have htn_pos : 0 < tn := by linarith
  have hhalf_ge : (1 : ℝ) ≤ tn / 2 := by linarith
  set bn : ℝ := T / tn
  have hbn_sq : bn ^ 2 = ((N : ℝ) + 1 / 2) / (n : ℝ) := by
    dsimp only [bn, T, tn]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hdiv : 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x) /
        (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) =
        Real.sqrt (((N : ℝ) + 1 / 2) * x) / Real.sqrt ((n : ℝ) * x) := by
      field_simp [hpi]
    rw [hdiv, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hx0.ne']
  have hbn_gt1 : 1 < bn := by
    have hbn_pos : 0 < bn := by dsimp only [bn, T]; positivity
    have hgt : 1 < bn ^ 2 := by
      rw [hbn_sq, one_lt_div hn_pos]
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    nlinarith
  have hT_gt : tn < T := (one_lt_div htn_pos).mp hbn_gt1
  set sPlus : ℝ := min 2 bn
  have hsPlus_gt1 : 1 < sPlus := lt_min one_lt_two hbn_gt1
  have hsPlus_le2 : sPlus ≤ 2 := min_le_left 2 bn
  have htn_sPlus_le_T : tn * sPlus ≤ T := by
    calc tn * sPlus ≤ tn * bn := mul_le_mul_of_nonneg_left (min_le_right 2 bn) htn_pos.le
      _ = T := mul_div_cancel₀ T htn_pos.ne'
  have hhalf_le_sPlus : tn / 2 ≤ tn * sPlus := by nlinarith
  have hcont_full : ContinuousOn (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) (Icc 1 T) := by
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne'
    · refine Real.continuous_cos.comp_continuousOn ?_
      intro t ht
      exact (hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hint_1 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume 1 (tn / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_ge).mpr
      (hcont_full.mono (Icc_subset_Icc le_rfl (le_trans hhalf_le_sPlus htn_sPlus_le_T))).integrableOn_Icc
  have hint_2 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume (tn / 2) (tn * sPlus) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_le_sPlus).mpr
      (hcont_full.mono (Icc_subset_Icc hhalf_ge htn_sPlus_le_T)).integrableOn_Icc
  have hint_3 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume (tn * sPlus) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htn_sPlus_le_T).mpr
      (hcont_full.mono (Icc_subset_Icc (le_trans hhalf_ge hhalf_le_sPlus) le_rfl)).integrableOn_Icc
  have hsplit :
      oscInt ε n x T =
        (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
        (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) +
        (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)) := by
    dsimp only [oscInt]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  have hI1 := abs_oscInt_left_tail hε hx hn1
  have hI3 := abs_oscInt_right_tail hε hx hn1 hT_gt
  dsimp only at hI1 hI3
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  have hI2_scale :
      (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) =
        ((n : ℝ) * x) ^ ε * tn *
          ∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => oscWeight ε t * Real.cos (oscPhase n x t))
      (a := (1 : ℝ) / 2) (b := sPlus) (c := tn) htn_pos.ne'
    have hmul_eq :
        (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) =
          tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
            oscWeight ε (tn * s) * Real.cos (oscPhase n x (tn * s)) := by
      have ha : tn * ((1 : ℝ) / 2) = tn / 2 := by ring
      rw [ha] at hcomp
      rw [hcomp, smul_eq_mul, mul_inv_cancel_left₀ htn_pos.ne']
    rw [hmul_eq]
    have hcongr :
        (∫ s in ((1 : ℝ) / 2)..sPlus, oscWeight ε (tn * s) * Real.cos (oscPhase n x (tn * s))) =
          ((n : ℝ) * x) ^ ε *
            ∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hle] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [oscWeight_comp_mul hn1 hx0 hs0, oscPhase_comp_mul hn1 hx0 hs0]
      ring
    rw [hcongr]
    ring
  have hI2_decomp :
      (∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s)) =
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) +
        (∫ s in ((1 : ℝ) / 2)..sPlus,
          morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))) := by
    have hcontG : ContinuousOn morseG (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseG (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hcontCos : ContinuousOn (fun s => Real.cos (2 * tn - tn * morseG s)) (Icc (1 / 2) sPlus) :=
      Real.continuous_cos.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hcontG))
    have hcontV' : ContinuousOn (deriv morseV) (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseV (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
    have hcontQ : ContinuousOn (morseQ ε) (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseQ (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hcontLog : ContinuousOn (fun s => 2 * Real.log s) (Icc (1 / 2) sPlus) :=
      continuousOn_const.mul (continuousOn_id.log fun s hs => (by linarith [hs.1] : s ≠ 0))
    have hi1 : IntervalIntegrable (fun s => deriv morseV s * Real.cos (2 * tn - tn * morseG s))
        volume (1 / 2) sPlus :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hcontV'.mul hcontCos).integrableOn_Icc
    have hi2 : IntervalIntegrable
        (fun s => morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)))
        volume (1 / 2) sPlus :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (hcontQ.mul (hcontLog.mul hcontCos)).integrableOn_Icc
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hle] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hq := morseQ_mul_two_log (ε := ε) (s := s) hs0
    have hsum_eq : s ^ (2 * ε) = deriv morseV s + morseQ ε s * (2 * Real.log s) := by linarith
    rw [hsum_eq]
    ring
  have hnx_nn : 0 ≤ ((n : ℝ) * x) ^ ε := Real.rpow_nonneg (by positivity) _
  have hJ2_raw := abs_morse_ibp_remainder hC_nonneg hC htn_pos hsPlus_gt1 hsPlus_le2
  have hJ1_raw := abs_morse_fresnel_main htn_pos hsPlus_gt1 hsPlus_le2
  have hinv_sPlus : 2 / (sPlus - 1) ≤ 2 + 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
    have hdiff_pos : 0 < ((N : ℝ) + 1 / 2) - (n : ℝ) := by
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    by_cases hbn2 : 2 ≤ bn
    · have hs_eq : sPlus = 2 := min_eq_left hbn2
      rw [hs_eq]
      have hpos_term : 0 ≤ 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by positivity
      linarith
    · push Not at hbn2
      have hs_eq : sPlus = bn := min_eq_right hbn2.le
      rw [hs_eq]
      have hbn_sub : (((N : ℝ) + 1 / 2) - (n : ℝ)) / (3 * (n : ℝ)) ≤ bn - 1 := by
        have hfac : (bn - 1) * (bn + 1) = (((N : ℝ) + 1 / 2) - (n : ℝ)) / (n : ℝ) := by
          have : (bn - 1) * (bn + 1) = bn ^ 2 - 1 := by ring
          rw [this, hbn_sq]
          field_simp [hn_pos.ne']
        have hbn1_pos : 0 < bn - 1 := sub_pos.mpr hbn_gt1
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
        have hmul : (((N : ℝ) + 1 / 2) - (n : ℝ)) = (bn - 1) * (bn + 1) * (n : ℝ) := by
          rw [hfac]; field_simp [hn_pos.ne']
        nlinarith
      have hstep2 : 2 / (bn - 1) ≤ 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
        calc 2 / (bn - 1)
            ≤ 2 / ((((N : ℝ) + 1 / 2) - (n : ℝ)) / (3 * (n : ℝ))) := by gcongr
          _ = 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
              field_simp [hn_pos.ne', hdiff_pos.ne']
              ring
      linarith
  have hJ1_bound :
      |((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4))| ≤
        4 * ((n : ℝ) * x) ^ ε +
          6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hnx_nn]
    calc ((n : ℝ) * x) ^ ε *
          |tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
            Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)|
        ≤ ((n : ℝ) * x) ^ ε * (2 + (2 + 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnx_nn
      _ = 4 * ((n : ℝ) * x) ^ ε +
            6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by ring
  have hJ2_bound :
      |((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)))| ≤
        (7 / 2 * C) * ((n : ℝ) * x) ^ ε := by
    rw [abs_mul, abs_of_nonneg hnx_nn]
    calc ((n : ℝ) * x) ^ ε *
          |tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
            morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))|
        ≤ ((n : ℝ) * x) ^ ε * (7 / 2 * C) := mul_le_mul_of_nonneg_left hJ2_raw hnx_nn
      _ = (7 / 2 * C) * ((n : ℝ) * x) ^ ε := by ring
  have htotal_eq :
      oscInt ε n x T -
          ((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4) =
        (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
        ((n : ℝ) * x) ^ ε * (tn *
            (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
          Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) +
        ((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
          morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))) +
        (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)) := by
    rw [hsplit, hI2_scale, hI2_decomp]
    ring
  rw [htotal_eq]
  have htri1 := abs_add_le
    ((∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
      ((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) +
      ((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))))
    (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t))
  have htri2 := abs_add_le
    ((∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
      ((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)))
    (((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
      morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))))
  have htri3 := abs_add_le
    (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t))
    (((n : ℝ) * x) ^ ε * (tn *
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
      Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)))
  linarith

/- ### Section 6: Assembly and proof of `H3` -/

private lemma main_term_rewrite {ε x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 1 ≤ n) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi *
          Real.cos (2 * tn - Real.pi / 4))) =
    (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
      (((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4)) := by
  intro tn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2tn : 2 * tn = 4 * Real.pi * Real.sqrt ((n : ℝ) * x) := by dsimp only [tn]; ring
  rw [h2tn]
  have hfourth : Real.sqrt (Real.sqrt ((n : ℝ) * x)) =
      (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * x),
      Real.mul_rpow hn_pos.le hx.le]
    norm_num
  have hsqrt_prod :
      Real.sqrt tn * Real.sqrt Real.pi =
        Real.sqrt 2 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    dsimp only [tn]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hfourth]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc Real.sqrt 2 * Real.sqrt Real.pi * ((n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) * Real.sqrt Real.pi
        = Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by ring
      _ = Real.sqrt 2 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by rw [hpi_sq]
  have hn_split : (n : ℝ) ^ (1 + ε) =
      (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have h2_eq : 2 * Real.pi ^ 2 = Real.sqrt 2 * Real.sqrt 2 * Real.pi ^ 2 := by
    rw [Real.mul_self_sqrt (by norm_num)]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hx_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx ε).ne'
  have hn34_ne : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hn14_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [mul_assoc (((n : ℝ) * x) ^ ε) (Real.sqrt tn) (Real.sqrt Real.pi),
    hsqrt_prod, Real.mul_rpow hn_pos.le hx.le, hn_split, h2_eq]
  field_simp [hpi_ne, hsqrt2_ne, hx_ne, hn34_ne, hn14_ne, hnε_ne]

private lemma weight_T_le {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hdiv : T / (2 * Real.pi) = Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
    dsimp only [T]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ ((N : ℝ) + 1 / 2) * x)]
  have hexp : (1 : ℝ) / 2 * (2 * ε) = ε := by ring
  rw [hexp]
  have hbound_base : ((N : ℝ) + 1 / 2) * x ≤ 2 * x ^ ((3 : ℝ) / 2) := by
    have hsqrt_ge : 4 ≤ Real.sqrt x := by
      have h4 : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [h4]
      exact Real.sqrt_le_sqrt hx
    have hNhalf : (N : ℝ) + 1 / 2 ≤ 2 * Real.sqrt x := by linarith
    have hx32 : x ^ ((3 : ℝ) / 2) = Real.sqrt x * x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne']
      congr 1
      norm_num
    rw [hx32]
    nlinarith
  calc (((N : ℝ) + 1 / 2) * x) ^ ε
      ≤ (2 * x ^ ((3 : ℝ) / 2)) ^ ε := Real.rpow_le_rpow (by positivity) hbound_base hε.le
    _ = (2 : ℝ) ^ ε * (x ^ ((3 : ℝ) / 2)) ^ ε := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _)
    _ ≤ 2 * x ^ (3 / 2 * ε) := by
        rw [← Real.rpow_mul hx0.le]
        have h2ε : (2 : ℝ) ^ ε ≤ 2 := by
          calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        gcongr

private lemma part1_bound {ε C x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑ n ∈ Finset.Icc 1 N,
        (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T -
         ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
            Real.sqrt Real.pi *
            Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4)))| ≤
      (((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S +
        (2 / Real.pi ^ 2) * S +
        (12 / Real.pi ^ 2) * (3 + 1 / ε)) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T S
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hN1 : 1 ≤ N := le_trans (by norm_num) (floor_sqrt_ge_four hx)
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_N_le : Real.sqrt (N : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt hN_le_sqrt
      _ = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          norm_num
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    summable_divisors_div_rpow hε
  have hS_le : ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) ≤ S :=
    hS_summ.sum_le_tsum (Finset.Icc 1 N) fun n _ =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  have hT_weight : (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) :=
    weight_T_le hε hε8 hx
  rw [abs_mul, abs_of_pos hpref_pos]
  have hsum_abs :
      |∑ n ∈ Finset.Icc 1 N,
        (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T -
         ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
            Real.sqrt Real.pi *
            Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4)))| ≤
      ∑ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
            2 * (T / (2 * Real.pi)) ^ (2 * ε) +
            6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left
      (abs_oscInt_sub_main_le hε hC_nonneg hC hx hn1 hnN)
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hterm1 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε) ≤
        ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by
    have hrewrite :
        (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε) ≤
        ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ (ε / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hnε_le : (n : ℝ) ^ ε ≤ x ^ (ε / 2) := by
        have h1 : (n : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hnN) hN_le_sqrt
        calc (n : ℝ) ^ ε ≤ (Real.sqrt x) ^ ε := Real.rpow_le_rpow hn_pos.le h1 hε.le
          _ = x ^ (ε / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
      rw [Real.mul_rpow hn_pos.le hx0.le]
      have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
      have hcancel :
          (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
            (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              ((6 + 7 / 2 * C) * ((n : ℝ) ^ ε * x ^ ε))) =
          ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * (n : ℝ) ^ ε *
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
        field_simp [hxε_ne]
      rw [hcancel]
      have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) := div_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
        div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      gcongr
    have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc _ ≤ ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ (ε / 2) * S := by
            refine hrewrite.trans ?_
            have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) * x ^ (ε / 2) :=
              mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hx0.le _)
            exact mul_le_mul_of_nonneg_left hS_le h1
      _ ≤ ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ ((1 : ℝ) / 4 + ε) * S := by
            have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) := div_nonneg (by linarith) (by positivity)
            gcongr
      _ = ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hterm2 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (2 * (T / (2 * Real.pi)) ^ (2 * ε)) ≤
        (2 / Real.pi ^ 2) * S * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [← Finset.sum_mul]
    have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow_cancel : (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (2 * (2 * x ^ (3 / 2 * ε))) =
        (2 / Real.pi ^ 2) * x ^ (ε / 2) := by
      have h32 : x ^ (3 / 2 * ε) = x ^ ε * x ^ (ε / 2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [h32]
      have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
      field_simp [hxε_ne]
    have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ((∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (2 * (T / (2 * Real.pi)) ^ (2 * ε)))
        ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (S * (2 * (2 * x ^ (3 / 2 * ε)))) := by gcongr
      _ = (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (2 * (2 * x ^ (3 / 2 * ε))) * S := by ring
      _ = (2 / Real.pi ^ 2) * x ^ (ε / 2) * S := by rw [hpow_cancel]
      _ ≤ (2 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4 + ε) * S := by gcongr
      _ = (2 / Real.pi ^ 2) * S * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hterm3 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) ≤
        (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
    have hsum_le :
        (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) ≤
        (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdiff_pos : 0 < ((N : ℝ) + 1 / 2) - (n : ℝ) := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        linarith
      have hcancel :
          (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
            (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) =
          (3 / Real.pi ^ 2) * (n.divisors.card : ℝ) *
            ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
        rw [Real.mul_rpow hn_pos.le hx0.le, Real.rpow_add hn_pos, Real.rpow_one]
        have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
        have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos ε).ne'
        field_simp [hxε_ne, hnε_ne, hn_pos.ne', hdiff_pos.ne']
        ring
      rw [hcancel]
      have hd_le : (n.divisors.card : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 4) := by
        calc (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := divisors_card_le_two_sqrt n hn1
          _ ≤ 2 * Real.sqrt (N : ℝ) := by gcongr
          _ ≤ 2 * x ^ ((1 : ℝ) / 4) := by linarith
      calc (3 / Real.pi ^ 2) * (n.divisors.card : ℝ) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))
          ≤ (3 / Real.pi ^ 2) * (2 * x ^ ((1 : ℝ) / 4)) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
            gcongr
        _ = (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by ring
    have hharm : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) ≤
        3 + Real.log (N : ℝ) := by
      have hbij :
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) =
            ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
        refine Finset.sum_nbij (fun n => N - n) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
          omega
        · intro n1 hn1 n2 hn2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨N - k, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · dsimp only; omega
        · intro n hn
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          rw [Nat.cast_sub hnN]
          congr 1
          ring
      rw [hbij]
      exact sum_inv_add_half_le N hN1
    have hlog_N_le : Real.log (N : ℝ) ≤ x ^ ε / ε := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hN_le_x : (N : ℝ) ≤ x := by
        calc (N : ℝ) ≤ Real.sqrt x := hN_le_sqrt
          _ ≤ x := by rw [Real.sqrt_le_left hx0.le]; nlinarith
      exact (Real.log_le_log hN_pos hN_le_x).trans (log_le_rpow_div hx1 hε)
    have hlog_bound : 3 + Real.log (N : ℝ) ≤ (3 + 1 / ε) * x ^ ε := by
      have hxε_ge1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
      calc 3 + Real.log (N : ℝ) ≤ 3 + x ^ ε / ε := by linarith
        _ ≤ 3 * x ^ ε + (1 / ε) * x ^ ε := by
            have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
            linarith
        _ = (3 + 1 / ε) * x ^ ε := by ring
    have h14_add : x ^ ((1 : ℝ) / 4) * x ^ ε = x ^ ((1 : ℝ) / 4 + ε) :=
      (Real.rpow_add hx0 _ _).symm
    calc _ ≤ (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((3 + 1 / ε) * x ^ ε) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left (hharm.trans hlog_bound)
              (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)))
      _ = (6 / Real.pi ^ 2) * (3 + 1 / ε) * (x ^ ((1 : ℝ) / 4) * x ^ ε) := by ring
      _ = (6 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [h14_add]
      _ ≤ (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
            have hnn : 0 ≤ (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
            have h612 : 6 / Real.pi ^ 2 ≤ 12 / Real.pi ^ 2 := by gcongr; norm_num
            calc (6 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)
                = (6 / Real.pi ^ 2) * ((3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)) := by ring
              _ ≤ (12 / Real.pi ^ 2) * ((3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)) :=
                  mul_le_mul_of_nonneg_right h612 hnn
              _ = (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hsplit3 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
              2 * (T / (2 * Real.pi)) ^ (2 * ε) +
              6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (2 * (T / (2 * Real.pi)) ^ (2 * ε))) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) * _
      ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) * _ := mul_le_mul_of_nonneg_left hsum_abs hpref_pos.le
    _ = _ := hsplit3
    _ ≤ _ := by linarith

private lemma part2_bound {ε x : ℝ} (hε : 0 < ε) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| ≤
      (3 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hN1 : 1 ≤ N := le_trans (by norm_num) (floor_sqrt_ge_four hx)
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_N_le : Real.sqrt (N : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt hN_le_sqrt
      _ = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          norm_num
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  rw [abs_mul, abs_of_pos hpref_pos]
  have hT_pow : (T / (2 * Real.pi)) ^ (2 * ε) = ((N : ℝ) + 1 / 2) ^ ε * x ^ ε := by
    have hdiv : T / (2 * Real.pi) = Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
      dsimp only [T]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ ((N : ℝ) + 1 / 2) * x)]
    have hexp : (1 : ℝ) / 2 * (2 * ε) = ε := by ring
    rw [hexp, Real.mul_rpow (by positivity) hx0.le]
  have hsum_le :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        |∑ n ∈ Finset.Icc (N + 1) (2 * N),
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| ≤
        (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
    calc _ ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
              ∑ n ∈ Finset.Icc (N + 1) (2 * N),
                |((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpref_pos.le
      _ = ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
              |((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
              ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_lo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_hi : n ≤ 2 * N := (Finset.mem_Icc.mp hn).2
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hdiff_pos : 0 < (n : ℝ) - ((N : ℝ) + 1 / 2) := by
            have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_lo
            linarith
          have hnear := abs_oscInt_le_near_tail hε hx hn_lo
          dsimp only at hnear
          have hratio : ((N : ℝ) + 1 / 2) ^ ε ≤ (n : ℝ) ^ ε :=
            Real.rpow_le_rpow (by positivity) (by
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_lo
              linarith) hε.le
          have hd_le : (n.divisors.card : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 4) := by
            have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
              have h : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              linarith
            calc (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := divisors_card_le_two_sqrt n hn1
              _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) := by gcongr; exact_mod_cast hn_hi
              _ = (2 * Real.sqrt 2) * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num)]; ring
              _ ≤ 3 * x ^ ((1 : ℝ) / 4) := by nlinarith [Real.sqrt_nonneg (N : ℝ), hsqrt_N_le]
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
          calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
                (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * |oscInt ε n x T|)
              ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
                  (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
                    (2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)))) := by
                gcongr
            _ = (1 / Real.pi ^ 2) * (((N : ℝ) + 1 / 2) ^ ε / (n : ℝ) ^ ε) *
                  (n.divisors.card : ℝ) * ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
                rw [hT_pow, Real.rpow_add hn_pos, Real.rpow_one]
                have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
                have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos ε).ne'
                field_simp [hxε_ne, hnε_ne, hn_pos.ne', hdiff_pos.ne']
            _ ≤ (1 / Real.pi ^ 2) * 1 *
                  (3 * x ^ ((1 : ℝ) / 4)) * ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
                have hdiv_le : ((N : ℝ) + 1 / 2) ^ ε / (n : ℝ) ^ ε ≤ 1 :=
                  (div_le_one (Real.rpow_pos_of_pos hn_pos ε)).mpr hratio
                gcongr
            _ = (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
                  ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by ring
      _ = (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
            ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) :=
          (Finset.mul_sum _ _ _).symm
  have hharm2 :
      ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) ≤
        3 + Real.log (N : ℝ) := by
    have hbij :
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) =
          ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      refine Finset.sum_nbij (fun n => n - (N + 1)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
        omega
      · intro n1 hn1 n2 hn2 heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + (N + 1), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · dsimp only; omega
      · intro n hn
        have hlo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
    rw [hbij]
    exact sum_inv_add_half_le N hN1
  have hlog_N_le : Real.log (N : ℝ) ≤ x ^ ε / ε := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN_le_x : (N : ℝ) ≤ x := by
      calc (N : ℝ) ≤ Real.sqrt x := hN_le_sqrt
        _ ≤ x := by rw [Real.sqrt_le_left hx0.le]; nlinarith
    exact (Real.log_le_log hN_pos hN_le_x).trans (log_le_rpow_div hx1 hε)
  have hlog_bound : 3 + Real.log (N : ℝ) ≤ (3 + 1 / ε) * x ^ ε := by
    have hxε_ge1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
    calc 3 + Real.log (N : ℝ) ≤ 3 + x ^ ε / ε := by linarith
      _ ≤ 3 * x ^ ε + (1 / ε) * x ^ ε := by
          have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
          linarith
      _ = (3 + 1 / ε) * x ^ ε := by ring
  have h14_add : x ^ ((1 : ℝ) / 4) * x ^ ε = x ^ ((1 : ℝ) / 4 + ε) :=
    (Real.rpow_add hx0 _ _).symm
  calc _ ≤ (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((3 + 1 / ε) * x ^ ε) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left (hharm2.trans hlog_bound)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)))
    _ = (3 / Real.pi ^ 2) * (3 + 1 / ε) * (x ^ ((1 : ℝ) / 4) * x ^ ε) := by ring
    _ = (3 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [h14_add]

private lemma abs_tsum_mul_le_of_bound {g h : ℕ → ℝ} {M : ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (hg_summ : Summable g)
    (hh_bound : ∀ k, |h k| ≤ M) :
    |∑' k, g k * h k| ≤ M * ∑' k, g k := by
  have hterm : ∀ k, ‖g k * h k‖ ≤ M * g k := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_bound k) (hg_nn k)
  have hsumm : Summable (fun k => g k * h k) :=
    Summable.of_norm_bounded (hg_summ.mul_left M) hterm
  calc |∑' k, g k * h k| = ‖∑' k, g k * h k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖g k * h k‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' k, M * g k := hsumm.norm.tsum_le_tsum hterm (hg_summ.mul_left M)
    _ = M * ∑' k, g k := tsum_mul_left

private lemma tsum_nat_add_le_tsum {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) (m : ℕ) :
    (∑' k, g (k + m)) ≤ ∑' n, g n := by
  have h1 := hg.sum_add_tsum_nat_add m
  have h2 : 0 ≤ ∑ n ∈ Finset.range m, g n := Finset.sum_nonneg fun n _ => hg_nn n
  exact (le_add_of_nonneg_left h2).trans h1.le

private lemma part3_tsum_le {ε x : ℝ} (hε : 0 < ε) (hx : 16 ≤ x) :
    |∑' k : ℕ,
        (((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
          ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) *
          oscInt ε (k + (2 * ⌊Real.sqrt x⌋₊ + 1)) x
            (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x))| ≤
      ((2 / Real.log 2) *
        (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) / (2 * Real.pi)) ^ (2 * ε)) *
        (∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    summable_divisors_div_rpow hε
  have hS_nn : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS_shift : Summable (fun k : ℕ =>
      ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
        ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε))
      (2 * ⌊Real.sqrt x⌋₊ + 1)).mpr hS_summ
  have hshift_le_S :
      (∑' k : ℕ, ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
          ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) ≤
        ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
    tsum_nat_add_le_tsum hS_nn hS_summ (2 * ⌊Real.sqrt x⌋₊ + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT_nn : 0 ≤ 2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) :=
    mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Real.sqrt_nonneg _)
  have hw_nn : 0 ≤ (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
      (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg hT_nn (mul_nonneg zero_le_two Real.pi_pos.le)) _
  have hc_nn : 0 ≤ (2 / Real.log 2) *
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
        (2 * Real.pi)) ^ (2 * ε) :=
    mul_nonneg (div_nonneg zero_le_two hlog2.le) hw_nn
  have hmain := abs_tsum_mul_le_of_bound
    (g := fun k : ℕ => ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
      ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε))
    (h := fun k : ℕ => oscInt ε (k + (2 * ⌊Real.sqrt x⌋₊ + 1)) x
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)))
    (M := (2 / Real.log 2) *
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
        (2 * Real.pi)) ^ (2 * ε))
    (fun k => hS_nn (k + (2 * ⌊Real.sqrt x⌋₊ + 1)))
    hS_shift
    (fun k => abs_oscInt_le_far_tail hε hx (Nat.le_add_left (2 * ⌊Real.sqrt x⌋₊ + 1) k))
  exact hmain.trans (mul_le_mul_of_nonneg_left hshift_le_S hc_nn)

private lemma part3_bound {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑' k : ℕ,
        (((k + (2 * N + 1)).divisors.card : ℝ) / ((k + (2 * N + 1) : ℕ) : ℝ) ^ (1 + ε)) *
          oscInt ε (k + (2 * N + 1)) x T| ≤
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T S
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  have hT_weight : (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) :=
    weight_T_le hε hε8 hx
  have htsum_abs :
      |∑' k : ℕ,
          (((k + (2 * N + 1)).divisors.card : ℝ) / ((k + (2 * N + 1) : ℕ) : ℝ) ^ (1 + ε)) *
            oscInt ε (k + (2 * N + 1)) x T| ≤
        ((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε)) * S :=
    part3_tsum_le hε hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpow_cancel :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) =
        (2 / (Real.pi ^ 2 * Real.log 2)) * x ^ (ε / 2) := by
    have h32 : x ^ (3 / 2 * ε) = x ^ ε * x ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [h32]
    have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hxε_ne, hlog2_ne]
  have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [abs_mul, abs_of_pos hpref_pos]
  have h1 := mul_le_mul_of_nonneg_left htsum_abs hpref_pos.le
  have h2 : (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε)) * S) ≤
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT_weight (div_nonneg zero_le_two hlog2.le)) hS_nn)
      hpref_pos.le
  have h3 : (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S) =
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) := by
    calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S)
        = (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S := by ring
      _ = (2 / (Real.pi ^ 2 * Real.log 2)) * x ^ (ε / 2) * S := by rw [hpow_cancel]
      _ = (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) := by ring
  have h4 : (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) ≤
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ ((1 : ℝ) / 4 + ε) :=
    mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg (div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hlog2.le)) hS_nn)
  exact ((h1.trans h2).trans_eq h3).trans h4

end DirichletDivisorH3

theorem OMA.solution :
    OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H3 := by
  intro ε hε hε8
  rw [Asymptotics.isBigO_iff]
  obtain ⟨C, hC_nonneg, hC⟩ := DirichletDivisorH3.exists_morseQ_bound ε
  set S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    DirichletDivisorH3.summable_divisors_div_rpow hε
  set K : ℝ :=
    ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S +
    (2 / Real.pi ^ 2) * S +
    (12 / Real.pi ^ 2) * (3 + 1 / ε) +
    (3 / Real.pi ^ 2) * (3 + 1 / ε) +
    (2 / (Real.pi ^ 2 * Real.log 2)) * S
  refine ⟨K, eventually_atTop.mpr ⟨16, fun x hx => ?_⟩⟩
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊Real.sqrt x⌋₊
  set T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
  have hN1 : 1 ≤ N := le_trans (by norm_num) (DirichletDivisorH3.floor_sqrt_ge_four hx)
  set a : ℕ → ℝ := fun n =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * DirichletDivisorH3.oscInt ε n x T
  have ha_summ : Summable a := by
    have hbound_a : ∀ n : ℕ, ‖a n‖ ≤
        ((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) +
          ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T|) *
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      by_cases hn : 2 * N + 1 ≤ n
      · have hfar := DirichletDivisorH3.abs_oscInt_le_far_tail hε hx hn
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      · push Not at hn
        have hmem : n ∈ Finset.range (2 * N + 1) := Finset.mem_range.mpr hn
        have hle_sum : |DirichletDivisorH3.oscInt ε n x T| ≤
            ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T| :=
          Finset.single_le_sum (f := fun m => |DirichletDivisorH3.oscInt ε m x T|)
            (fun _ _ => abs_nonneg _) hmem
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
          Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
        have hfar_nn : 0 ≤ (2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) := by positivity
        linarith
    exact Summable.of_norm_bounded (hS_summ.mul_left _) hbound_a
  have htsum_split : (∑' n : ℕ, a n) =
      (∑ n ∈ Finset.Icc 1 N, a n) +
      (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n) +
      (∑' k : ℕ, a (k + (2 * N + 1))) := by
    rw [← ha_summ.sum_add_tsum_nat_add (2 * N + 1)]
    congr 1
    have ha0 : a 0 = 0 := by simp [a]
    have hrange : Finset.range (2 * N + 1) =
        insert 0 (Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hrange, Finset.sum_insert (by simp), ha0, zero_add, Finset.sum_union hdisj]
  set m : ℕ → ℝ := fun n =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
      (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
        Real.sqrt Real.pi * Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4))
  have hmain_eq :
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ∑ n ∈ Finset.Icc 1 N, m n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (DirichletDivisorH3.main_term_rewrite hx0 (Finset.mem_Icc.mp hn).1).symm
  have hdiff_eq :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' n : ℕ, a n) -
        (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
              Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' k : ℕ, a (k + (2 * N + 1))) := by
    rw [hmain_eq, htsum_split, Finset.sum_sub_distrib]
    ring
  have hp1 := DirichletDivisorH3.part1_bound hε hε8 hC_nonneg hC hx
  have hp2 := DirichletDivisorH3.part2_bound hε hx
  have hp3 := DirichletDivisorH3.part3_bound hε hε8 hx
  dsimp only at hp1 hp2 hp3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  change |(1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' n : ℕ, a n) -
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4)| ≤
    K * x ^ ((1 : ℝ) / 4 + ε)
  rw [hdiff_eq]
  have htri1 := abs_add_le
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n))
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' k : ℕ, a (k + (2 * N + 1))))
  have htri2 := abs_add_le
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)))
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n))
  dsimp only [K]
  linarith
