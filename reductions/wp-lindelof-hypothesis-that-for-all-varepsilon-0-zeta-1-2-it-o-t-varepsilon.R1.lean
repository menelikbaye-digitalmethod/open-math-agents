import OMAStatements.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon
import Mathlib

/-!
# RH-isolation reduction for the Lindelof hypothesis (`wp-lindelof-hypothesis-...R1`)

Reduces the Lindelof hypothesis (`∀ ε > 0, ‖ζ(1/2 + it)‖ / t^ε → 0`) to two independent hypotheses:
1. `H1`: Mathlib's `RiemannHypothesis`.
2. `H2`: Unconditional polynomial growth of `ζ(s)` in `Re s ≥ 1/2` (away from `s = 1`) together
   with the unconditional functional-equation symmetry bound
   `‖ζ(1 - s)‖ ≤ C * |Im s| ^ (Re s - 1/2) * ‖ζ(s)‖` for `1/2 ≤ Re s ≤ 1`, `2 ≤ |Im s|`.

In `main`, we prove Littlewood's 1912 theorem (`RH ⇒ Lindelof`) unconditionally from `H1` and `H2`:
- `norm_riemannZeta_sub_one_le`: elementary telescoping bound `‖ζ(s) - 1‖ ≤ 3/4` on `Re s ≥ 2`,
  giving `‖Complex.log (ζ(s))‖ ≤ 7` on `Re s ≥ 2`.
- `hadamard_three_circles`: Hadamard's three-circles theorem deduced in 30 lines from Mathlib's
  `PhragmenLindelof.vertical_strip`.
- `log_zeta_on_ball`: holomorphic branch `L` of `log ζ` on `ball (4 + y*I) (7/2 - δ/2)` via
  `DifferentiableOn.isExactOn_ball`, using `H1` (`RiemannHypothesis`) for zero-freeness.
- `zeta_bound_right_line`: Borel-Caratheodory (`Complex.borelCaratheodory`) + Hadamard
  three-circles yield `‖ζ(1/2 + 2δ + iy)‖ ≤ |y|^η` for all `|y| ≥ T₀`.
- Final step in `main`: maximum modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`)
  on the compact rectangle `[1/2 - 2δ, 1/2 + 2δ] × [t/2, 2t]` with Gaussian damping
  `exp ((s - (1/2 + t*I))^2)` transfers the right-edge and reflected left-edge bounds to
  `‖ζ(1/2 + t*I)‖ = O(t^(ε/2)) = o(t^ε)`.

Author: gemini (2026-12-01).
-/

namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1

open Complex Filter Metric Set Topology
open scoped BigOperators

private lemma riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (hne1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq := hRH s hz hnt hne1
  linarith

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := by
    have h1 := LSeriesSummable_one_iff.mpr hs1
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, hs_ne]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have h01 : ∑ i ∈ Finset.range 2, (1 : ℂ) / (i : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs_ne]
  rw [h01] at hshift
  have hmaj_sum : HasSum (fun n : ℕ =>
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) (3 / 4 : ℝ) := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
      · intro k
        have hle : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
          gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num]
    refine htele.congr_fun fun k => ?_
    simp [Nat.add_assoc]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
    have hinv : 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [show ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) by norm_cast]
      exact one_div_le_one_div_of_le (by positivity) hpow
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
      linarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
        push_cast; ring
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hdiff]
      have hsq : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]
        gcongr; norm_num
      have h2 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq
      have h1' : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ s.re ≤ 1 / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        simpa [Nat.add_assoc] using hinv
      linarith
  rw [← hshift.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hnorm_sum hmaj_sum.summable
    _ = 3 / 4 := hmaj_sum.tsum_eq

private lemma riemannZeta_mem_slitPlane_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane := by
  have h := norm_riemannZeta_sub_one_le hs
  have hre : |(riemannZeta s).re - 1| ≤ 3 / 4 := by
    have := Complex.abs_re_le_norm (riemannZeta s - 1)
    simpa using this.trans h
  left
  linarith [(abs_le.mp hre).1]

private lemma norm_log_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (riemannZeta s)‖ ≤ 7 := by
  have h := norm_riemannZeta_sub_one_le hs
  have hup : ‖riemannZeta s‖ ≤ 7 / 4 := by
    have := norm_sub_norm_le (riemannZeta s) 1
    simp only [norm_one] at this
    linarith
  have hlo : 1 / 4 ≤ ‖riemannZeta s‖ := by
    have := norm_sub_norm_le 1 (riemannZeta s)
    simp only [norm_one, norm_sub_rev] at this
    linarith
  have hlog : |Real.log ‖riemannZeta s‖| ≤ 3 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖riemannZeta s‖ :=
        Real.log_le_log (by norm_num) hlo
      have h2 : Real.log (4 : ℝ) ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [one_div, Real.log_inv] at h1
      linarith
    · have h1 : Real.log ‖riemannZeta s‖ ≤ Real.log (7 / 4 : ℝ) :=
        Real.log_le_log (by linarith) hup
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  have harg : |Complex.arg (riemannZeta s)| ≤ 4 := by
    have h1 := Complex.abs_arg_le_pi (riemannZeta s)
    linarith [Real.pi_lt_four]
  rw [Complex.log]
  calc ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ) + ((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖
      ≤ ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ)‖ + ‖((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.log ‖riemannZeta s‖| + |Complex.arg (riemannZeta s)| := by
        simp [Complex.norm_real]
    _ ≤ 7 := by linarith

private lemma hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hb₁ : ∀ z ∈ sphere c r₁, ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ sphere c r₃, ‖f z‖ ≤ M₃)
    {z : ℂ} (hz : z ∈ sphere c r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  let a : ℝ := Real.log r₁
  let b : ℝ := Real.log r₃
  have hab : a < b := Real.log_lt_log hr₁ (h12.trans h23)
  let α : ℝ := Real.log (M₃ / M₁) / (b - a)
  let β : ℝ := Real.log M₁ - α * a
  let g : ℂ → ℂ := fun w => f (c + Complex.exp w) * Complex.exp (-((α : ℂ) * w + (β : ℂ)))
  have hmaps : MapsTo (fun w : ℂ => c + Complex.exp w) (closure (re ⁻¹' Ioo a b)) (closedBall c r₃) := by
    intro w hw
    have hw_le : w.re ≤ b := by
      have hcl : closure (re ⁻¹' Ioo a b) = re ⁻¹' Icc a b := by
        rw [← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
          closure_Ioo hab.ne]
      rw [hcl] at hw
      exact hw.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw_le).trans_eq (Real.exp_log hr₃)
  have hsub : closedBall c r₃ ⊆ ball c R := closedBall_subset_ball h3R
  have hg_diff : DiffContOnCl ℂ g (re ⁻¹' Ioo a b) := by
    have hcomp_diff : DifferentiableOn ℂ (fun w : ℂ => f (c + Complex.exp w)) (re ⁻¹' Ioo a b) := by
      intro w hw
      have hw_mem : c + Complex.exp w ∈ ball c R := hsub (hmaps (subset_closure hw))
      have hf_at : DifferentiableAt ℂ f (c + Complex.exp w) :=
        hf.differentiableAt (isOpen_ball.mem_nhds hw_mem)
      exact (hf_at.comp w ((differentiableAt_const c).add Complex.differentiableAt_exp)).differentiableWithinAt
    have hcomp_cont : ContinuousOn (fun w : ℂ => f (c + Complex.exp w)) (closure (re ⁻¹' Ioo a b)) :=
      (hf.continuousOn.mono hsub).comp ((continuous_const.add Complex.continuous_exp).continuousOn) hmaps
    have hexp_diff : Differentiable ℂ (fun w : ℂ => Complex.exp (-((α : ℂ) * w + (β : ℂ)))) := by
      fun_prop
    exact ⟨hcomp_diff.mul hexp_diff.differentiableOn, hcomp_cont.mul hexp_diff.continuous.continuousOn⟩
  have hg_bdd : ∃ K : ℝ, ∀ w ∈ re ⁻¹' Ioo a b, ‖g w‖ ≤ K := by
    have hcomp : IsCompact (closedBall c r₃) := isCompact_closedBall c r₃
    obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
    let K₂ : ℝ := max (Real.exp (-(α * a + β))) (Real.exp (-(α * b + β)))
    refine ⟨max K₁ 0 * K₂, fun w hw => ?_⟩
    have hw_mem : c + Complex.exp w ∈ closedBall c r₃ := hmaps (subset_closure hw)
    have h1 : ‖f (c + Complex.exp w)‖ ≤ max K₁ 0 := (hK₁ _ hw_mem).trans (le_max_left _ _)
    have h2 : ‖Complex.exp (-((α : ℂ) * w + (β : ℂ)))‖ ≤ K₂ := by
      rw [Complex.norm_exp]
      have hre : (-((α : ℂ) * w + (β : ℂ))).re = -(α * w.re + β) := by simp
      rw [hre]
      by_cases hα : 0 ≤ α
      · exact (Real.exp_le_exp.mpr (by nlinarith [hw.1])).trans (le_max_left _ _)
      · push Not at hα
        exact (Real.exp_le_exp.mpr (by nlinarith [hw.2])).trans (le_max_right _ _)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hg_growth : ∃ c₀ < Real.pi / (b - a), ∃ B : ℝ,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun w => Real.exp (B * Real.exp (c₀ * |w.im|)) := by
    obtain ⟨K, hK⟩ := hg_bdd
    refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K 0, ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hK w hw).trans (le_max_left _ _)
  have hle_a : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₁ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₁]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₁ := by
      simp [hw, β]; ring
    rw [hre, Real.exp_neg, Real.exp_log hM₁]
    calc ‖f (c + Complex.exp w)‖ * M₁⁻¹ ≤ M₁ * M₁⁻¹ := by gcongr; exact hb₁ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₁.ne'
  have hle_b : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₃ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₃]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₃ := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      simp only [neg_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hw, β, α]
      rw [Real.log_div hM₃.ne' hM₁.ne']
      field_simp [hba]
      ring
    rw [hre, Real.exp_neg, Real.exp_log hM₃]
    calc ‖f (c + Complex.exp w)‖ * M₃⁻¹ ≤ M₃ * M₃⁻¹ := by gcongr; exact hb₃ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₃.ne'
  have hz_ne : z - c ≠ 0 := by
    intro h
    have := mem_sphere.mp hz
    rw [dist_eq_norm, h, norm_zero] at this
    linarith
  let w0 : ℂ := Complex.log (z - c)
  have hw0_re : w0.re = Real.log r₂ := by
    have hdist : ‖z - c‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp [w0]
    rw [Complex.log_re, hdist]
  have hw0_exp : c + Complex.exp w0 = z := by
    rw [Complex.exp_log hz_ne]; ring
  have hpl := PhragmenLindelof.vertical_strip hg_diff hg_growth hle_a hle_b
    (by rw [hw0_re]; exact (Real.log_lt_log hr₁ h12).le)
    (by rw [hw0_re]; exact (Real.log_lt_log hr₂ h23).le)
  have hg_w0 : ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) ≤ 1 := by
    have hre : (-((α : ℂ) * w0 + (β : ℂ))).re = -(α * Real.log r₂ + β) := by
      simp [hw0_re]
    have hnorm : ‖g w0‖ = ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) := by
      simp only [g, hw0_exp, norm_mul, Complex.norm_exp, hre]
    rwa [← hnorm]
  have hle_exp : ‖f z‖ ≤ Real.exp (α * Real.log r₂ + β) := by
    rw [Real.exp_neg] at hg_w0
    have hpos : 0 < Real.exp (α * Real.log r₂ + β) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hg_w0 hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  refine hle_exp.trans_eq ?_
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  rw [Real.rpow_def_of_pos hM₁, Real.rpow_def_of_pos hM₃, ← Real.exp_add]
  congr 1
  have hba : b - a = Real.log (r₃ / r₁) := by dsimp [a, b]; rw [Real.log_div hr₃.ne' hr₁.ne']
  have hba_ne : Real.log (r₃ / r₁) ≠ 0 := by rw [← hba]; linarith
  have h21 : Real.log r₂ - a = Real.log (r₂ / r₁) := by dsimp [a]; rw [Real.log_div hr₂.ne' hr₁.ne']
  have hM : Real.log (M₃ / M₁) = Real.log M₃ - Real.log M₁ := Real.log_div hM₃.ne' hM₁.ne'
  dsimp only [α, β, θ]
  rw [hba, hM]
  have hr2_eq : Real.log r₂ = a + Real.log (r₂ / r₁) := by linarith [h21]
  rw [hr2_eq]
  field_simp [hba_ne]
  ring

private lemma log_zeta_on_ball (hRH : RiemannHypothesis) {δ y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (hy : 6 ≤ |y|) :
    let c : ℂ := (4 : ℂ) + (y : ℂ) * I
    let R : ℝ := 7 / 2 - δ / 2
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c R) ∧
      (∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z) ∧
      (∀ z ∈ sphere c 2, ‖L z‖ ≤ 7) ∧
      ‖L c‖ ≤ 7 := by
  intro c R
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hball_prop : ∀ z ∈ ball c R, 1 / 2 + δ / 2 < z.re ∧ 2 ≤ |z.im| ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c‖ < R := by simpa [dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c‖ := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this
    have him1 : |z.im - y| ≤ ‖z - c‖ := by
      have := Complex.abs_im_le_norm (z - c)
      simpa [c] using this
    have hzre : 1 / 2 + δ / 2 < z.re := by
      dsimp [R] at hdist; linarith [(abs_le.mp hre1).1]
    have hzim : 2 ≤ |z.im| := by
      have h1 : |y| - |z.im| ≤ |y - z.im| := abs_sub_abs_le_abs_sub y z.im
      rw [abs_sub_comm] at h1
      dsimp [R] at hdist
      linarith
    have hzne1 : z ≠ 1 := by
      intro h; subst h; simp at hzim; norm_num at hzim
    exact ⟨hzre, hzim, hzne1⟩
  have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c R) :=
    fun z hz => (differentiableAt_riemannZeta (hball_prop z hz).2.2).differentiableWithinAt
  have hZ_ne : ∀ z ∈ ball c R, riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨hzre, _, hzne1⟩ := hball_prop z hz
    exact riemannZeta_ne_zero_of_RH hRH (by linarith) hzne1
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z) (ball c R) :=
    (hZ_diff.deriv isOpen_ball).div hZ_diff hZ_ne
  obtain ⟨L, hLc, hL_deriv⟩ := hlogD_diff.isExactOn_ball.with_val_at c (Complex.log (riemannZeta c))
  have hL_diff : DifferentiableOn ℂ L (ball c R) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_eq : ∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z := by
    have hconst : ∀ z ∈ ball c R,
        HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have h1 := (hZ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 := (hL_deriv z hz).neg.cexp
      have H := h1.mul h2
      have h0 : deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z)) = 0 := by
        field_simp [hZ_ne z hz]
        ring
      change HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w))
        (deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z))) z at H
      rwa [h0] at H
    have hval_c : riemannZeta c * Complex.exp (-L c) = 1 := by
      rw [hLc, Complex.exp_neg, Complex.exp_log (hZ_ne c (mem_ball_self hRpos)),
        mul_inv_cancel₀ (hZ_ne c (mem_ball_self hRpos))]
    intro z hz
    have hEq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hRpos)
    rw [hval_c] at hEq
    calc Complex.exp (L z) = (riemannZeta z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [hEq, one_mul]
      _ = riemannZeta z := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hball2_sub : ball c 2 ⊆ ball c R := ball_subset_ball (by dsimp [R]; linarith)
  have hball2_re : ∀ z ∈ closedBall c 2, 2 ≤ z.re := by
    intro z hz
    have hdist : ‖z - c‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c‖ := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this
    linarith [(abs_le.mp hre1).1]
  have hL_eq_log_ball2 : ∀ z ∈ ball c 2, L z = Complex.log (riemannZeta z) := by
    have hconst : ∀ z ∈ ball c 2,
        HasDerivAt (fun w => L w - Complex.log (riemannZeta w)) 0 z := by
      intro z hz
      have hzR : z ∈ ball c R := hball2_sub hz
      have h1 := hL_deriv z hzR
      have h2 := ((hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).clog
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z (ball_subset_closedBall hz)))
      have H := h1.sub h2
      change HasDerivAt (fun w => L w - Complex.log (riemannZeta w))
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c 2).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    simp only [hLc, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph_le : ∀ z ∈ sphere c 2, ‖L z‖ ≤ 7 := by
    intro z hz
    have hz_cl : z ∈ closedBall c 2 := sphere_subset_closedBall hz
    have hzR : z ∈ ball c R := closedBall_subset_ball (by dsimp [R]; linarith) hz_cl
    have hseq_lim : Tendsto (fun n : ℕ => c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c))
        atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have h1r : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h1 : Tendsto (fun n : ℕ => ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1r
        simpa [Function.comp_def] using h
      have h2 := (tendsto_const_nhds (x := c)).add (h1.mul (tendsto_const_nhds (x := z - c)))
      simpa using h2
    have hL_cont : ContinuousAt L z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hlog_cont : ContinuousAt (fun w => Complex.log (riemannZeta w)) z :=
      (Complex.differentiableAt_log
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z hz_cl))).continuousAt.comp
        (hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hev_eq : ∀ n : ℕ, L (c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c)) =
        Complex.log (riemannZeta (c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c))) := by
      intro n
      apply hL_eq_log_ball2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by
          have : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
          linarith)]
      have hzc : ‖z - c‖ = 2 := by simpa [mem_sphere, dist_eq_norm] using hz
      rw [hzc]
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hLz_eq : L z = Complex.log (riemannZeta z) :=
      tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
        ((hlog_cont.tendsto.comp hseq_lim).congr fun n => (hev_eq n).symm)
    rw [hLz_eq]
    exact norm_log_riemannZeta_le_of_two_le_re (hball2_re z hz_cl)
  refine ⟨L, hL_diff, hexp_eq, hsph_le, ?_⟩
  rw [hLc]
  exact norm_log_riemannZeta_le_of_two_le_re (by simp [c]; norm_num)

private lemma zeta_bound_right_line (hRH : RiemannHypothesis)
    (hPoly : ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (hη : 0 < η) :
    ∃ T₀ : ℝ, 6 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ |y| →
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ |y| ^ η := by
  obtain ⟨A, C, hC, hPoly⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let R : ℝ := 7 / 2 - δ / 2
  let r₁ : ℝ := 2
  let r₂ : ℝ := 7 / 2 - 2 * δ
  let r₃ : ℝ := 7 / 2 - δ
  have h12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have h23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have h3R : r₃ < R := by dsimp [r₃, R]; linarith
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  have hθ_lt1 : θ < 1 := by
    have hden : 0 < Real.log (r₃ / r₁) :=
      Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr (h12.trans h23))
    rw [div_lt_one hden]
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right h23 (by norm_num))
  let K_M : ℝ := max (Real.log C) 0 + A' * 2 + 1
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  let K_B : ℝ := 2 * K_M * r₃ / (R - r₃) + 7 * (R + r₃) / (R - r₃)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hr3_pos : 0 < r₃ := by dsimp [r₃]; linarith
  have hKB_pos : 0 < K_B := by
    have : 0 < R - r₃ := by linarith
    dsimp [K_B]; positivity
  have hlim_zero : Tendsto (fun u : ℝ =>
      7 ^ (1 - θ) * K_B ^ θ * (Real.log u) ^ (θ - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => v ^ (θ - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)
      refine h.congr fun v => ?_
      congr 1; ring
    simpa using (h1.comp Real.tendsto_log_atTop).const_mul (7 ^ (1 - θ) * K_B ^ θ)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_zero) η hη
  let T₀ : ℝ := max (max T₁ 6) (Real.exp 2)
  have hT₀_6 : 6 ≤ T₀ := (le_max_right T₁ 6).trans (le_max_left _ _)
  refine ⟨T₀, hT₀_6, fun y hy => ?_⟩
  have hy6 : 6 ≤ |y| := hT₀_6.trans hy
  have hy_exp2 : Real.exp 2 ≤ |y| := (le_max_right _ _).trans hy
  have hlog_ge2 : 2 ≤ Real.log |y| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hy_exp2
  have hlog_pos : 0 < Real.log |y| := by linarith
  let c : ℂ := (4 : ℂ) + (y : ℂ) * I
  obtain ⟨L, hL_diff, hL_exp, hL_sph, hL_c⟩ := log_zeta_on_ball hRH hδ0 hδ1 hy6
  let M : ℝ := K_M * Real.log |y|
  have hM_pos : 0 < M := mul_pos hKM_pos hlog_pos
  have hre_le : ∀ w ∈ ball (0 : ℂ) R, (L (c + w)).re ≤ M := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
    have hdist : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
    have hre1 : 1 / 2 ≤ (c + w).re := by
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      simp only [add_re, c, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, re_ofNat]
      dsimp [R] at hdist
      linarith
    have him_lo : 2 ≤ |(c + w).im| := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm w)).1
      have h2 := (abs_le.mp (Complex.abs_im_le_norm w)).2
      have him_eq : (c + w).im = y + w.im := by simp [c]
      rw [him_eq]
      have h3 : |y| - |w.im| ≤ |y + w.im| := by
        simpa using abs_sub_abs_le_abs_sub y (-w.im)
      have h4 : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hdist.le
      dsimp [R] at h4
      linarith
    have him_hi : |(c + w).im| ≤ 2 * |y| := by
      have him_eq : (c + w).im = y + w.im := by simp [c]
      rw [him_eq]
      have h4 : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hdist.le
      dsimp [R] at h4
      calc |y + w.im| ≤ |y| + |w.im| := abs_add_le _ _
        _ ≤ |y| + 7 / 2 := by linarith
        _ ≤ 2 * |y| := by linarith
    have hZ_le := hPoly (c + w) hre1 him_lo
    have hZ_le' : ‖riemannZeta (c + w)‖ ≤ C * (2 * |y|) ^ A' := by
      calc ‖riemannZeta (c + w)‖ ≤ C * |(c + w).im| ^ A := hZ_le
        _ ≤ C * |(c + w).im| ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) hC.le
        _ ≤ C * (2 * |y|) ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) him_hi hA') hC.le
    have hZ_pos : 0 < ‖riemannZeta (c + w)‖ := by
      rw [← hL_exp (c + w) hcw, Complex.norm_exp]
      exact Real.exp_pos _
    have hre_eq : (L (c + w)).re = Real.log ‖riemannZeta (c + w)‖ := by
      rw [← hL_exp (c + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c + w)‖
        ≤ Real.log (C * (2 * |y|) ^ A') := Real.log_le_log hZ_pos hZ_le'
      _ = Real.log C + A' * Real.log (2 * |y|) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith)]
      _ = Real.log C + A' * (Real.log 2 + Real.log |y|) := by
          rw [Real.log_mul (by norm_num) (by linarith)]
      _ ≤ max (Real.log C) 0 + A' * (2 * Real.log |y|) := by
          have hlog2 : Real.log 2 ≤ Real.log |y| := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C) 0]
      _ ≤ K_M * Real.log |y| := by
          dsimp [K_M]
          nlinarith [le_max_right (Real.log C) 0]
  have hbc : ∀ z ∈ sphere c r₃, ‖L z‖ ≤ K_B * Real.log |y| := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => L (c + w)) (ball (0 : ℂ) R) := by
      intro w hw
      have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hzc_norm]; exact h3R
    have hB := Complex.borelCaratheodory hM_pos hshift_diff hre_le hR_pos hzc_mem
    have hcz : c + (z - c) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R - r₃ := by linarith
    have h2 : ‖L c‖ * (R + r₃) / (R - r₃) ≤ 7 * (R + r₃) / (R - r₃) * Real.log |y| := by
      have hstep : ‖L c‖ * (R + r₃) / (R - r₃) ≤ 7 * (R + r₃) / (R - r₃) := by
        gcongr
      have hpos7 : 0 < 7 * (R + r₃) / (R - r₃) := div_pos (by positivity) hden_pos
      nlinarith
    dsimp [K_B, M] at hB ⊢
    have halg : 2 * (K_M * Real.log |y|) * r₃ / (R - r₃) =
        2 * K_M * r₃ / (R - r₃) * Real.log |y| := by ring
    linarith
  let z0 : ℂ := ((1 / 2 + 2 * δ : ℝ) : ℂ) + (y : ℂ) * I
  have hz0_sph : z0 ∈ sphere c r₂ := by
    rw [mem_sphere, dist_eq_norm]
    have hsub : z0 - c = ((-r₂ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [z0, c, r₂]; ring
      · simp [z0, c]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by dsimp [r₂]; linarith), neg_neg]
  have hz0_ball : z0 ∈ ball c R := sphere_subset_closedBall hz0_sph |>
    (closedBall_subset_ball (h23.trans h3R))
  have h3c := hadamard_three_circles (by norm_num : (0 : ℝ) < r₁) h12 h23 h3R
    (by norm_num : (0 : ℝ) < 7) (mul_pos hKB_pos hlog_pos) hL_diff hL_sph hbc hz0_sph
  have hLz0_re : Real.log ‖riemannZeta z0‖ ≤
      7 ^ (1 - θ) * (K_B * Real.log |y|) ^ θ := by
    have heq : Real.log ‖riemannZeta z0‖ = (L z0).re := by
      rw [← hL_exp z0 hz0_ball, Complex.norm_exp, Real.log_exp]
    rw [heq]
    exact (Complex.re_le_norm (L z0)).trans h3c
  have hyT₁ : T₁ ≤ |y| := ((le_max_left T₁ 6).trans (le_max_left _ _)).trans hy
  have hsmall : 7 ^ (1 - θ) * K_B ^ θ * (Real.log |y|) ^ (θ - 1) < η := by
    have h := hT₁ |y| hyT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hlog_final : Real.log ‖riemannZeta z0‖ ≤ η * Real.log |y| := by
    have hprod : 7 ^ (1 - θ) * (K_B * Real.log |y|) ^ θ =
        (7 ^ (1 - θ) * K_B ^ θ * (Real.log |y|) ^ (θ - 1)) * Real.log |y| := by
      rw [Real.mul_rpow hKB_pos.le hlog_pos.le]
      have hrp : (Real.log |y|) ^ (θ - 1) * Real.log |y| = (Real.log |y|) ^ θ := by
        conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
      linear_combination (7 ^ (1 - θ) * K_B ^ θ) * hrp.symm
    rw [hprod] at hLz0_re
    nlinarith
  have hZ0_pos : 0 < ‖riemannZeta z0‖ := by
    rw [← hL_exp z0 hz0_ball, Complex.norm_exp]; exact Real.exp_pos _
  rw [← Real.exp_log hZ0_pos, Real.rpow_def_of_pos (by linarith : 0 < |y|)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The Riemann Hypothesis (Mathlib's `RiemannHypothesis`). -/
def H1 : Prop := RiemannHypothesis

/-- Unconditional polynomial growth of `riemannZeta` in the right half-plane `Re s ≥ 1/2`
(for `|Im s| ≥ 2`) together with the functional-equation symmetry bound on `1/2 ≤ Re s ≤ 1`. -/
def H2 : Prop :=
  (∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ A) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
    ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon.main := by
  rintro hRH ⟨hPoly, ⟨Cfe, hCfe, hFE⟩⟩ ε hε
  let δ : ℝ := min (ε / 4) (1 / 16)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨T₀, hT₀, hRight⟩ := zeta_bound_right_line hRH hPoly hδ0 hδ1 hη
  obtain ⟨A, Cp, hCp, hPoly_bound⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let C_poly : ℝ := max Cp (Cfe * Cp)
  have hC_poly : 0 < C_poly := lt_of_lt_of_le hCp (le_max_left _ _)
  -- Exponential damping kills polynomial growth on top and bottom edges of the rectangle
  have hdamp_lim : Tendsto
      (fun t : ℝ => C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ ((A' + 1) / 2) * Real.exp (-u)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A' + 1) / 2) 1 one_pos
      simpa using h
    have h2 : Tendsto (fun t : ℝ => t ^ 2 / 4) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have h3 : Tendsto (fun t : ℝ => (t ^ 2 / 4) ^ ((A' + 1) / 2) * Real.exp (-(t ^ 2 / 4)))
        atTop (𝓝 0) := h1.comp h2
    have h4 := h3.const_mul (C_poly * 4 ^ (A' + 1) * Real.exp 1)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsq : (t ^ 2 / 4) ^ ((A' + 1) / 2) = (t / 2) ^ (A' + 1) := by
      rw [show t ^ 2 / 4 = (t / 2) ^ (2 : ℝ) by norm_cast; ring,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hsq, show (2 * t : ℝ) = 4 * (t / 2) by ring, Real.mul_rpow (by norm_num) (by positivity),
      show 1 - t ^ 2 / 4 = 1 + -(t ^ 2 / 4) by ring, Real.exp_add]
    ring
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hdamp_lim) 1 one_pos
  let M_const : ℝ := max (max (2 ^ η * Real.exp (4 * δ ^ 2))
      (Cfe * 2 ^ (2 * δ + η) * Real.exp (4 * δ ^ 2))) 1
  have hM_pos : 0 < M_const := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmain_bound : ∀ t : ℝ, max (max (2 * T₀) T₂) 10 ≤ t →
      ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ ≤ M_const * t ^ (δ + η) := by
    intro t ht
    have ht10 : 10 ≤ t := (le_max_right _ _).trans ht
    have htT₀ : 2 * T₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
    have htT₂ : T₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    have ht0 : 0 < t := by linarith
    let a : ℝ := 1 / 2 - 2 * δ
    let b : ℝ := 1 / 2 + 2 * δ
    let c₀ : ℝ := t / 2
    let d₀ : ℝ := 2 * t
    have hab : a < b := by dsimp [a, b]; linarith
    have hcd : c₀ < d₀ := by dsimp [c₀, d₀]; linarith
    let U : Set ℂ := Ioo a b ×ℂ Ioo c₀ d₀
    have hU_bdd : Bornology.IsBounded U := (isBounded_Ioo a b).reProdIm (isBounded_Ioo c₀ d₀)
    have hU_cl : closure U = Icc a b ×ℂ Icc c₀ d₀ := by
      simp [U, closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    let Φ : ℂ → ℂ := fun s =>
      riemannZeta s * ((t : ℂ) ^ (-(δ + η : ℂ) + (s - 1 / 2) / 2)) *
        Complex.exp ((s - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)
    have hΦ_diff : DiffContOnCl ℂ Φ U := by
      have hdiff_cl : DifferentiableOn ℂ Φ (closure U) := by
        intro s hs
        rw [hU_cl] at hs
        have hsne1 : s ≠ 1 := by
          intro h; subst h
          have him1 : c₀ ≤ (1 : ℂ).im := hs.2.1
          simp [c₀] at him1; linarith
        have hZ := differentiableAt_riemannZeta hsne1
        have hpow : DifferentiableAt ℂ
            (fun w : ℂ => (t : ℂ) ^ (-(δ + η : ℂ) + (w - 1 / 2) / 2)) s :=
          (differentiableAt_const _).cpow
            ((differentiableAt_const _).add ((differentiableAt_id.sub (differentiableAt_const _)).div_const 2))
            (Or.inl (by simpa using ht0))
        have hexp : DifferentiableAt ℂ
            (fun w : ℂ => Complex.exp ((w - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)) s := by
          fun_prop
        exact ((hZ.mul hpow).mul hexp).differentiableWithinAt
      exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
    have hΦ_front : ∀ s ∈ frontier U, ‖Φ s‖ ≤ M_const := by
      intro s hs
      have hfr : frontier U = ({a, b} ×ℂ Icc c₀ d₀) ∪ (Icc a b ×ℂ {c₀, d₀}) := by
        dsimp only [U]
        rw [frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne,
          frontier_Ioo hab, frontier_Ioo hcd, Set.union_comm]
      rw [hfr] at hs
      have hnorm_pow : ‖(t : ℂ) ^ (-(δ + η : ℂ) + (s - 1 / 2) / 2)‖ =
          t ^ (-(δ + η) + (s.re - 1 / 2) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        congr 1; simp
      have hnorm_exp : ‖Complex.exp ((s - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)‖ =
          Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [sq, mul_re, sub_re, add_re, ofReal_re, mul_im, sub_im, add_im, ofReal_im,
          I_re, I_im, div_ofNat_re, one_re, div_ofNat_im, one_im]
        ring
      rw [show Φ s = _ from rfl, norm_mul, norm_mul, hnorm_pow, hnorm_exp]
      rcases hs with ⟨hsre, hsim⟩ | ⟨hsre, hsim⟩
      · -- Vertical sides: s.re = a or s.re = b, s.im ∈ [t/2, 2t]
        have him_ge : T₀ ≤ |s.im| := by
          rw [abs_of_pos (by dsimp [c₀] at hsim; linarith [hsim.1])]
          dsimp [c₀] at hsim; linarith [hsim.1]
        have him_le : |s.im| ≤ 2 * t := by
          rw [abs_of_pos (by dsimp [c₀] at hsim; linarith [hsim.1])]
          exact hsim.2
        have him_pos : 0 < s.im := by dsimp [c₀] at hsim; linarith [hsim.1]
        rcases hsre with hleft | hright
        · -- Left side: s.re = a = 1/2 - 2δ
          have hexp_pow : -(δ + η) + (s.re - 1 / 2) / 2 = -(2 * δ + η) := by
            rw [hleft]; dsimp [a]; ring
          have hexp_gauss : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
              Real.exp (4 * δ ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [hleft]; dsimp [a]
            nlinarith [sq_nonneg (s.im - t)]
          let s' : ℂ := 1 - s
          have hs'_re : s'.re = 1 / 2 + 2 * δ := by simp [s', hleft, a]; ring
          have hs'_im : s'.im = -s.im := by simp [s']
          have hs'_eq : s' = ((1 / 2 + 2 * δ : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp [hs'_re, hs'_im]
          have hZ_s' : ‖riemannZeta s'‖ ≤ (2 * t) ^ η := by
            rw [hs'_eq]
            have h1 := hRight (-s.im) (by rw [abs_neg]; exact him_ge)
            rw [abs_neg] at h1
            exact h1.trans (Real.rpow_le_rpow (by positivity) him_le hη.le)
          have hZ_s : ‖riemannZeta s‖ ≤ Cfe * (2 * t) ^ (2 * δ + η) := by
            have hfe := hFE s' (by linarith [hs'_re]) (by linarith [hs'_re])
              (by rw [hs'_im, abs_neg]; linarith [him_ge, hT₀])
            have h1s : 1 - s' = s := by simp [s']
            rw [h1s, hs'_re, hs'_im, abs_neg,
              show (1 / 2 + 2 * δ) - 1 / 2 = 2 * δ by ring] at hfe
            calc ‖riemannZeta s‖ ≤ Cfe * |s.im| ^ (2 * δ) * ‖riemannZeta s'‖ := hfe
              _ ≤ Cfe * (2 * t) ^ (2 * δ) * (2 * t) ^ η := by
                  gcongr
              _ = Cfe * (2 * t) ^ (2 * δ + η) := by
                  rw [mul_assoc, ← Real.rpow_add (by positivity)]
          rw [hexp_pow]
          have hcancel : (2 * t) ^ (2 * δ + η) * t ^ (-(2 * δ + η)) = 2 ^ (2 * δ + η) := by
            rw [Real.mul_rpow (by norm_num) ht0.le, mul_assoc,
              ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
          calc ‖riemannZeta s‖ * t ^ (-(2 * δ + η)) *
                Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
              ≤ (Cfe * (2 * t) ^ (2 * δ + η)) * t ^ (-(2 * δ + η)) * Real.exp (4 * δ ^ 2) := by
                gcongr
            _ = Cfe * 2 ^ (2 * δ + η) * Real.exp (4 * δ ^ 2) := by
                rw [mul_assoc Cfe, hcancel]
            _ ≤ M_const := (le_max_right _ _).trans (le_max_left _ _)
        · -- Right side: s.re = b = 1/2 + 2δ
          have hexp_pow : -(δ + η) + (s.re - 1 / 2) / 2 = -η := by
            rw [hright]; dsimp [b]; ring
          have hexp_gauss : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
              Real.exp (4 * δ ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [hright]; dsimp [b]
            nlinarith [sq_nonneg (s.im - t)]
          have hs_eq : s = ((1 / 2 + 2 * δ : ℝ) : ℂ) + (s.im : ℂ) * I := by
            apply Complex.ext
            · simpa [b] using hright
            · simp
          have hZ_s : ‖riemannZeta s‖ ≤ (2 * t) ^ η := by
            rw [hs_eq]
            exact (hRight s.im him_ge).trans (Real.rpow_le_rpow (by positivity) him_le hη.le)
          rw [hexp_pow]
          have hcancel : (2 * t) ^ η * t ^ (-η) = 2 ^ η := by
            rw [Real.mul_rpow (by norm_num) ht0.le, mul_assoc,
              ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
          calc ‖riemannZeta s‖ * t ^ (-η) * Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
              ≤ (2 * t) ^ η * t ^ (-η) * Real.exp (4 * δ ^ 2) := by gcongr
            _ = 2 ^ η * Real.exp (4 * δ ^ 2) := by rw [hcancel]
            _ ≤ M_const := (le_max_left _ _).trans (le_max_left _ _)
      · -- Horizontal sides: s.im = t/2 or s.im = 2t, s.re ∈ [1/2 - 2δ, 1/2 + 2δ]
        have hpow_le1 : t ^ (-(δ + η) + (s.re - 1 / 2) / 2) ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          dsimp [b] at hsre; linarith [hsre.2]
        have hsq_im : t ^ 2 / 4 ≤ (s.im - t) ^ 2 := by
          rcases hsim with hbot | htop
          · rw [hbot]; dsimp [c₀]; nlinarith
          · rw [htop]; dsimp [d₀]; nlinarith
        have hexp_le : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
            Real.exp (1 - t ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          have hre_sq : (s.re - 1 / 2) ^ 2 ≤ 1 := by
            dsimp [a, b] at hsre
            nlinarith [hsre.1, hsre.2]
          linarith
        have him_bounds : 2 ≤ |s.im| ∧ |s.im| ≤ 2 * t := by
          rcases hsim with hbot | htop
          · rw [hbot]; dsimp [c₀]; rw [abs_of_pos (by linarith)]; constructor <;> linarith
          · rw [htop]; dsimp [d₀]; rw [abs_of_pos (by linarith)]; constructor <;> linarith
        have hZ_poly : ‖riemannZeta s‖ ≤ C_poly * (2 * t) ^ (A' + 1) := by
          by_cases hhalf : 1 / 2 ≤ s.re
          · calc ‖riemannZeta s‖ ≤ Cp * |s.im| ^ A := hPoly_bound s hhalf him_bounds.1
              _ ≤ Cp * |s.im| ^ (A' + 1) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1])
                      (by linarith [le_max_left A 0])) hCp.le
              _ ≤ C_poly * (2 * t) ^ (A' + 1) := by
                  gcongr
                  · exact le_max_left _ _
                  · exact him_bounds.2
          · push Not at hhalf
            let s' : ℂ := 1 - s
            have hs'_re1 : 1 / 2 ≤ s'.re := by simp [s']; linarith
            have hs'_re2 : s'.re ≤ 1 := by simp [s']; dsimp [a] at hsre; linarith [hsre.1]
            have hs'_im : |s'.im| = |s.im| := by simp [s']
            have h1 := hFE s' hs'_re1 hs'_re2 (by rw [hs'_im]; exact him_bounds.1)
            have h2 := hPoly_bound s' hs'_re1 (by rw [hs'_im]; exact him_bounds.1)
            rw [show 1 - s' = s by simp [s'], hs'_im] at h1
            rw [hs'_im] at h2
            have hexp_le1 : s'.re - 1 / 2 ≤ 1 := by linarith
            calc ‖riemannZeta s‖
                ≤ Cfe * |s.im| ^ (s'.re - 1 / 2) * (Cp * |s.im| ^ A) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = (Cfe * Cp) * (|s.im| ^ (s'.re - 1 / 2) * |s.im| ^ A) := by ring
              _ ≤ (Cfe * Cp) * (|s.im| ^ (1 : ℝ) * |s.im| ^ A') :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul
                      (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1]) hexp_le1)
                      (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1]) (le_max_left _ _))
                      (by positivity) (by positivity)) (by positivity)
              _ = (Cfe * Cp) * |s.im| ^ (A' + 1) := by
                  rw [← Real.rpow_add (by linarith [him_bounds.1]), add_comm]
              _ ≤ C_poly * (2 * t) ^ (A' + 1) := by
                  gcongr
                  · exact le_max_right _ _
                  · exact him_bounds.2
        have hdamp_le1 : C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4) ≤ 1 := by
          have h := hT₂ t htT₂
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
          exact h.le
        calc ‖riemannZeta s‖ * t ^ (-(δ + η) + (s.re - 1 / 2) / 2) *
              Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
            ≤ (C_poly * (2 * t) ^ (A' + 1)) * 1 * Real.exp (1 - t ^ 2 / 4) := by gcongr
          _ = C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4) := by ring
          _ ≤ 1 := hdamp_le1
          _ ≤ M_const := le_max_right _ _
    have hpt_cl : (1 : ℂ) / 2 + (t : ℂ) * I ∈ closure U := by
      rw [hU_cl]
      refine ⟨?_, ?_⟩
      · simp [a, b]; linarith
      · simp [c₀, d₀]; constructor <;> linarith
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hΦ_diff hΦ_front hpt_cl
    have hΦ_at : ‖Φ ((1 : ℂ) / 2 + (t : ℂ) * I)‖ =
        ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ * t ^ (-(δ + η)) := by
      simp only [Φ, sub_self, sq, zero_mul, Complex.exp_zero, mul_one,
        show ((1 : ℂ) / 2 + (t : ℂ) * I) - 1 / 2 = (t : ℂ) * I by ring,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      congr 2
      simp
    rw [hΦ_at] at hmax
    have hmul := mul_le_mul_of_nonneg_right hmax (Real.rpow_pos_of_pos ht0 (δ + η)).le
    rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  -- Conclude ‖ζ(1/2 + it)‖ / t^ε → 0 via squeeze_zero'
  refine squeeze_zero' (g := fun t : ℝ => M_const * t ^ (-(ε / 2))) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _)
  · filter_upwards [eventually_ge_atTop (max (max (2 * T₀) T₂) 10)] with t ht
    have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_right _ _).trans ht)
    have ht0 : 0 < t := by linarith
    have h1 := hmain_bound t ht
    calc ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ / t ^ ε
        ≤ (M_const * t ^ (δ + η)) / t ^ ε := div_le_div_of_nonneg_right h1 (by positivity)
      _ = M_const * (t ^ (δ + η) / t ^ ε) := mul_div_assoc _ _ _
      _ = M_const * t ^ (δ + η - ε) := by rw [← Real.rpow_sub ht0]
      _ ≤ M_const * t ^ (-(ε / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [η]; linarith)) hM_pos.le
  · have h := (tendsto_rpow_neg_atTop (show 0 < ε / 2 by linarith)).const_mul M_const
    simpa using h

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1
