import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3
import Mathlib

/-!
Tao's entropy decrement bounds the squared divisibility error on the prime
shell `(16^r, 16^(r+1)]` by a drop in normalized block entropy. The finite
entropy and concentration lemmas use arguments from `Erdos67.erdos_67.R1.H1.R1.H2`.

Chebyshev's bounds give every sufficiently large shell reciprocal mass at
least a constant times `1 / (r + 1)`. Grouping indices in `[s, Bs)` gives the required
prime mass. The entropy bounds on these intervals telescope with a loss
proportional to `log s`. For geometrically increasing `s`, the harmonic
series forces one interval to have small divisibility error. Ultrafilter
limits of a sequence of counterexamples give the finite family conclusion.
-/

open Filter Finset Complex
open scoped Topology Classical BigOperators

namespace ChowlaR3H1

/- ### Exponential moment and entropy estimates -/

private lemma half_exp_add_exp_neg_le (y : ℝ) :
    (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact hpos y hy
    · have h1 := hpos (-y) (neg_nonneg.mpr hy)
      have heq1 : (Real.exp (-y) + Real.exp (- -y)) / 2 = (Real.exp y + Real.exp (-y)) / 2 := by
        rw [neg_neg, add_comm]
      have heq2 : (-y) ^ 2 / 2 = y ^ 2 / 2 := by ring
      rwa [heq1, heq2] at h1
  intro x hx
  let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hadd : HasDerivAt (fun u : ℝ => Real.exp u + Real.exp (-u))
        (Real.exp t + Real.exp (-t) * (-1)) t := h1.add h2
    have hsub : HasDerivAt (fun u : ℝ => Real.exp u - Real.exp (-u))
        (Real.exp t - Real.exp (-t) * (-1)) t := h1.sub h2
    have hmul : HasDerivAt (fun u : ℝ => u * (Real.exp u + Real.exp (-u)))
        (1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t + Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id t).mul hadd
    have htot := hmul.sub hsub
    have heq : (1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t + Real.exp (-t) * (-1))) -
        (Real.exp t - Real.exp (-t) * (-1)) = t * (Real.exp t - Real.exp (-t)) := by ring
    rw [heq] at htot
    exact htot
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [(hg_deriv t).deriv]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    exact mul_nonneg ht_pos.le (sub_nonneg.mpr hle)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono Set.self_mem_Ici ht ht
  let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (-(Real.exp (-(t ^ 2 / 2)) * g t / 2)) t := by
    intro t
    have hsq : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-t) t := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have h1 := (hpow.div_const 2).neg
      have heq : -(((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -t := by norm_num
      rw [heq] at h1
      exact h1
    have hexp1 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hsq.exp
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have havg : HasDerivAt (fun u : ℝ => (Real.exp u + Real.exp (-u)) / 2)
        ((Real.exp t + Real.exp (-t) * (-1)) / 2) t := (h1.add h2).div_const 2
    have htot := hexp1.mul havg
    have heq : Real.exp (-(t ^ 2 / 2)) * (-t) * ((Real.exp t + Real.exp (-t)) / 2) +
        Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t) * (-1)) / 2) =
        -(Real.exp (-(t ^ 2 / 2)) * g t / 2) := by
      dsimp [g]; ring
    rw [heq] at htot
    exact htot
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [(hh_deriv t).deriv]
    have hgn := hg_nonneg t ht_pos.le
    have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
    linarith [mul_nonneg hexp_pos.le hgn]
  have hh_le : h x ≤ h 0 := hh_anti Set.self_mem_Ici hx hx
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hh_le
  dsimp [h] at hh_le
  have hmul := mul_le_mul_of_nonneg_left hh_le (Real.exp_pos (x ^ 2 / 2)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

private lemma hoeffding_mgf {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hmean : ∑ a : α, w a = 0) (hbd : ∀ a : α, |w a| ≤ b) (t : ℝ) :
    (1 / (Fintype.card α : ℝ)) * ∑ a : α, Real.exp (t * w a) ≤ Real.exp (t ^ 2 * b ^ 2 / 2) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hw0 : ∀ a : α, w a = 0 := fun a => by
      have := hbd a
      exact abs_nonpos_iff.mp this
    simp [hw0, hcard_pos.ne']
  · have hpt : ∀ a : α,
        Real.exp (t * w a) ≤
          ((b - w a) / (2 * b)) * Real.exp (-(t * b)) +
          ((b + w a) / (2 * b)) * Real.exp (t * b) := by
      intro a
      have hwa := abs_le.mp (hbd a)
      have hc1 : 0 ≤ (b - w a) / (2 * b) := div_nonneg (by linarith) (by positivity)
      have hc2 : 0 ≤ (b + w a) / (2 * b) := div_nonneg (by linarith) (by positivity)
      have hcsum : (b - w a) / (2 * b) + (b + w a) / (2 * b) = 1 := by
        field_simp [hb_pos.ne']; ring
      have hcomb : ((b - w a) / (2 * b)) * (-(t * b)) + ((b + w a) / (2 * b)) * (t * b) = t * w a := by
        field_simp [hb_pos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-(t * b))) (Set.mem_univ (t * b)) hc1 hc2 hcsum
      simpa only [smul_eq_mul, hcomb] using hconv
    have hsum : ∑ a : α, Real.exp (t * w a) ≤
        (Fintype.card α : ℝ) * ((Real.exp (t * b) + Real.exp (-(t * b))) / 2) := by
      calc ∑ a : α, Real.exp (t * w a)
          ≤ ∑ a : α, (((b - w a) / (2 * b)) * Real.exp (-(t * b)) +
              ((b + w a) / (2 * b)) * Real.exp (t * b)) :=
            Finset.sum_le_sum fun a _ => hpt a
        _ = (∑ a : α, ((b - w a) / (2 * b))) * Real.exp (-(t * b)) +
            (∑ a : α, ((b + w a) / (2 * b))) * Real.exp (t * b) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = ((Fintype.card α : ℝ) / 2) * Real.exp (-(t * b)) +
            ((Fintype.card α : ℝ) / 2) * Real.exp (t * b) := by
            have hs1 : ∑ a : α, (b - w a) / (2 * b) = (Fintype.card α : ℝ) / 2 := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib, hmean, sub_zero,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [hb_pos.ne']
            have hs2 : ∑ a : α, (b + w a) / (2 * b) = (Fintype.card α : ℝ) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, hmean, add_zero,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [hb_pos.ne']
            rw [hs1, hs2]
        _ = (Fintype.card α : ℝ) * ((Real.exp (t * b) + Real.exp (-(t * b))) / 2) := by ring
    calc (1 / (Fintype.card α : ℝ)) * ∑ a : α, Real.exp (t * w a)
        ≤ (1 / (Fintype.card α : ℝ)) *
            ((Fintype.card α : ℝ) * ((Real.exp (t * b) + Real.exp (-(t * b))) / 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (Real.exp (t * b) + Real.exp (-(t * b))) / 2 := by field_simp [hcard_pos.ne']
      _ ≤ Real.exp ((t * b) ^ 2 / 2) := half_exp_add_exp_neg_le (t * b)
      _ = Real.exp (t ^ 2 * b ^ 2 / 2) := by congr 1; ring

private lemma neg_mul_log_le_two_sqrt {u : ℝ} (hu0 : 0 ≤ u) :
    -u * Real.log u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
    have hlog_eq : Real.log (1 / Real.sqrt u) = -(1 / 2) * Real.log u := by
      rw [one_div, Real.log_inv, Real.log_sqrt hu0]; ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * u)
    have h1 : 2 * u * (-(1 / 2) * Real.log u) = -u * Real.log u := by ring
    have h2 : 2 * u * (1 / Real.sqrt u - 1) = 2 * Real.sqrt u - 2 * u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
      field_simp [hsq_pos.ne']
      nlinarith
    linarith

private lemma neg_mul_log_holder {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(-x * Real.log x) - (-y * Real.log y)| ≤ 2 * Real.sqrt |x - y| := by
  suffices hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(-a * Real.log a) - (-b * Real.log b)| ≤ 2 * Real.sqrt (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord x y hx0 hxy hy1
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm (-x * Real.log x)]
      exact hord y x hy0 hyx hx1
  intro a b ha0 hab hb1
  set d : ℝ := b - a
  have hd0 : 0 ≤ d := sub_nonneg.mpr hab
  have hd1 : d ≤ 1 := by linarith
  have hupper : (-b * Real.log b) - (-a * Real.log a) ≤ 2 * Real.sqrt d := by
    have hstep : (-b * Real.log b) - (-a * Real.log a) ≤ -d * Real.log d := by
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · simp [d]
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · have : a = b := by linarith
        subst this; simp [d]
      · have hb_pos : 0 < b := by linarith
        have h1 : a * Real.log (a / b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha0 (Real.log_nonpos (by positivity) ((div_le_one hb_pos).mpr hab))
        have h2 : d * Real.log (d / b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hd0 (Real.log_nonpos (by positivity) ((div_le_one hb_pos).mpr (by linarith)))
        rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
        rw [Real.log_div hd_pos.ne' hb_pos.ne'] at h2
        have hb_eq : b = a + d := by dsimp [d]; ring
        linarith
    exact hstep.trans (neg_mul_log_le_two_sqrt hd0)
  have hlower : (-a * Real.log a) - (-b * Real.log b) ≤ 2 * Real.sqrt d := by
    let f : ℝ → ℝ := fun t => t * (1 - Real.log t)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      have h1 : Continuous (fun t : ℝ => t - t * Real.log t) :=
        continuous_id.sub Real.continuous_mul_log
      have hfeq : f = fun t => t - t * Real.log t := funext fun t => by dsimp [f]; ring
      rw [hfeq]; exact h1.continuousOn
    have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (-Real.log t) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have h1 : HasDerivAt (fun u : ℝ => 1 - Real.log u) (0 - t⁻¹) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht0)
      have hmul := (hasDerivAt_id t).mul h1
      dsimp only [id_eq] at hmul
      have heq : 1 * (1 - Real.log t) + t * (0 - t⁻¹) = -Real.log t := by
        rw [one_mul, zero_sub, mul_neg, mul_inv_cancel₀ ht0]; ring
      rw [heq] at hmul
      exact hmul
    have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hf_deriv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t ht).deriv]
      have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
      linarith
    have hfa_le_fb : f a ≤ f b := hf_mono ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab, hb1⟩ hab
    have hd_le_sqrt : d ≤ Real.sqrt d := by
      rw [Real.le_sqrt hd0 hd0]; nlinarith
    dsimp [f] at hfa_le_fb
    have hsq_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    linarith
  rw [abs_le]
  constructor <;> linarith

private noncomputable def shannonH {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ a : α, p a * Real.log (p a)

private noncomputable def dist {ι α : Type*} (I : Finset ι) (μ : ι → ℝ) (U : ι → α) (a : α) : ℝ :=
  ∑ n ∈ I, if U n = a then μ n else 0

private lemma dist_nonneg {ι α : Type*} (I : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ n ∈ I, 0 ≤ μ n) (U : ι → α) (a : α) : 0 ≤ dist I μ U a := by
  refine Finset.sum_nonneg fun n hn => ?_
  split_ifs
  · exact hμ n hn
  · exact le_rfl

private lemma sum_dist_eq_one {ι α : Type*} [Fintype α] (I : Finset ι) (μ : ι → ℝ)
    (hμ1 : ∑ n ∈ I, μ n = 1) (U : ι → α) : ∑ a : α, dist I μ U a = 1 := by
  dsimp [dist]
  rw [Finset.sum_comm]
  trans ∑ n ∈ I, μ n
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp
  · exact hμ1

private lemma dist_le_one {ι α : Type*} [Fintype α] (I : Finset ι) (μ : ι → ℝ)
    (hμ0 : ∀ n ∈ I, 0 ≤ μ n) (hμ1 : ∑ n ∈ I, μ n = 1) (U : ι → α) (a : α) :
    dist I μ U a ≤ 1 := by
  rw [← sum_dist_eq_one I μ hμ1 U]
  exact Finset.single_le_sum (fun b _ => dist_nonneg I μ hμ0 U b) (Finset.mem_univ a)

private lemma shannonH_nonneg {α : Type*} [Fintype α] (p : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : 0 ≤ shannonH p := by
  dsimp [shannonH]
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun a _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hp0 a) (Real.log_nonpos (hp0 a) (hp1 a))

private lemma gibbs_ineq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → ℝ) (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∑ y : Ω, P y = 1) (ψ : Ω → ℝ) :
    ∑ y : Ω, P y * ψ y ≤
      (Real.log (Fintype.card Ω : ℝ) - shannonH P) +
      Real.log ((1 / (Fintype.card Ω : ℝ)) * ∑ y : Ω, Real.exp (ψ y)) := by
  set Z : ℝ := ∑ y : Ω, Real.exp (ψ y)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun y _ => Real.exp_pos (ψ y)) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ y : Ω, P y * ψ y - P y * Real.log Z - P y * Real.log (P y) ≤ Real.exp (ψ y) / Z - P y := by
    intro y
    rcases eq_or_lt_of_le (hP0 y) with hy0 | hy_pos
    · rw [← hy0]; simp; positivity
    · have hq_pos : 0 < Real.exp (ψ y) / Z := div_pos (Real.exp_pos _) hZ_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hy_pos)
      rw [Real.log_div hq_pos.ne' hy_pos.ne', Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
        Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hy_pos.le
      have hrhs : P y * (Real.exp (ψ y) / Z / P y - 1) = Real.exp (ψ y) / Z - P y := by
        field_simp [hy_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, hP1, div_self hZ_pos.ne', sub_self] at hsum
  have hlogZ : Real.log Z = Real.log (Fintype.card Ω : ℝ) +
      Real.log ((1 / (Fintype.card Ω : ℝ)) * Z) := by
    rw [← Real.log_mul hcard_pos.ne' (by positivity)]
    congr 1; field_simp [hcard_pos.ne']
  dsimp [shannonH]
  linarith

private lemma shannonH_le_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → ℝ) (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∑ y : Ω, P y = 1) :
    shannonH P ≤ Real.log (Fintype.card Ω : ℝ) := by
  have h := gibbs_ineq P hP0 hP1 (fun _ => 0)
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hone : (1 / (Fintype.card Ω : ℝ)) * ∑ _y : Ω, Real.exp 0 = 1 := by
    simp [hcard_pos.ne']
  rw [hone, Real.log_one, add_zero] at h
  simp only [mul_zero, Finset.sum_const_zero] at h
  linarith

private lemma shannonH_equiv {ι α β : Type*} [Fintype α] [Fintype β]
    (I : Finset ι) (μ : ι → ℝ) (U : ι → α) (e : α ≃ β) :
    shannonH (dist I μ (e ∘ U)) = shannonH (dist I μ U) := by
  dsimp [shannonH]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  have hdist : dist I μ (e ∘ U) b = dist I μ U (e.symm b) := by
    dsimp [dist]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [← Equiv.eq_symm_apply]
  rw [hdist]

private lemma shannonH_subadd_dist {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP0 : ∀ ab, 0 ≤ P ab) (hP1 : ∑ ab : α × β, P ab = 1) :
    shannonH P ≤ shannonH (fun a => ∑ b : β, P (a, b)) + shannonH (fun b => ∑ a : α, P (a, b)) := by
  let P1 : α → ℝ := fun a => ∑ b : β, P (a, b)
  let P2 : β → ℝ := fun b => ∑ a : α, P (a, b)
  have hP1_nn : ∀ a, 0 ≤ P1 a := fun a => Finset.sum_nonneg fun b _ => hP0 (a, b)
  have hP2_nn : ∀ b, 0 ≤ P2 b := fun b => Finset.sum_nonneg fun a _ => hP0 (a, b)
  have hpt : ∀ ab : α × β,
      P ab * Real.log (P1 ab.1) + P ab * Real.log (P2 ab.2) - P ab * Real.log (P ab) ≤
        P1 ab.1 * P2 ab.2 - P ab := by
    intro ⟨a, b⟩
    rcases eq_or_lt_of_le (hP0 (a, b)) with h0 | hpos
    · rw [← h0]; simp; exact mul_nonneg (hP1_nn a) (hP2_nn b)
    · have h1_pos : 0 < P1 a := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun b' _ => hP0 (a, b')) (Finset.mem_univ b))
      have h2_pos : 0 < P2 b := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun a' _ => hP0 (a', b)) (Finset.mem_univ a))
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1_pos h2_pos) hpos)
      rw [Real.log_div (mul_pos h1_pos h2_pos).ne' hpos.ne', Real.log_mul h1_pos.ne' h2_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : P (a, b) * (P1 a * P2 b / P (a, b) - 1) = P1 a * P2 b - P (a, b) := by
        field_simp [hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun ab (_ : ab ∈ Finset.univ) => hpt ab
  have hprod_sum : ∑ ab : α × β, P1 ab.1 * P2 ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hs1 : ∑ a : α, P1 a = 1 := by rw [← Fintype.sum_prod_type]; exact hP1
    have hs2 : ∑ b : β, P2 b = 1 := by
      dsimp [P2]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hP1
    rw [hs1, hs2, one_mul]
  have hmarg1 : ∑ ab : α × β, P ab * Real.log (P1 ab.1) = ∑ a : α, P1 a * Real.log (P1 a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
  have hmarg2 : ∑ ab : α × β, P ab * Real.log (P2 ab.2) = ∑ b : β, P2 b * Real.log (P2 b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmarg1, hmarg2,
    Finset.sum_sub_distrib, hprod_sum, hP1, sub_self] at hsum
  dsimp [shannonH]
  linarith

private lemma dist_prod_marg_fst {ι α β : Type*} [Fintype β]
    (I : Finset ι) (μ : ι → ℝ) (U : ι → α) (V : ι → β) (a : α) :
    ∑ b : β, dist I μ (fun n => (U n, V n)) (a, b) = dist I μ U a := by
  dsimp [dist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : U n = a
  · simp [h]
  · simp [h]

private lemma dist_prod_marg_snd {ι α β : Type*} [Fintype α]
    (I : Finset ι) (μ : ι → ℝ) (U : ι → α) (V : ι → β) (b : β) :
    ∑ a : α, dist I μ (fun n => (U n, V n)) (a, b) = dist I μ V b := by
  dsimp [dist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : V n = b
  · simp [h]
  · simp [h]

private lemma shannonH_cond_formula {ι α β : Type*} [Fintype α] [Fintype β]
    (I : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ n ∈ I, 0 ≤ μ n) (U : ι → α) (V : ι → β) :
    shannonH (dist I μ (fun n => (U n, V n))) - shannonH (dist I μ U) =
      ∑ a ∈ Finset.univ.filter (fun a : α => 0 < dist I μ U a),
        dist I μ U a * shannonH (fun b : β => dist I μ (fun n => (U n, V n)) (a, b) / dist I μ U a) := by
  let P := dist I μ (fun n => (U n, V n))
  let PU := dist I μ U
  have hterm : ∀ a : α,
      (- ∑ b : β, P (a, b) * Real.log (P (a, b))) - (- (PU a * Real.log (PU a))) =
        if 0 < PU a then PU a * shannonH (fun b : β => P (a, b) / PU a) else 0 := by
    intro a
    have hmarg : ∑ b : β, P (a, b) = PU a := dist_prod_marg_fst I μ U V a
    have hP0 : ∀ b, 0 ≤ P (a, b) := fun b => dist_nonneg I μ hμ0 _ _
    have hPU0 : 0 ≤ PU a := dist_nonneg I μ hμ0 _ _
    split_ifs with ha
    · dsimp [shannonH]
      rw [mul_neg, Finset.mul_sum]
      have hinner : ∀ b : β,
          PU a * (P (a, b) / PU a * Real.log (P (a, b) / PU a)) =
            P (a, b) * Real.log (P (a, b)) - P (a, b) * Real.log (PU a) := by
        intro b
        rcases eq_or_lt_of_le (hP0 b) with hb0 | hb_pos
        · rw [← hb0]; simp
        · rw [Real.log_div hb_pos.ne' ha.ne']
          field_simp [ha.ne']
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hmarg]
      ring
    · have hPUeq : PU a = 0 := le_antisymm (not_lt.mp ha) hPU0
      have hPeq : ∀ b : β, P (a, b) = 0 := fun b => by
        have hle : P (a, b) ≤ ∑ b' : β, P (a, b') :=
          Finset.single_le_sum (fun b' _ => hP0 b') (Finset.mem_univ b)
        linarith [hP0 b]
      simp [hPUeq, hPeq]
  rw [Finset.sum_filter]
  dsimp [shannonH]
  rw [Fintype.sum_prod_type]
  calc (- ∑ a : α, ∑ b : β, P (a, b) * Real.log (P (a, b))) - (- ∑ a : α, PU a * Real.log (PU a))
      = ∑ a : α, ((- ∑ b : β, P (a, b) * Real.log (P (a, b))) - (- (PU a * Real.log (PU a)))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    _ = ∑ a : α, if 0 < PU a then PU a * shannonH (fun b : β => P (a, b) / PU a) else 0 :=
        Finset.sum_congr rfl fun a _ => hterm a

private lemma shannonH_mono {ι α β : Type*} [Fintype α] [Fintype β]
    (I : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ n ∈ I, 0 ≤ μ n) (U : ι → α) (V : ι → β) :
    shannonH (dist I μ U) ≤ shannonH (dist I μ (fun n => (U n, V n))) := by
  have h := shannonH_cond_formula I μ hμ0 U V
  have hnn : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a : α => 0 < dist I μ U a),
      dist I μ U a * shannonH (fun b : β => dist I μ (fun n => (U n, V n)) (a, b) / dist I μ U a) := by
    refine Finset.sum_nonneg fun a ha => ?_
    have ha_pos : 0 < dist I μ U a := (Finset.mem_filter.mp ha).2
    refine mul_nonneg ha_pos.le (shannonH_nonneg _ ?_ ?_)
    · intro b; exact div_nonneg (dist_nonneg I μ hμ0 _ _) ha_pos.le
    · intro b
      rw [div_le_one ha_pos, ← dist_prod_marg_fst I μ U V a]
      exact Finset.single_le_sum (fun b' _ => dist_nonneg I μ hμ0 _ _) (Finset.mem_univ b)
  linarith

private lemma shannonH_cond_subadd {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (I : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ n ∈ I, 0 ≤ μ n)
    (U : ι → α) (V : ι → β) (W : ι → γ) :
    shannonH (dist I μ (fun n => (W n, (U n, V n)))) - shannonH (dist I μ W) ≤
      (shannonH (dist I μ (fun n => (W n, U n))) - shannonH (dist I μ W)) +
      (shannonH (dist I μ (fun n => (W n, V n))) - shannonH (dist I μ W)) := by
  rw [shannonH_cond_formula I μ hμ0 W (fun n => (U n, V n)),
      shannonH_cond_formula I μ hμ0 W U,
      shannonH_cond_formula I μ hμ0 W V,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw_pos : 0 < dist I μ W w := (Finset.mem_filter.mp hw).2
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
  let Q : α × β → ℝ := fun ab => dist I μ (fun n => (W n, (U n, V n))) (w, ab) / dist I μ W w
  have hQ0 : ∀ ab, 0 ≤ Q ab := fun ab => div_nonneg (dist_nonneg I μ hμ0 _ _) hw_pos.le
  have hQ1 : ∑ ab : α × β, Q ab = 1 := by
    dsimp [Q]
    rw [← Finset.sum_div, dist_prod_marg_fst I μ W (fun n => (U n, V n)) w, div_self hw_pos.ne']
  have hsub := shannonH_subadd_dist Q hQ0 hQ1
  have hm1 : (fun a : α => ∑ b : β, Q (a, b)) =
      (fun a : α => dist I μ (fun n => (W n, U n)) (w, a) / dist I μ W w) := by
    funext a
    dsimp [Q]
    rw [← Finset.sum_div]
    congr 1
    dsimp [dist]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : W n = w ∧ U n = a
    · simp [h.1, h.2]
    · have h1 : ¬ ((W n, U n) = (w, a)) := fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      rw [if_neg h1]
      refine Finset.sum_eq_zero fun b _ => if_neg fun he => h ⟨congrArg Prod.fst he, congrArg (fun p => p.2.1) he⟩
  have hm2 : (fun b : β => ∑ a : α, Q (a, b)) =
      (fun b : β => dist I μ (fun n => (W n, V n)) (w, b) / dist I μ W w) := by
    funext b
    dsimp [Q]
    rw [← Finset.sum_div]
    congr 1
    dsimp [dist]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : W n = w ∧ V n = b
    · simp [h.1, h.2]
    · have h1 : ¬ ((W n, V n) = (w, b)) := fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      rw [if_neg h1]
      refine Finset.sum_eq_zero fun a _ => if_neg fun he => h ⟨congrArg Prod.fst he, congrArg (fun p => p.2.2) he⟩
  rw [hm1, hm2] at hsub
  exact hsub

private lemma shannonH_cond_fin_subadd {ι α γ : Type*} [Fintype α] [Fintype γ]
    (I : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ n ∈ I, 0 ≤ μ n) (W : ι → γ) :
    ∀ (k : ℕ) (B : Fin k → ι → α),
      shannonH (dist I μ (fun n => (W n, fun m : Fin k => B m n))) - shannonH (dist I μ W) ≤
        ∑ m : Fin k, (shannonH (dist I μ (fun n => (W n, B m n))) - shannonH (dist I μ W)) := by
  intro k
  induction k with
  | zero =>
    intro B
    have heq : shannonH (dist I μ (fun n => (W n, fun m : Fin 0 => B m n))) = shannonH (dist I μ W) := by
      let e : γ ≃ γ × (Fin 0 → α) :=
        { toFun := fun w => (w, Fin.elim0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨w, f⟩ => Prod.ext rfl (funext fun i => i.elim0) }
      have hcomp : (fun n => (W n, fun m : Fin 0 => B m n)) = e ∘ W := by
        funext n; exact Prod.ext rfl (funext fun i => i.elim0)
      rw [hcomp, shannonH_equiv]
    simp [heq]
  | succ k ih =>
    intro B
    let e : γ × (α × (Fin k → α)) ≃ γ × (Fin (k + 1) → α) :=
      Equiv.prodCongr (Equiv.refl γ) (Fin.snocEquiv (fun _ => α))
    have hcomp : (fun n => (W n, fun m : Fin (k + 1) => B m n)) =
        e ∘ (fun n => (W n, (B (Fin.last k) n, fun m : Fin k => B m.castSucc n))) := by
      funext n
      refine Prod.ext rfl (funext fun i => ?_)
      refine Fin.lastCases ?_ ?_ i
      · simp [e]
      · intro j; simp [e]
    rw [hcomp, shannonH_equiv]
    have hstep := shannonH_cond_subadd I μ hμ0
      (fun n => B (Fin.last k) n)
      (fun n => (fun m : Fin k => B m.castSucc n)) W
    have hih := ih (fun m => B m.castSucc)
    rw [Fin.sum_univ_castSucc]
    linarith

private lemma shannonH_diff_le {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    {Δ : ℝ} (hΔ : ∀ a, |p a - q a| ≤ Δ) :
    |shannonH p - shannonH q| ≤ (Fintype.card α : ℝ) * (2 * Real.sqrt Δ) := by
  dsimp [shannonH]
  have hrew : (- ∑ a : α, p a * Real.log (p a)) - (- ∑ a : α, q a * Real.log (q a)) =
      ∑ a : α, ((-p a * Real.log (p a)) - (-q a * Real.log (q a))) := by
    rw [Finset.sum_sub_distrib]
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hrew]
  calc |∑ a : α, ((-p a * Real.log (p a)) - (-q a * Real.log (q a)))|
      ≤ ∑ a : α, |(-p a * Real.log (p a)) - (-q a * Real.log (q a))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, (2 * Real.sqrt Δ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact (neg_mul_log_holder (hp0 a) (hp1 a) (hq0 a) (hq1 a)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hΔ a)) (by norm_num))
    _ = (Fintype.card α : ℝ) * (2 * Real.sqrt Δ) := by simp


/- ### Logarithmic averages and residue classes -/

private def logWindow (X : ℕ) : Finset ℕ := Finset.Icc 1 X

private noncomputable def logWeightSum (X : ℕ) : ℝ :=
  ∑ n ∈ logWindow X, (1 : ℝ) / (n : ℝ)

private lemma logWeightSum_ge_one {X : ℕ} (hX : 100 ≤ X) : 1 ≤ logWeightSum X := by
  calc
    1 = ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) := by simp
    _ ≤ logWeightSum X := sum_le_sum_of_subset_of_nonneg
      (by simp [logWindow, show 1 ≤ X by omega]) (fun _ _ _ => by positivity)

private noncomputable def logProb (X : ℕ) (n : ℕ) : ℝ :=
  (1 / logWeightSum X) * (1 / (n : ℝ))

private lemma weighted_shift {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℕ} (hX : 1 ≤ X) (s : ℕ) (f : ℕ → E) {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ‖(∑ n ∈ logWindow X, (1 / (n : ℝ)) • f (n + s)) -
      (∑ n ∈ logWindow X, (1 / (n : ℝ)) • f n)‖ ≤ 3 * s * C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  have interval : logWindow X = Ico 1 (X + 1) := by
    ext n
    simp only [logWindow, mem_Icc, mem_Ico]
    omega
  rw [interval]
  have step (g : ℕ → E) (hg : ∀ n, ‖g n‖ ≤ C) :
      ‖(∑ n ∈ Ico 1 (X + 1), (1 / (n : ℝ)) • g (n + 1)) -
        (∑ n ∈ Ico 1 (X + 1), (1 / (n : ℝ)) • g n)‖ ≤ 3 * C := by
    let w : ℕ → ℝ := fun n => 1 / (n : ℝ)
    let G : ℕ → E := fun n => w n • g n
    have hshift : (∑ n ∈ Ico 1 (X + 1), G (n + 1)) = ∑ n ∈ Ico 2 (X + 2), G n :=
      sum_Ico_add' G 1 (X + 1) 1
    have hdiff : (∑ n ∈ Ico 1 (X + 1), G (n + 1)) - (∑ n ∈ Ico 1 (X + 1), G n)
        = G (X + 1) - G 1 := by
      rw [hshift, sum_Ico_succ_top (show 2 ≤ X + 1 by omega),
        sum_eq_sum_Ico_succ_bot (show 1 < X + 1 by omega)]
      abel
    have hw (n : ℕ) (hn : 1 ≤ n) : w (n + 1) ≤ w n :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega)) (by norm_num)
    have hmiddle :
        ‖(∑ n ∈ Ico 1 (X + 1), w n • g (n + 1)) -
          (∑ n ∈ Ico 1 (X + 1), G (n + 1))‖ ≤ C := by
      rw [← sum_sub_distrib]
      simp only [G, ← sub_smul]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ n ∈ Ico 1 (X + 1), (w n - w (n + 1)) * C := by
          refine sum_le_sum fun n hn => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw n (mem_Ico.mp hn).1))]
          exact mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr (hw n (mem_Ico.mp hn).1))
        _ = (w 1 - w (X + 1)) * C := by
          rw [← sum_mul]
          have htel := sum_Ico_sub w (show 1 ≤ X + 1 by omega)
          rw [sum_sub_distrib] at htel ⊢
          congr 1
          linarith
        _ ≤ C := by
          have h : 0 ≤ w (X + 1) := by dsimp [w]; positivity
          simpa [w] using mul_le_mul_of_nonneg_right (show w 1 - w (X + 1) ≤ 1 by
            simp only [w, Nat.cast_one, div_one] at h ⊢
            linarith) hc
    have hG (n : ℕ) (hn : 1 ≤ n) : ‖G n‖ ≤ C := by
      have hw0 : 0 ≤ w n := by dsimp [w]; positivity
      have hwn : w n ≤ 1 := by
        exact (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast hn)
      rw [show G n = w n • g n by rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
      exact (mul_le_mul_of_nonneg_left (hg n) hw0).trans (mul_le_of_le_one_left hc hwn)
    have ht := norm_sub_le (G (X + 1)) (G 1)
    have heq : (∑ n ∈ Ico 1 (X + 1), w n • g (n + 1)) - (∑ n ∈ Ico 1 (X + 1), G n) =
        ((∑ n ∈ Ico 1 (X + 1), w n • g (n + 1)) - (∑ n ∈ Ico 1 (X + 1), G (n + 1))) +
        ((∑ n ∈ Ico 1 (X + 1), G (n + 1)) - (∑ n ∈ Ico 1 (X + 1), G n)) := by abel
    change ‖(∑ n ∈ Ico 1 (X + 1), w n • g (n + 1)) - (∑ n ∈ Ico 1 (X + 1), G n)‖ ≤ _
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [hdiff]
    linarith [hG (X + 1) (by omega), hG 1 le_rfl]
  induction s with
  | zero => simp
  | succ s ih =>
    let A (t : ℕ) := ∑ n ∈ Ico 1 (X + 1), (1 / (n : ℝ)) • f (n + t)
    change ‖A (s + 1) - A 0‖ ≤ _
    change ‖A s - A 0‖ ≤ _ at ih
    have hs : ‖A (s + 1) - A s‖ ≤ 3 * C := by
      simpa only [A, Nat.add_right_comm, Nat.add_assoc] using
        step (fun n => f (n + s)) (fun n => hf (n + s))
    rw [show A (s + 1) - A 0 = (A (s + 1) - A s) + (A s - A 0) by abel]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

private lemma exists_crt_shift (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (r : ℕ → ℕ) :
    ∃ s : ℕ, s < ∏ p ∈ S, p ∧ ∀ p ∈ S, (s : ZMod p) = (r p : ZMod p) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
  | @insert p S hpS ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨s₀, hs₀_lt, hs₀_mod⟩ := ih hS_prime
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hpS (heq ▸ hq)
      exact (Nat.coprime_primes hp_prime (hS_prime q hq)).mpr hne
    let cr := Nat.chineseRemainder hcop (r p) s₀
    have hprod_pos : 0 < p * ∏ q ∈ S, q :=
      Nat.mul_pos hp_prime.pos (Finset.prod_pos fun q hq => (hS_prime q hq).pos)
    refine ⟨cr.1 % (p * ∏ q ∈ S, q), ?_, ?_⟩
    · rw [Finset.prod_insert hpS]
      exact Nat.mod_lt _ hprod_pos
    · intro q hq
      rcases Finset.mem_insert.mp hq with hqp | hqS
      · subst hqp
        have h1 : cr.1 % (q * ∏ q' ∈ S, q') ≡ cr.1 [MOD q] :=
          (Nat.mod_modEq cr.1 (q * ∏ q' ∈ S, q')).of_dvd (dvd_mul_right q _)
        have h2 : cr.1 ≡ r q [MOD q] := cr.2.1
        exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h1.trans h2)
      · have hq_dvd : q ∣ ∏ q' ∈ S, q' := Finset.dvd_prod_of_mem _ hqS
        have h1 : cr.1 % (p * ∏ q' ∈ S, q') ≡ cr.1 [MOD q] :=
          (Nat.mod_modEq cr.1 (p * ∏ q' ∈ S, q')).of_dvd (dvd_mul_of_dvd_right hq_dvd p)
        have h2 : cr.1 ≡ s₀ [MOD q] := cr.2.2.of_dvd hq_dvd
        have h3 : ((cr.1 % (p * ∏ q' ∈ S, q') : ℕ) : ZMod q) = (s₀ : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h1.trans h2)
        rw [h3, hs₀_mod q hqS]

private lemma logProb_nonneg {X : ℕ} (hX : 100 ≤ X) (n : ℕ) : 0 ≤ logProb X n := by
  have hL : 0 < logWeightSum X := lt_of_lt_of_le zero_lt_one (logWeightSum_ge_one hX)
  dsimp [logProb]
  positivity

private lemma sum_logProb_eq_one {X : ℕ} (hX : 100 ≤ X) :
    ∑ n ∈ logWindow X, logProb X n = 1 := by
  have hL : 0 < logWeightSum X := lt_of_lt_of_le zero_lt_one (logWeightSum_ge_one hX)
  dsimp [logProb]
  rw [← Finset.mul_sum]
  change (1 / logWeightSum X) * logWeightSum X = 1
  field_simp [hL.ne']

private lemma dist_shift_abs_le {α : Type*} {X s : ℕ} (hX : 100 ≤ X)
    (W : ℕ → α) (a : α) :
    |dist (logWindow X) (logProb X) (fun n => W (n + s)) a -
      dist (logWindow X) (logProb X) W a| ≤ 3 * (s : ℝ) / logWeightSum X := by
  let ind : ℕ → ℝ := fun n => if W n = a then 1 else 0
  have hind : ∀ n, ‖ind n‖ ≤ 1 := fun n => by dsimp [ind]; split_ifs <;> norm_num
  have hsum (s : ℕ) : dist (logWindow X) (logProb X) (fun n => W (n + s)) a =
      (1 / logWeightSum X) * ∑ n ∈ logWindow X, (1 / (n : ℝ)) • ind (n + s) := by
    dsimp [dist, logProb, ind]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have h0 := hsum 0
  simp only [Nat.add_zero] at h0
  have hL : 0 < logWeightSum X := lt_of_lt_of_le zero_lt_one (logWeightSum_ge_one hX)
  rw [hsum s, h0, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
  have hsh := weighted_shift (by omega : 1 ≤ X) s ind hind
  rw [Real.norm_eq_abs] at hsh
  rw [mul_comm, ← div_eq_mul_one_div, div_le_div_iff_of_pos_right hL]
  linarith

private lemma shannonH_shift_abs_le {α : Type*} [Fintype α] {X s : ℕ}
    (hX : 100 ≤ X) (W : ℕ → α) :
    |shannonH (dist (logWindow X) (logProb X) (fun n => W (n + s))) -
      shannonH (dist (logWindow X) (logProb X) W)| ≤
    (Fintype.card α : ℝ) * (2 * Real.sqrt (3 * (s : ℝ) / logWeightSum X)) := by
  refine shannonH_diff_le _ _
    (fun a => dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ a)
    (fun a => dist_le_one _ _ (fun n _ => logProb_nonneg hX n) (sum_logProb_eq_one hX) _ a)
    (fun a => dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ a)
    (fun a => dist_le_one _ _ (fun n _ => logProb_nonneg hX n) (sum_logProb_eq_one hX) _ a)
    (fun a => dist_shift_abs_le hX W a)

private lemma shannonH_Y_near_uniform {X : ℕ} (S : Finset ℕ)
    (hX : 100 ≤ X) (hS : ∀ p ∈ S, p.Prime)
    [∀ p : S, NeZero p.1] :
    |shannonH (dist (logWindow X) (logProb X) (fun n (p : S) => (n : ZMod p.1))) -
      Real.log ((∏ p ∈ S, p : ℕ) : ℝ)| ≤
      ((∏ p ∈ S, p : ℕ) : ℝ) * (2 * Real.sqrt (3 * ((∏ p ∈ S, p : ℕ) : ℝ) / logWeightSum X)) := by
  have hL : 0 ≤ logWeightSum X := zero_le_one.trans (logWeightSum_ge_one hX)
  set Ω := ∀ p : S, ZMod p.1
  let Y : ℕ → Ω := fun n p => (n : ZMod p.1)
  change |shannonH (dist (logWindow X) (logProb X) Y) - Real.log ((∏ p ∈ S, p : ℕ) : ℝ)| ≤ _
  have hcardΩ : Fintype.card Ω = ∏ p ∈ S, p := by
    dsimp [Ω]
    rw [Fintype.card_pi]
    calc ∏ p : S, Fintype.card (ZMod p.1)
        = ∏ p : S, p.1 := Finset.prod_congr rfl fun p _ => ZMod.card p.1
      _ = ∏ p ∈ S, p := Finset.prod_coe_sort S (fun p => p)
  have hQ_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hcardΩ]; exact_mod_cast hQ_pos
  have hpair : ∀ y y' : Ω,
      |dist (logWindow X) (logProb X) Y y - dist (logWindow X) (logProb X) Y y'| ≤
        3 * ((∏ p ∈ S, p : ℕ) : ℝ) / logWeightSum X := by
    intro y y'
    let r : ℕ → ℕ := fun q => if hq : q ∈ S then (y' ⟨q, hq⟩ - y ⟨q, hq⟩).val else 0
    obtain ⟨s, hs_lt, hs_mod⟩ := exists_crt_shift S hS r
    have hshift_eq : dist (logWindow X) (logProb X) Y y =
        dist (logWindow X) (logProb X) (fun n => Y (n + s)) y' := by
      dsimp [dist]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hiff : Y n = y ↔ Y (n + s) = y' := by
        constructor <;> intro heq <;> funext p
        · have hs_p : (s : ZMod p.1) = y' p - y p := by
            have h1 := hs_mod p.1 p.2
            dsimp [r] at h1
            rw [dif_pos p.2, ZMod.natCast_zmod_val] at h1
            exact h1
          have hnp : Y n p = y p := congrFun heq p
          dsimp [Y] at hnp ⊢
          rw [Nat.cast_add, hnp, hs_p, add_sub_cancel]
        · have hs_p : (s : ZMod p.1) = y' p - y p := by
            have h1 := hs_mod p.1 p.2
            dsimp [r] at h1
            rw [dif_pos p.2, ZMod.natCast_zmod_val] at h1
            exact h1
          have hnp : Y (n + s) p = y' p := congrFun heq p
          dsimp [Y] at hnp ⊢
          rw [Nat.cast_add, hs_p] at hnp
          exact add_right_cancel (hnp.trans (add_sub_cancel (y p) (y' p)).symm)
      by_cases h : Y n = y
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [hshift_eq]
    have hbd := dist_shift_abs_le (s := s) hX Y y'
    refine hbd.trans ?_
    gcongr
  let unif : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)
  have hunif_H : shannonH unif = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    dsimp [shannonH, unif]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, Real.log_inv]
    rw [hcardΩ]
    have hQ_r : ((∏ p ∈ S, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    field_simp [hQ_r]
  have hdiff_unif : ∀ y : Ω,
      |dist (logWindow X) (logProb X) Y y - unif y| ≤
        3 * ((∏ p ∈ S, p : ℕ) : ℝ) / logWeightSum X := by
    intro y
    have hsum1 : ∑ y' : Ω, dist (logWindow X) (logProb X) Y y' = 1 :=
      sum_dist_eq_one _ _ (sum_logProb_eq_one hX) Y
    have hrew : dist (logWindow X) (logProb X) Y y - unif y =
        (1 / (Fintype.card Ω : ℝ)) *
          ∑ y' : Ω, (dist (logWindow X) (logProb X) Y y - dist (logWindow X) (logProb X) Y y') := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum1]
      dsimp [unif]
      field_simp [hcardΩ_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hcardΩ_pos)]
    calc (1 / (Fintype.card Ω : ℝ)) *
          |∑ y' : Ω, (dist (logWindow X) (logProb X) Y y - dist (logWindow X) (logProb X) Y y')|
        ≤ (1 / (Fintype.card Ω : ℝ)) *
          ∑ y' : Ω, |dist (logWindow X) (logProb X) Y y - dist (logWindow X) (logProb X) Y y'| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (Fintype.card Ω : ℝ)) *
          ∑ _y' : Ω, (3 * ((∏ p ∈ S, p : ℕ) : ℝ) / logWeightSum X) := by
          gcongr with y' _; exact hpair y y'
      _ = 3 * ((∏ p ∈ S, p : ℕ) : ℝ) / logWeightSum X := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcardΩ_pos.ne']
  rw [← hunif_H]
  have hsh := shannonH_diff_le (dist (logWindow X) (logProb X) Y) unif
    (fun y => dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ y)
    (fun y => dist_le_one _ _ (fun n _ => logProb_nonneg hX n) (sum_logProb_eq_one hX) _ y)
    (fun _ => by dsimp [unif]; positivity)
    (fun _ => by
      dsimp [unif]; rw [div_le_one hcardΩ_pos]
      rw [hcardΩ]; exact_mod_cast hQ_pos)
    hdiff_unif
  simpa only [hcardΩ] using hsh

/- ### Concentration and entropy decrement on a block -/

private noncomputable def evalBlock {H : ℕ} {Alph : Type*} (val : Alph → ℂ)
    (x : Fin H → Alph) (k : ℕ) : ℂ :=
  if hk : 1 ≤ k ∧ k ≤ H then val (x ⟨k - 1, by omega⟩) else 0

private def blockOf (H : ℕ) {Alph : Type*} (f : ℕ → Alph) (n : ℕ) : Fin H → Alph :=
  fun j => f (n + j.val + 1)

private lemma evalBlock_blockOf {H : ℕ} {Alph : Type*} (val : Alph → ℂ) (f : ℕ → Alph)
    (n k : ℕ) (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    evalBlock val (blockOf H f n) k = val (f (n + k)) := by
  dsimp [evalBlock, blockOf]
  rw [if_pos ⟨hk1, hkH⟩]
  have heq : n + (k - 1) + 1 = n + k := by omega
  rw [heq]

private lemma evalBlock_norm_le {H : ℕ} {Alph : Type*} (val : Alph → ℂ)
    (hval : ∀ s : Alph, ‖val s‖ ≤ 2) (x : Fin H → Alph) (k : ℕ) :
    ‖evalBlock val x k‖ ≤ 2 := by
  dsimp [evalBlock]
  split_ifs
  · exact hval _
  · simp

private noncomputable def F_prime (h H : ℕ) {Alph : Type*} (val : Alph → ℂ)
    (x : Fin H → Alph) (p : ℕ) (a : ZMod p) : ℂ :=
  ∑ j ∈ Finset.Icc 1 H,
    if j ≤ H / 2 ∧ j + p * h ≤ H then
      ((if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
        evalBlock val x j * star (evalBlock val x (j + p * h))
    else 0

private lemma F_prime_eq_on_block (h H : ℕ) {Alph : Type*} (val : Alph → ℂ) (f : ℕ → Alph)
    (n p : ℕ) :
    F_prime h H val (blockOf H f n) p (n : ZMod p) =
      ∑ j ∈ Finset.Icc 1 H,
        if j ≤ H / 2 ∧ j + p * h ≤ H then
          ((if p ∣ n + j then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
            val (f (n + j)) * star (val (f (n + j + p * h)))
        else 0 := by
  dsimp [F_prime]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjI := Finset.mem_Icc.mp hj
  by_cases hjp : j ≤ H / 2 ∧ j + p * h ≤ H
  · rw [if_pos hjp, if_pos hjp]
    have h1 := evalBlock_blockOf val f n j hjI.1 hjI.2
    have h2 := evalBlock_blockOf val f n (j + p * h) (by omega) hjp.2
    rw [h1, h2, Nat.add_assoc]
    have hdvd_iff : (n : ZMod p) + (j : ZMod p) = 0 ↔ p ∣ n + j := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    by_cases hd : p ∣ n + j
    · rw [if_pos (hdvd_iff.mpr hd), if_pos hd]
    · rw [if_neg (fun h' => hd (hdvd_iff.mp h')), if_neg hd]
  · rw [if_neg hjp, if_neg hjp]

private lemma F_prime_sum_eq_zero (h H : ℕ) {Alph : Type*} (val : Alph → ℂ)
    (x : Fin H → Alph) (p : ℕ) [NeZero p] :
    ∑ a : ZMod p, F_prime h H val x p a = 0 := by
  dsimp [F_prime]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjp : j ≤ H / 2 ∧ j + p * h ≤ H
  · simp_rw [if_pos hjp]
    trans (∑ a : ZMod p, ((if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) - 1 / (p : ℂ))) *
        (evalBlock val x j * (starRingEnd ℂ) (evalBlock val x (j + p * h)))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    · have hinner : ∑ a : ZMod p, ((if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) - 1 / (p : ℂ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have h1 : ∑ a : ZMod p, (if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single (-(j : ZMod p))]
          · simp
          · intro a _ hne
            rw [if_neg]
            intro heq
            exact hne (eq_neg_of_add_eq_zero_left heq)
          · intro h; exact absurd (Finset.mem_univ _) h
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
        rw [h1]
        field_simp [hp_ne]
        ring
      rw [hinner, zero_mul]
  · simp_rw [if_neg hjp]; simp

private lemma card_dvd_Icc_le (m H p : ℕ) (hp : 1 ≤ p) :
    ((Finset.Icc 1 H).filter (fun j => p ∣ m + j)).card ≤ H / p + 1 := by
  let S := (Finset.Icc 1 H).filter (fun j => p ∣ m + j)
  have hinj : S.card ≤ (Finset.Icc (m / p + 1) ((m + H) / p)).card := by
    refine Finset.card_le_card_of_injOn (fun j => (m + j) / p) ?_ ?_
    · intro j hj
      have hj1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hdvd := (Finset.mem_filter.mp hj).2
      have hmul := Nat.mul_div_cancel' hdvd
      rw [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · by_contra hlt
        push Not at hlt
        have hle : (m + j) / p ≤ m / p := by omega
        have h1 : p * ((m + j) / p) ≤ p * (m / p) := Nat.mul_le_mul_left p hle
        have h2 : p * (m / p) ≤ m := Nat.mul_div_le m p
        omega
      · exact Nat.div_le_div_right (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hj₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hj₂).2
      dsimp only at hEq
      rw [hEq] at h1
      omega
  have hcard : (Finset.Icc (m / p + 1) ((m + H) / p)).card = (m + H) / p - m / p := by
    rw [Nat.card_Icc]; omega
  have hdiv_add : (m + H) / p ≤ m / p + H / p + 1 := by
    have h1 := Nat.div_add_mod m p
    have h2 := Nat.div_add_mod H p
    have h3 := Nat.mod_lt m (by omega : 0 < p)
    have h4 := Nat.mod_lt H (by omega : 0 < p)
    have h5 : m + H < p * (m / p + H / p + 2) := by nlinarith
    have h6 : (m + H) / p < m / p + H / p + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    omega
  have hmono : m / p ≤ (m + H) / p := Nat.div_le_div_right (Nat.le_add_right m H)
  change S.card ≤ H / p + 1
  omega

private lemma sum_abs_dvd_sub_inv_le (m H p : ℕ) (hp : 1 ≤ p) (hpH : p ≤ H) :
    ∑ j ∈ Finset.Icc 1 H, ‖(if p ∣ m + j then (1 : ℂ) else 0) - 1 / (p : ℂ)‖ ≤
      3 * (H : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  calc ∑ j ∈ Finset.Icc 1 H, ‖(if p ∣ m + j then (1 : ℂ) else 0) - 1 / (p : ℂ)‖
      ≤ ∑ j ∈ Finset.Icc 1 H, ((if p ∣ m + j then (1 : ℝ) else 0) + 1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have htri := norm_sub_le (if p ∣ m + j then (1 : ℂ) else 0) (1 / (p : ℂ))
        have h1 : ‖if p ∣ m + j then (1 : ℂ) else 0‖ = if p ∣ m + j then (1 : ℝ) else 0 := by
          split_ifs <;> simp
        have h2 : ‖(1 : ℂ) / (p : ℂ)‖ = 1 / (p : ℝ) := by simp
        linarith
    _ = (((Finset.Icc 1 H).filter (fun j => p ∣ m + j)).card : ℝ) + (H : ℝ) / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [Nat.card_Icc, div_eq_mul_inv]
    _ ≤ ((H / p + 1 : ℕ) : ℝ) + (H : ℝ) / (p : ℝ) := by
        gcongr; exact_mod_cast card_dvd_Icc_le m H p hp
    _ ≤ 2 * (H : ℝ) / (p : ℝ) + (H : ℝ) / (p : ℝ) := by
        have hdiv : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          exact_mod_cast Nat.div_mul_le_self H p
        have h1le : (1 : ℝ) ≤ (H : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (by exact_mod_cast hpH)
        have h2eq : 2 * (H : ℝ) / (p : ℝ) = (H : ℝ) / (p : ℝ) + (H : ℝ) / (p : ℝ) := by ring
        push_cast; linarith
    _ = 3 * (H : ℝ) / (p : ℝ) := by ring

private lemma F_prime_norm_le (h H : ℕ) {Alph : Type*} (val : Alph → ℂ)
    (hval : ∀ s : Alph, ‖val s‖ ≤ 2) (x : Fin H → Alph)
    (p : ℕ) (hp : 1 ≤ p) (hpH : p ≤ H) (a : ZMod p) :
    ‖F_prime h H val x p a‖ ≤ 12 * (H : ℝ) / (p : ℝ) := by
  have : NeZero p := ⟨by omega⟩
  dsimp [F_prime]
  calc ‖∑ j ∈ Finset.Icc 1 H, _‖
      ≤ ∑ j ∈ Finset.Icc 1 H, ‖if j ≤ H / 2 ∧ j + p * h ≤ H then
          ((if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
            evalBlock val x j * star (evalBlock val x (j + p * h)) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 H, 4 * ‖(if p ∣ a.val + j then (1 : ℂ) else 0) - 1 / (p : ℂ)‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hjp : j ≤ H / 2 ∧ j + p * h ≤ H
        · rw [if_pos hjp]
          have hdvd_iff : a + (j : ZMod p) = 0 ↔ p ∣ a.val + j := by
            have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
            conv_lhs => rw [← ha]
            rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
          have hif : (if a + (j : ZMod p) = 0 then (1 : ℂ) else 0) =
              (if p ∣ a.val + j then (1 : ℂ) else 0) := by
            by_cases hd : p ∣ a.val + j
            · rw [if_pos (hdvd_iff.mpr hd), if_pos hd]
            · rw [if_neg (fun h' => hd (hdvd_iff.mp h')), if_neg hd]
          rw [hif, norm_mul, norm_mul, norm_star]
          have h1 := evalBlock_norm_le val hval x j
          have h2 := evalBlock_norm_le val hval x (j + p * h)
          have hprod : ‖evalBlock val x j‖ * ‖evalBlock val x (j + p * h)‖ ≤ 4 := by
            have := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
            linarith
          have hnn := norm_nonneg ((if p ∣ a.val + j then (1 : ℂ) else 0) - 1 / (p : ℂ))
          calc ‖_‖ * ‖evalBlock val x j‖ * ‖evalBlock val x (j + p * h)‖
              = ‖_‖ * (‖evalBlock val x j‖ * ‖evalBlock val x (j + p * h)‖) := by ring
            _ ≤ ‖_‖ * 4 := mul_le_mul_of_nonneg_left hprod hnn
            _ = 4 * ‖_‖ := mul_comm _ _
        · rw [if_neg hjp, norm_zero]; positivity
    _ = 4 * ∑ j ∈ Finset.Icc 1 H, ‖(if p ∣ a.val + j then (1 : ℂ) else 0) - 1 / (p : ℂ)‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (3 * (H : ℝ) / (p : ℝ)) := by gcongr; exact sum_abs_dvd_sub_inv_le a.val H p hp hpH
    _ = 12 * (H : ℝ) / (p : ℝ) := by ring

private lemma hoeffding_product_mgf (h H : ℕ) {P : Finset ℕ} {V : ℝ} {Alph : Type*}
    (val : Alph → ℂ) (hval : ∀ s : Alph, ‖val s‖ ≤ 2)
    (hP : ∀ p ∈ P, p.Prime) (hpH : ∀ p ∈ P, p ≤ H)
    (hV : 144 * (H : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ V)
    [∀ p : P, NeZero p.1]
    (proj : ℂ →ₗ[ℝ] ℝ) (hproj_le : ∀ z : ℂ, |proj z| ≤ ‖z‖)
    (x : Fin H → Alph) (t : ℝ) :
    let Ω := ∀ p : P, ZMod p.1
    let F : Ω → ℂ := fun y => ∑ p : P, F_prime h H val x p.1 (y p)
    (1 / (Fintype.card Ω : ℝ)) * ∑ y : Ω, Real.exp (t * proj (F y)) ≤
      Real.exp (t ^ 2 * V / 2) := by
  intro Ω F
  have hcardΩ : (Fintype.card Ω : ℝ) = ∏ p : P, (p.1 : ℝ) := by
    dsimp [Ω]
    rw [Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => by rw [ZMod.card]
  have hfact : (1 / (Fintype.card Ω : ℝ)) * ∑ y : Ω, Real.exp (t * proj (F y)) =
      ∏ p : P, ((1 / (p.1 : ℝ)) * ∑ a : ZMod p.1, Real.exp (t * proj (F_prime h H val x p.1 a))) := by
    have hexp : ∀ y : Ω, Real.exp (t * proj (F y)) =
        ∏ p : P, Real.exp (t * proj (F_prime h H val x p.1 (y p))) := by
      intro y
      dsimp [F]
      rw [map_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp]
    rw [← Fintype.prod_sum (fun (p : P) (a : ZMod p.1) =>
      Real.exp (t * proj (F_prime h H val x p.1 a)))]
    rw [hcardΩ, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [hfact]
  have hle_prod : ∏ p : P, ((1 / (p.1 : ℝ)) * ∑ a : ZMod p.1, Real.exp (t * proj (F_prime h H val x p.1 a))) ≤
      ∏ p : P, Real.exp (t ^ 2 * (12 * (H : ℝ) / (p.1 : ℝ)) ^ 2 / 2) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have hp_prime := hP p.1 p.2
    have hp_le_H := hpH p.1 p.2
    have hmean : ∑ a : ZMod p.1, proj (F_prime h H val x p.1 a) = 0 := by
      rw [← map_sum, F_prime_sum_eq_zero, map_zero]
    have hbd : ∀ a : ZMod p.1, |proj (F_prime h H val x p.1 a)| ≤ 12 * (H : ℝ) / (p.1 : ℝ) := fun a =>
      (hproj_le _).trans (F_prime_norm_le h H val hval x p.1 hp_prime.one_le hp_le_H a)
    have hmgf := hoeffding_mgf (fun a : ZMod p.1 => proj (F_prime h H val x p.1 a))
      (12 * (H : ℝ) / (p.1 : ℝ)) (by positivity) hmean hbd t
    simpa only [ZMod.card] using hmgf
  refine hle_prod.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_eq : ∑ p : P, t ^ 2 * (12 * (H : ℝ) / (p.1 : ℝ)) ^ 2 / 2 =
      t ^ 2 * (144 * (H : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_coe_sort P (fun p => t ^ 2 * (144 * (H : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2)) / 2)]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum_eq]
  gcongr

private lemma bilinear_decoupling_bound (h H X : ℕ) {P : Finset ℕ} {V : ℝ} {Alph : Type*} [Fintype Alph] [Nonempty Alph]
    (val : Alph → ℂ) (hval : ∀ s : Alph, ‖val s‖ ≤ 2) (f : ℕ → Alph)
    (hP : ∀ p ∈ P, p.Prime) (hpH : ∀ p ∈ P, p ≤ H)
    (hV : 144 * (H : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ V)
    (hX : 100 ≤ X) (hV_pos : 0 < V)
    [∀ p : P, NeZero p.1] :
    let Ω := ∀ p : P, ZMod p.1
    let XH : ℕ → (Fin H → Alph) := blockOf H f
    let YH : ℕ → Ω := fun n p => (n : ZMod p.1)
    let D_H : ℝ := Real.log (Fintype.card Ω : ℝ) -
      (shannonH (dist (logWindow X) (logProb X) (fun n => (XH n, YH n))) -
       shannonH (dist (logWindow X) (logProb X) XH))
    ‖(1 / (logWeightSum X : ℂ)) * ∑ n ∈ logWindow X, (1 / (n : ℂ)) *
      ∑ p ∈ P, ∑ j ∈ Finset.Icc 1 H,
        if j ≤ H / 2 ∧ j + p * h ≤ H then
          ((if p ∣ n + j then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
            val (f (n + j)) * star (val (f (n + j + p * h)))
        else 0‖ ^ 2 ≤ 4 * V * D_H := by
  intro Ω XH YH D_H
  let F : (Fin H → Alph) → Ω → ℂ := fun x y => ∑ p : P, F_prime h H val x p.1 (y p)
  let Z : ℂ := (1 / (logWeightSum X : ℂ)) * ∑ n ∈ logWindow X, (1 / (n : ℂ)) *
      ∑ p ∈ P, ∑ j ∈ Finset.Icc 1 H,
        if j ≤ H / 2 ∧ j + p * h ≤ H then
          ((if p ∣ n + j then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
            val (f (n + j)) * star (val (f (n + j + p * h)))
        else 0
  have hZ_eq : Z = ∑ n ∈ logWindow X, (logProb X n : ℂ) * F (XH n) (YH n) := by
    have hinner : ∀ n : ℕ,
        (∑ p ∈ P, ∑ j ∈ Finset.Icc 1 H,
          if j ≤ H / 2 ∧ j + p * h ≤ H then
            ((if p ∣ n + j then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
              val (f (n + j)) * (starRingEnd ℂ) (val (f (n + j + p * h)))
          else 0) = F (XH n) (YH n) := by
      intro n
      dsimp [F]
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun p _ => ?_
      simpa only [Complex.star_def] using (F_prime_eq_on_block h H val f n p.1).symm
    dsimp [Z, logProb]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hinner n]
    push_cast
    ring
  have hproj_sq : ∀ (proj : ℂ →ₗ[ℝ] ℝ) (hproj_le : ∀ z : ℂ, |proj z| ≤ ‖z‖),
      (proj Z) ^ 2 ≤ 2 * V * D_H := by
    intro proj hproj_le
    set u : ℝ := proj Z
    have hu_eq : u = ∑ n ∈ logWindow X, logProb X n * proj (F (XH n) (YH n)) := by
      dsimp [u]; rw [hZ_eq, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hsm : ((logProb X n : ℂ) * F (XH n) (YH n)) = (logProb X n) • F (XH n) (YH n) := by
        rw [Complex.real_smul]
      rw [hsm, map_smul, smul_eq_mul]
    let PX := dist (logWindow X) (logProb X) XH
    let PXY := dist (logWindow X) (logProb X) (fun n => (XH n, YH n))
    have hu_group : u = ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x),
        PX x * ∑ y : Ω, (PXY (x, y) / PX x) * proj (F x y) := by
      rw [hu_eq]
      have h1 : ∑ n ∈ logWindow X, logProb X n * proj (F (XH n) (YH n)) =
          ∑ x : Fin H → Alph, ∑ y : Ω, PXY (x, y) * proj (F x y) := by
        calc ∑ n ∈ logWindow X, logProb X n * proj (F (XH n) (YH n))
            = ∑ n ∈ logWindow X, ∑ x : Fin H → Alph, ∑ y : Ω,
                (if (XH n, YH n) = (x, y) then logProb X n else 0) * proj (F x y) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.sum_eq_single (XH n)]
              · rw [Finset.sum_eq_single (YH n)]
                · simp
                · intro y _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x _ hne
                refine Finset.sum_eq_zero fun y _ => ?_
                have : ¬ ((XH n, YH n) = (x, y)) := fun he => hne (congrArg Prod.fst he).symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ x : Fin H → Alph, ∑ n ∈ logWindow X, ∑ y : Ω,
                (if (XH n, YH n) = (x, y) then logProb X n else 0) * proj (F x y) := Finset.sum_comm
          _ = ∑ x : Fin H → Alph, ∑ y : Ω, ∑ n ∈ logWindow X,
                (if (XH n, YH n) = (x, y) then logProb X n else 0) * proj (F x y) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ x : Fin H → Alph, ∑ y : Ω, PXY (x, y) * proj (F x y) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              dsimp only [PXY, dist]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases h : (XH n, YH n) = (x, y) <;> simp [h]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hPX0 : 0 ≤ PX x := dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ x
      split_ifs with hx
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [hx.ne']
      · have hPXeq : PX x = 0 := le_antisymm (not_lt.mp hx) hPX0
        refine Finset.sum_eq_zero fun y _ => ?_
        have hPXY0 : 0 ≤ PXY (x, y) := dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ _
        have hle : PXY (x, y) ≤ ∑ y' : Ω, PXY (x, y') :=
          Finset.single_le_sum (fun y' _ => dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ _)
            (Finset.mem_univ y)
        have hmarg : ∑ y' : Ω, PXY (x, y') = PX x := dist_prod_marg_fst _ _ XH YH x
        have : PXY (x, y) = 0 := by linarith
        rw [this, zero_mul]
    have hlin : ∀ t : ℝ, t * u ≤ D_H + t ^ 2 * V / 2 := by
      intro t
      rw [hu_group, Finset.mul_sum]
      have hsum_PX : ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x), PX x = 1 := by
        rw [Finset.sum_filter]
        trans ∑ x : Fin H → Alph, PX x
        · refine Finset.sum_congr rfl fun x _ => ?_
          have hPX0 : 0 ≤ PX x := dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ x
          split_ifs with hx
          · rfl
          · exact (le_antisymm (not_lt.mp hx) hPX0).symm
        · exact sum_dist_eq_one _ _ (sum_logProb_eq_one hX) XH
      have hstep : ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x),
            t * (PX x * ∑ y : Ω, (PXY (x, y) / PX x) * proj (F x y)) ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x),
            PX x * ((Real.log (Fintype.card Ω : ℝ) - shannonH (fun y : Ω => PXY (x, y) / PX x)) +
              t ^ 2 * V / 2) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx_pos : 0 < PX x := (Finset.mem_filter.mp hx).2
        have hrew : t * (PX x * ∑ y : Ω, (PXY (x, y) / PX x) * proj (F x y)) =
            PX x * ∑ y : Ω, (PXY (x, y) / PX x) * (t * proj (F x y)) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
        have hPx0 : ∀ y : Ω, 0 ≤ PXY (x, y) / PX x := fun y =>
          div_nonneg (dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ _) hx_pos.le
        have hPx1 : ∑ y : Ω, PXY (x, y) / PX x = 1 := by
          rw [← Finset.sum_div, dist_prod_marg_fst _ _ XH YH x, div_self hx_pos.ne']
        have hgibbs := gibbs_ineq (fun y : Ω => PXY (x, y) / PX x) hPx0 hPx1 (fun y => t * proj (F x y))
        have hmgf := hoeffding_product_mgf h H val hval hP hpH hV proj hproj_le x t
        have hlog_mgf : Real.log ((1 / (Fintype.card Ω : ℝ)) * ∑ y : Ω, Real.exp (t * proj (F x y))) ≤
            t ^ 2 * V / 2 := by
          have hpos : 0 < (1 / (Fintype.card Ω : ℝ)) * ∑ y : Ω, Real.exp (t * proj (F x y)) :=
            mul_pos (one_div_pos.mpr (by exact_mod_cast Fintype.card_pos))
              (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty)
          have h1 := Real.log_le_log hpos hmgf
          rwa [Real.log_exp] at h1
        linarith
      refine hstep.trans (le_of_eq ?_)
      have hcond := shannonH_cond_formula (logWindow X) (logProb X) (fun n _ => logProb_nonneg hX n) XH YH
      have hsplit : ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x),
            PX x * ((Real.log (Fintype.card Ω : ℝ) - shannonH (fun y : Ω => PXY (x, y) / PX x)) +
              t ^ 2 * V / 2) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x), PX x) *
            (Real.log (Fintype.card Ω : ℝ) + t ^ 2 * V / 2) -
          ∑ x ∈ Finset.univ.filter (fun x : Fin H → Alph => 0 < PX x),
            PX x * shannonH (fun y : Ω => PXY (x, y) / PX x) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit, hsum_PX, one_mul, ← hcond]
      dsimp [D_H]; ring
    have hopt := hlin (u / V)
    have h1 : (u / V) * u = u ^ 2 / V := by ring
    have h2 : (u / V) ^ 2 * V / 2 = u ^ 2 / (2 * V) := by field_simp [hV_pos.ne']
    rw [h1, h2] at hopt
    have hdiff : u ^ 2 / V - u ^ 2 / (2 * V) = u ^ 2 / (2 * V) := by ring
    have h3 : u ^ 2 / (2 * V) ≤ D_H := by linarith
    have h4 := (div_le_iff₀ (by positivity : 0 < 2 * V)).mp h3
    linarith
  have hre : Z.re ^ 2 ≤ 2 * V * D_H := hproj_sq Complex.reLm Complex.abs_re_le_norm
  have him : Z.im ^ 2 ≤ 2 * V * D_H := hproj_sq Complex.imLm Complex.abs_im_le_norm
  have hnorm_sq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  change ‖Z‖ ^ 2 ≤ 4 * V * D_H
  linarith

private def block_split_equiv (k H : ℕ) (hH : 0 < H) (Alph : Type*) :
    (Fin (k * H) → Alph) ≃ (Fin k → Fin H → Alph) :=
  { toFun := fun x m j => x ⟨m.val * H + j.val, by
      have hm := m.isLt; have hj := j.isLt
      calc m.val * H + j.val < m.val * H + H := by omega
        _ = (m.val + 1) * H := by ring
        _ ≤ k * H := Nat.mul_le_mul_right H hm⟩
    invFun := fun b i => b ⟨i.val / H, (Nat.div_lt_iff_lt_mul hH).mpr i.isLt⟩
      ⟨i.val % H, Nat.mod_lt i.val hH⟩
    left_inv := fun x => by
      funext i
      dsimp only
      congr 1
      apply Fin.ext
      dsimp
      have := Nat.div_add_mod i.val H
      linarith [mul_comm H (i.val / H)]
    right_inv := fun b => by
      funext m j
      dsimp only
      have hdiv : (m.val * H + j.val) / H = m.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (m.val * H + j.val) % H = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hm_eq : (⟨(m.val * H + j.val) / H, (Nat.div_lt_iff_lt_mul hH).mpr (by
        have hm := m.isLt; have hj := j.isLt
        calc m.val * H + j.val < m.val * H + H := by omega
          _ = (m.val + 1) * H := by ring
          _ ≤ k * H := Nat.mul_le_mul_right H hm)⟩ : Fin k) = m := Fin.ext hdiv
      have hj_eq : (⟨(m.val * H + j.val) % H, Nat.mod_lt _ hH⟩ : Fin H) = j := Fin.ext hmod
      rw [hm_eq, hj_eq] }

private lemma entropy_decrement_step {P : Finset ℕ} {H k X U_max : ℕ}
    {Alph : Type*} [Fintype Alph] [Nonempty Alph]
    (hH_pos : 0 < H) (hk_pos_nat : 0 < k) (hX : 100 ≤ X)
    (hP_prime : ∀ p ∈ P, p.Prime) [∀ p : P, NeZero p.1]
    (hU_prod : (Fintype.card Alph) ^ H * (∏ p ∈ P, p) ≤ U_max)
    (hU_kH : k * H ≤ U_max)
    (hU_Q : ∏ p ∈ P, p ≤ U_max)
    (f : ℕ → Alph) :
    let Ω := ∀ p : P, ZMod p.1
    let XH : ℕ → (Fin H → Alph) := blockOf H f
    let YH : ℕ → Ω := fun n p => (n : ZMod p.1)
    let D_H : ℝ := Real.log (Fintype.card Ω : ℝ) -
      (shannonH (dist (logWindow X) (logProb X) (fun n => (XH n, YH n))) -
       shannonH (dist (logWindow X) (logProb X) XH))
    shannonH (dist (logWindow X) (logProb X) (blockOf (k * H) f)) / ((k * H : ℕ) : ℝ) ≤
      shannonH (dist (logWindow X) (logProb X) XH) / (H : ℝ) -
      D_H / (H : ℝ) + (Real.log ((∏ p ∈ P, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ) +
        (4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) / (H : ℝ)) := by
  intro Ω XH YH D_H
  have hH_r : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hcardΩ : Fintype.card Ω = ∏ p ∈ P, p := by
    dsimp [Ω]
    rw [Fintype.card_pi]
    calc ∏ p : P, Fintype.card (ZMod p.1)
        = ∏ p : P, p.1 := Finset.prod_congr rfl fun p _ => ZMod.card p.1
      _ = ∏ p ∈ P, p := Finset.prod_coe_sort P (fun p => p)
  have hL : 0 ≤ logWeightSum X := zero_le_one.trans (logWeightSum_ge_one hX)
  have hHY_le_H : shannonH (dist (logWindow X) (logProb X) YH) ≤ Real.log ((∏ p ∈ P, p : ℕ) : ℝ) :=
    (shannonH_le_log_card _
      (fun y => dist_nonneg _ _ (fun n _ => logProb_nonneg hX n) _ y)
      (sum_dist_eq_one _ _ (sum_logProb_eq_one hX) YH)).trans_eq (congrArg (fun z : ℕ => Real.log (z : ℝ)) hcardΩ)
  have hunif := shannonH_Y_near_uniform P hX hP_prime
  have hunif_err : Real.log (Fintype.card Ω : ℝ) - shannonH (dist (logWindow X) (logProb X) YH) ≤
      (U_max : ℝ) * (2 * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
    rw [hcardΩ]
    have h1 := (abs_le.mp hunif).1
    have h2 : ((∏ p ∈ P, p : ℕ) : ℝ) * (2 * Real.sqrt (3 * ((∏ p ∈ P, p : ℕ) : ℝ) / logWeightSum X)) ≤
        (U_max : ℝ) * (2 * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
      gcongr
    linarith
  let B : Fin k → ℕ → (Fin H → Alph) := fun m n => XH (n + m.val * H)
  have hsplit_eq : shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, blockOf (k * H) f n))) =
      shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, fun m : Fin k => B m n))) := by
    let e := Equiv.prodCongr (Equiv.refl Ω) (block_split_equiv k H hH_pos Alph)
    have hcomp : (fun n => (YH n, fun m : Fin k => B m n)) =
        e ∘ (fun n => (YH n, blockOf (k * H) f n)) := by
      funext n
      refine Prod.ext rfl (funext fun m => funext fun j => ?_)
      simp only [Function.comp_apply, e, block_split_equiv, B, XH, blockOf,
        Equiv.prodCongr_apply, Equiv.coe_fn_mk, Prod.map_apply]
      congr 1; omega
    rw [hcomp, shannonH_equiv]
  have hmono : shannonH (dist (logWindow X) (logProb X) (blockOf (k * H) f)) ≤
      shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, blockOf (k * H) f n))) := by
    have h1 := shannonH_mono (logWindow X) (logProb X) (fun n _ => logProb_nonneg hX n)
      (blockOf (k * H) f) YH
    have hswap : shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, blockOf (k * H) f n))) =
        shannonH (dist (logWindow X) (logProb X) (fun n => (blockOf (k * H) f n, YH n))) := by
      have hcomp : (fun n => (YH n, blockOf (k * H) f n)) =
          (Equiv.prodComm (Fin (k * H) → Alph) Ω) ∘ (fun n => (blockOf (k * H) f n, YH n)) := rfl
      rw [hcomp]
      exact shannonH_equiv (logWindow X) (logProb X) (fun n => (blockOf (k * H) f n, YH n))
        (Equiv.prodComm (Fin (k * H) → Alph) Ω)
    linarith only [h1, hswap]
  have hsub := shannonH_cond_fin_subadd (logWindow X) (logProb X)
    (fun n _ => logProb_nonneg hX n) YH k B
  have hterm_m : ∀ m : Fin k,
      shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, B m n))) -
        shannonH (dist (logWindow X) (logProb X) YH) ≤
      shannonH (dist (logWindow X) (logProb X) XH) - D_H +
        4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X) := by
    intro m
    set s : ℕ := m.val * H
    have hs_le_U : s ≤ U_max := by
      have : m.val * H ≤ k * H := Nat.mul_le_mul_right H (le_of_lt m.isLt)
      exact this.trans hU_kH
    let e_sh : Ω ≃ Ω :=
      { toFun := fun y p => y p + (s : ZMod p.1)
        invFun := fun y p => y p - (s : ZMod p.1)
        left_inv := fun y => funext fun p => add_sub_cancel_right _ _
        right_inv := fun y => funext fun p => sub_add_cancel _ _ }
    let e_full : Ω × (Fin H → Alph) ≃ (Fin H → Alph) × Ω :=
      (Equiv.prodCongr e_sh (Equiv.refl _)).trans (Equiv.prodComm _ _)
    have hcomp_m : (fun n => (XH (n + s), YH (n + s))) = e_full ∘ (fun n => (YH n, B m n)) := by
      funext n
      refine Prod.ext rfl (funext fun p => ?_)
      simp only [Function.comp_apply, e_full, e_sh, YH, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.prodComm_apply, Equiv.coe_fn_mk, Prod.map_apply, Prod.swap_prod_mk, Nat.cast_add]
    have hshift_eq : shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, B m n))) =
        shannonH (dist (logWindow X) (logProb X) (fun n => (XH (n + s), YH (n + s)))) := by
      rw [hcomp_m, shannonH_equiv]
    rw [hshift_eq]
    have hsh_bd := shannonH_shift_abs_le (s := s) hX (fun n => (XH n, YH n))
    have hcard_prod : Fintype.card ((Fin H → Alph) × Ω) ≤ U_max := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcardΩ]
      exact hU_prod
    have hsh_err : shannonH (dist (logWindow X) (logProb X) (fun n => (XH (n + s), YH (n + s)))) -
        shannonH (dist (logWindow X) (logProb X) (fun n => (XH n, YH n))) ≤
        (U_max : ℝ) * (2 * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
      have h1 := (abs_le.mp hsh_bd).2
      have h2 : (Fintype.card ((Fin H → Alph) × Ω) : ℝ) * (2 * Real.sqrt (3 * (s : ℝ) / logWeightSum X)) ≤
          (U_max : ℝ) * (2 * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
        gcongr
      linarith
    dsimp [D_H]
    linarith
  have htot : shannonH (dist (logWindow X) (logProb X) (blockOf (k * H) f)) ≤
      Real.log ((∏ p ∈ P, p : ℕ) : ℝ) + (k : ℝ) * (shannonH (dist (logWindow X) (logProb X) XH) - D_H +
        4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
    have hsum_le : ∑ m : Fin k,
        (shannonH (dist (logWindow X) (logProb X) (fun n => (YH n, B m n))) -
          shannonH (dist (logWindow X) (logProb X) YH)) ≤
        (k : ℝ) * (shannonH (dist (logWindow X) (logProb X) XH) - D_H +
          4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) := by
      calc _ ≤ ∑ _m : Fin k, (shannonH (dist (logWindow X) (logProb X) XH) - D_H +
              4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) :=
            Finset.sum_le_sum fun m _ => hterm_m m
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hkH_pos : (0 : ℝ) < ((k * H : ℕ) : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right htot hkH_pos.le
  have hrew : (Real.log ((∏ p ∈ P, p : ℕ) : ℝ) + (k : ℝ) * (shannonH (dist (logWindow X) (logProb X) XH) - D_H +
      4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X))) / ((k * H : ℕ) : ℝ) =
      Real.log ((∏ p ∈ P, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ) + shannonH (dist (logWindow X) (logProb X) XH) / (H : ℝ) - D_H / (H : ℝ) +
      (4 * (U_max : ℝ) * Real.sqrt (3 * (U_max : ℝ) / logWeightSum X)) / (H : ℝ) := by
    push_cast; field_simp [hk_pos.ne', hH_r.ne']; ring
  rw [hrew] at hdiv
  linarith

/- ### Bounds for geometric prime shells -/

private lemma weight_eq_harmonic (X : ℕ) : logWeightSum X = (harmonic X : ℝ) := by
  simp [logWeightSum, logWindow, harmonic_eq_sum_Icc, one_div]

private lemma weight_tendsto : Tendsto logWeightSum atTop atTop := by
  apply tendsto_atTop_mono (f := fun X : ℕ => Real.log ((X : ℝ) + 1))
  · intro X
    rw [weight_eq_harmonic]
    simpa using log_add_one_le_harmonic X
  · exact Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private lemma weight_le_two_log : ∀ᶠ X : ℕ in atTop, logWeightSum X ≤ 2 * Real.log (X : ℝ) := by
  have hc : ∀ᶠ X : ℕ in atTop,
      (harmonic X : ℝ) - Real.log (X : ℝ) ≤ Real.eulerMascheroniConstant + 1 :=
    Real.tendsto_harmonic_sub_log.eventually (ge_mem_nhds (by linarith))
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc, hl.eventually_ge_atTop (Real.eulerMascheroniConstant + 1)] with X hX hlog
  rw [weight_eq_harmonic]
  linarith

private def primeInterval (x y : ℕ) : Finset ℕ := (Ioc x y).filter Nat.Prime

private def shell (r : ℕ) : Finset ℕ := primeInterval (16 ^ r) (16 ^ (r + 1))

private noncomputable def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

private lemma primeInterval_split {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (f : ℕ → ℝ) :
    (∑ p ∈ primeInterval x y, f p) + (∑ p ∈ primeInterval y z, f p) =
      ∑ p ∈ primeInterval x z, f p := by
  have hd : Disjoint (primeInterval x y) (primeInterval y z) := by
    rw [disjoint_left]
    simp only [primeInterval, mem_filter, mem_Ioc]
    omega
  rw [← sum_union hd]
  congr 1
  ext p
  simp only [primeInterval, mem_union, mem_filter, mem_Ioc]
  constructor
  · rintro (h | h) <;> exact ⟨⟨by omega, by omega⟩, h.2⟩
  · intro h
    by_cases hp : p ≤ y
    · exact Or.inl ⟨⟨h.1.1, hp⟩, h.2⟩
    · exact Or.inr ⟨⟨by omega, h.1.2⟩, h.2⟩

private lemma sum_shells (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    ∑ r ∈ Ico u v, ∑ p ∈ shell r, f p = ∑ p ∈ primeInterval (16 ^ u) (16 ^ v), f p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction k with
  | zero => simp [primeInterval]
  | succ k ih =>
    rw [show u + (k + 1) = u + k + 1 by omega, sum_Ico_succ_top (show u ≤ u + k by omega), ih]
    exact primeInterval_split
      (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega)) f

private lemma theta_split {x y : ℕ} (hxy : x ≤ y) :
    (∑ p ∈ primeInterval x y, Real.log (p : ℝ)) =
      Chebyshev.theta (y : ℝ) - Chebyshev.theta (x : ℝ) := by
  have h := primeInterval_split (Nat.zero_le x) hxy (fun p => Real.log (p : ℝ))
  simpa [Chebyshev.theta, primeInterval] using (eq_sub_of_add_eq' h)

private lemma theta_upper (x : ℕ) : Chebyshev.theta (x : ℝ) ≤ 2 * (x : ℝ) := by
  refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
  gcongr
  have h := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith

private lemma theta_lower : ∀ᶠ x : ℕ in atTop, (x : ℝ) / 4 ≤ Chebyshev.theta (x : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 16] with x hx hx16
  have hxR : (16 : ℝ) ≤ x := by exact_mod_cast hx16
  have hp : (0 : ℝ) < x := by linarith
  have hs : Real.sqrt (x : ℝ) ≤ x := by
    rw [Real.sqrt_le_left (by linarith : 0 ≤ (x : ℝ))]
    nlinarith
  have hl : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) / 32 := by
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    linarith [le_abs_self (Real.log (x : ℝ))]
  have hl' : Real.log ((x : ℝ) + 1) ≤ 1 + (x : ℝ) / 32 := by
    calc
      _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (x : ℝ) := Real.log_mul (by norm_num) hp.ne'
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * Real.sqrt (x : ℝ) by positivity)
  have hsq := Real.sq_sqrt hp.le
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul2 := mul_le_mul_of_nonneg_left hlog2 hp.le
  have htheta := Chebyshev.theta_ge x
  nlinarith only [htheta, hmul, hsq, hl', hmul2, hxR]

private lemma log_base_bounds : (2 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ 4 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma shell_mass_lower : ∀ᶠ r : ℕ in atTop, (1 : ℝ) / (32 * (r + 1)) ≤ mass (shell r) := by
  have hy : Tendsto (fun r : ℕ => (16 : ℕ) ^ (r + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16 : ℕ))).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hy.eventually theta_lower] with r hr
  set x : ℕ := 16 ^ r
  set y : ℕ := 16 ^ (r + 1)
  have hyx : y = x * 16 := by simp [x, y, pow_succ]
  have hyR : (y : ℝ) = (x : ℝ) * 16 := by exact_mod_cast hyx
  have hxpos : 0 < x := by positivity
  have hypos : (0 : ℝ) < y := by positivity
  have hxy : x ≤ y := by omega
  have hl : Real.log (y : ℝ) ≤ 4 * (r + 1 : ℝ) := by
    dsimp [y]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [log_base_bounds.2, Nat.cast_nonneg (α := ℝ) r]
  change (y : ℝ) / 4 ≤ Chebyshev.theta y at hr
  have hθ : (y : ℝ) / 8 ≤ ∑ p ∈ shell r, Real.log (p : ℝ) := by
    change _ ≤ ∑ p ∈ primeInterval x y, _
    rw [theta_split hxy]
    linarith [theta_upper x]
  have hsum : (∑ p ∈ shell r, Real.log (p : ℝ)) ≤
      ((y : ℝ) * (4 * (r + 1 : ℝ))) * mass (shell r) := by
    rw [mass, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp' := mem_Ioc.mp (mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hpy : (p : ℝ) ≤ y := by exact_mod_cast hp'.2
    rw [mul_one_div, le_div_iff₀ hp0]
    have hl0 := (Real.log_le_log hp0 hpy).trans hl
    have h := mul_le_mul hl0 hpy hp0.le (show 0 ≤ 4 * (r + 1 : ℝ) by positivity)
    linarith
  rw [div_le_iff₀ (by positivity)]
  have he : (y : ℝ) * 1 ≤ (y : ℝ) * (mass (shell r) * (32 * (r + 1 : ℝ))) := by
    linarith only [hθ, hsum, show
      (y : ℝ) * (mass (shell r) * (32 * (r + 1 : ℝ))) =
        8 * (((y : ℝ) * (4 * (r + 1 : ℝ))) * mass (shell r)) by ring]
  exact le_of_mul_le_mul_left he hypos

private lemma shell_inv_sq (r : ℕ) (hr : 1 ≤ r) :
    ∑ p ∈ shell r, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 512 / ((16 : ℝ) ^ (r + 1) * (r + 1)) := by
  set x : ℕ := 16 ^ r
  set y : ℕ := 16 ^ (r + 1)
  have hyx : y = x * 16 := by simp [x, y, pow_succ]
  have hyR : (y : ℝ) = (x : ℝ) * 16 := by exact_mod_cast hyx
  have hxpos : (0 : ℝ) < x := by positivity
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (r + 1 : ℝ) ≤ Real.log (x : ℝ) := by
    dsimp [x]
    rw [Nat.cast_pow, Real.log_pow]
    exact (by linarith : (r + 1 : ℝ) ≤ (r : ℝ) * 2).trans
      (mul_le_mul_of_nonneg_left log_base_bounds.1 (by positivity))
  have hxy : x ≤ y := by have : 0 ≤ x := Nat.zero_le _; omega
  have hθ : (∑ p ∈ shell r, Real.log (p : ℝ)) ≤ 2 * (y : ℝ) := by
    change (∑ p ∈ primeInterval x y, _) ≤ _
    rw [theta_split hxy]
    linarith [theta_upper y, Chebyshev.theta_nonneg (x : ℝ)]
  have hcast : ((y : ℕ) : ℝ) = (16 : ℝ) ^ (r + 1) := by simp [y]
  rw [← hcast]
  let d : ℝ := (x : ℝ) ^ 2 * (r + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  calc
    _ ≤ ∑ p ∈ shell r, Real.log (p : ℝ) / d := by
      refine sum_le_sum fun p hp => ?_
      have hxp : (x : ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have hp0 := hxpos.trans_le hxp
      have hh := hl.trans (Real.log_le_log hxpos hxp)
      rw [div_le_div_iff₀ (by positivity) hd, one_mul]
      dsimp [d]
      rw [mul_comm ((x : ℝ) ^ 2)]
      gcongr
    _ ≤ 2 * (y : ℝ) / d := by rw [← sum_div]; exact div_le_div_of_nonneg_right hθ hd.le
    _ = _ := by
      rw [hyR]
      dsimp [d]
      field_simp
      ring

private lemma shell_log_prod (r : ℕ) :
    Real.log ((∏ p ∈ shell r, p : ℕ) : ℝ) ≤ 2 * (16 : ℝ) ^ (r + 1) := by
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
  have hle : (16 : ℕ) ^ r ≤ 16 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  change (∑ p ∈ primeInterval (16 ^ r) (16 ^ (r + 1)), _) ≤ _
  rw [theta_split hle]
  have h := theta_upper ((16 : ℕ) ^ (r + 1))
  have h₀ := Chebyshev.theta_nonneg (((16 : ℕ) ^ r : ℕ) : ℝ)
  push_cast at h h₀ ⊢
  linarith

/- ### Limiting correlations and block entropy -/

private noncomputable def logMean (X : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ logWindow X, logProb X n * g n

private lemma logMean_shift_limit (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) (s : ℕ) :
    Tendsto (fun X => logMean X (fun n => g (n + s)) - logMean X g) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (weight_tendsto.const_div_atTop (3 * s * C))
  filter_upwards [eventually_ge_atTop 100] with X hX
  have hL : 0 < logWeightSum X := lt_of_lt_of_le zero_lt_one (logWeightSum_ge_one hX)
  have he (f : ℕ → ℝ) : logMean X f =
      (1 / logWeightSum X) * ∑ n ∈ logWindow X, (1 / (n : ℝ)) • f n := by
    simp [logMean, logProb, mul_sum, mul_assoc]
  rw [he, he, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]
  have hs := weighted_shift (by omega : 1 ≤ X) s g (by simpa only [Real.norm_eq_abs] using hg)
  simpa only [div_eq_mul_inv, one_mul, mul_comm (logWeightSum X)⁻¹] using
    mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hL).le

private noncomputable def liouvilleTerm (a p n : ℕ) : ℝ :=
  ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) *
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + p * a) : ℝ)

private lemma liouvilleTerm_bound (a p n : ℕ) : |liouvilleTerm a p n| ≤ 2 := by
  have h₁ : |if p ∣ n then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have h₂ : |1 / (p : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    by_cases hp : p = 0
    · simp [hp]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hp)).mpr
        (by exact_mod_cast Nat.pos_of_ne_zero hp)
  have h₃ : |(if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)| ≤ 1 + 1 := by
    simpa only [← sub_eq_add_neg, abs_neg] using
      (abs_add_le (if p ∣ n then (1 : ℝ) else 0) (-(1 / (p : ℝ)))).trans
        (add_le_add h₁ (by simpa only [abs_neg] using h₂))
  rw [liouvilleTerm, abs_mul, abs_mul]
  exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3.abs_liouville_le _)).trans
    (mul_le_of_le_one_right (abs_nonneg _)
      (OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3.abs_liouville_le _))).trans
    (by norm_num at h₃ ⊢; exact h₃)

private noncomputable def corr (a p X : ℕ) : ℝ := logMean X (liouvilleTerm a p)

private lemma corr_abs_le (a p : ℕ) {X : ℕ} (hX : 100 ≤ X) : |corr a p X| ≤ 2 := by
  unfold corr logMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ logWindow X, logProb X n * 2 := by
      refine sum_le_sum fun n _ => ?_
      rw [abs_mul, abs_of_nonneg (logProb_nonneg hX n)]
      exact mul_le_mul_of_nonneg_left (liouvilleTerm_bound a p n) (logProb_nonneg hX n)
    _ = _ := by rw [← sum_mul, sum_logProb_eq_one hX, one_mul]

private lemma shift_corr_limit {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {a p : ℕ} {c : ℝ}
    (hc : Tendsto (corr a p) (u : Filter ℕ) (𝓝 c)) (j : ℕ) :
    Tendsto (fun X => logMean X (fun n => liouvilleTerm a p (n + j))) (u : Filter ℕ) (𝓝 c) := by
  have h := (logMean_shift_limit (liouvilleTerm a p) (liouvilleTerm_bound a p) j).mono_left hu
  convert h.add hc using 1
  · ext X
    change _ = _ - corr a p X + corr a p X
    rw [sub_add_cancel]
  · simp

private def liouvilleSign (n : ℕ) : Bool := decide (ArithmeticFunction.liouville n = -1)

private def signValue (b : Bool) : ℂ := if b then -1 else 1

private lemma signValue_bound (b : Bool) : ‖signValue b‖ ≤ 2 := by
  cases b <;> norm_num [signValue]

private lemma signValue_liouville {n : ℕ} (hn : 0 < n) :
    signValue (liouvilleSign n) = (ArithmeticFunction.liouville n : ℂ) := by
  have habs : (ArithmeticFunction.liouville n).natAbs = 1 := by
    simp [ArithmeticFunction.liouville_apply hn.ne', Int.natAbs_pow]
  rcases Int.natAbs_eq_iff.mp habs with h | h <;> simp [liouvilleSign, signValue, h]

private noncomputable def entropyRate (f : ℕ → Bool) (H X : ℕ) : ℝ :=
  shannonH (dist (logWindow X) (logProb X) (blockOf H f)) / (H : ℝ)

private lemma entropyRate_mem (f : ℕ → Bool) {H X : ℕ} (hH : H ≠ 0) (hX : 100 ≤ X) :
    entropyRate f H X ∈ Set.Icc (0 : ℝ) (Real.log 2) := by
  have h0 := fun x => dist_nonneg (logWindow X) (logProb X)
    (fun n _ => logProb_nonneg hX n) (blockOf H f) x
  have h1 := sum_dist_eq_one (logWindow X) (logProb X) (sum_logProb_eq_one hX) (blockOf H f)
  have hl := shannonH_le_log_card _ h0 h1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Real.log_pow] at hl
  have hH' : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hH
  exact ⟨div_nonneg (shannonH_nonneg _ h0
    (fun x => dist_le_one _ _ (fun n _ => logProb_nonneg hX n) (sum_logProb_eq_one hX) _ x)) hH'.le,
    (div_le_iff₀ hH').mpr (by simpa [mul_comm] using hl)⟩

private noncomputable def deficit (P : Finset ℕ) [∀ p : P, NeZero p.1]
    (f : ℕ → Bool) (H X : ℕ) : ℝ :=
  let Ω := ∀ p : P, ZMod p.1
  let U := blockOf H f
  let Y : ℕ → Ω := fun n p => (n : ZMod p.1)
  Real.log (Fintype.card Ω : ℝ) -
    (shannonH (dist (logWindow X) (logProb X) (fun n => (U n, Y n))) -
     shannonH (dist (logWindow X) (logProb X) U))

private lemma deficit_nonneg (P : Finset ℕ) [∀ p : P, NeZero p.1]
    (f : ℕ → Bool) (H : ℕ) {X : ℕ} (hX : 100 ≤ X) :
    0 ≤ deficit P f H X := by
  let Ω := ∀ p : P, ZMod p.1
  let U := blockOf H f
  let Y : ℕ → Ω := fun n p => (n : ZMod p.1)
  let d {α : Type} := @dist ℕ α (logWindow X) (logProb X)
  have hn := fun n (_ : n ∈ logWindow X) => logProb_nonneg hX n
  have hs := sum_logProb_eq_one hX
  have h := shannonH_subadd_dist (d (fun n => (U n, Y n)))
    (dist_nonneg _ _ hn _) (sum_dist_eq_one _ _ hs _)
  have h' := shannonH_le_log_card (d Y) (dist_nonneg _ _ hn _) (sum_dist_eq_one _ _ hs _)
  simp_rw [d, dist_prod_marg_fst, dist_prod_marg_snd] at h
  change 0 ≤ Real.log (Fintype.card Ω : ℝ) -
    (shannonH (d (fun n => (U n, Y n))) - shannonH (d U))
  linarith

private noncomputable def entropyError (U H X : ℕ) : ℝ :=
  4 * (U : ℝ) * Real.sqrt (3 * (U : ℝ) / logWeightSum X) / (H : ℝ)

private lemma entropyError_limit (U H : ℕ) : Tendsto (entropyError U H) atTop (𝓝 0) := by
  have h := ((weight_tendsto.const_div_atTop (3 * (U : ℝ))).sqrt.const_mul
    (4 * (U : ℝ))).div_const (H : ℝ)
  rw [Real.sqrt_zero, mul_zero, zero_div] at h
  exact h

private lemma entropyRate_step (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    [∀ p : P, NeZero p.1] (f : ℕ → Bool) {H k : ℕ} (hH : 0 < H) (hk : 0 < k) :
    ∃ U : ℕ, ∀ X : ℕ, 100 ≤ X →
      entropyRate f (k * H) X ≤ entropyRate f H X - deficit P f H X / (H : ℝ) +
        (Real.log ((∏ p ∈ P, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ) + entropyError U H X) := by
  let Q : ℕ := ∏ p ∈ P, p
  let U : ℕ := (Fintype.card Bool) ^ H * Q + k * H + Q
  refine ⟨U, fun X hX => ?_⟩
  have h₁ : (Fintype.card Bool) ^ H * Q ≤ U := by dsimp [U]; omega
  have h₂ : k * H ≤ U := by dsimp [U]; omega
  have h₃ : Q ≤ U := by dsimp [U]; omega
  exact entropy_decrement_step hH hk hX hp h₁ h₂ h₃ f

private lemma log_corr_identity (P : Finset ℕ) (a X : ℕ) :
    logWeightSum X * (∑ p ∈ P, corr a p X) =
    ∑ n ∈ Icc 1 X, ((ArithmeticFunction.liouville n : ℝ) / (n : ℝ)) *
      ∑ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) *
        (ArithmeticFunction.liouville (n + p * a) : ℝ) := by
  by_cases hX : X = 0
  · subst X
    simp [logWeightSum, logWindow]
  have hL : 0 < logWeightSum X := by
    refine sum_pos' (fun _ _ => by positivity) ?_
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hX⟩, by norm_num⟩
  simp only [corr, logMean]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => ?_
  simp only [logProb, liouvilleTerm]
  field_simp [hL.ne']

private lemma bounded_ultralimit (u : Ultrafilter ℕ) (g : ℕ → ℝ) {a b : ℝ}
    (hb : ∀ᶠ X in (u : Filter ℕ), g X ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto g (u : Filter ℕ) (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds (u.map g) (le_principal_iff.mpr hb)

private noncomputable def blockCorr (a H X : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Icc 1 (H / 2), logMean X (fun n => liouvilleTerm a p (n + j))

private lemma blockCorr_eq (a H X : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p * a ≤ H / 2) :
    (blockCorr a H X P : ℂ) =
      (1 / (logWeightSum X : ℂ)) * ∑ n ∈ logWindow X, (1 / (n : ℂ)) *
        ∑ p ∈ P, ∑ j ∈ Icc 1 H,
          if j ≤ H / 2 ∧ j + p * a ≤ H then
            ((if p ∣ n + j then (1 : ℂ) else 0) - 1 / (p : ℂ)) *
              signValue (liouvilleSign (n + j)) * star (signValue (liouvilleSign (n + j + p * a)))
          else 0 := by
  calc
    _ = ∑ n ∈ logWindow X, (logProb X n : ℂ) *
        ∑ p ∈ P, ∑ j ∈ Icc 1 (H / 2), (liouvilleTerm a p (n + j) : ℂ) := by
      simp only [blockCorr, logMean, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
      simp_rw [sum_comm (s := Icc 1 (H / 2)) (t := logWindow X)]
      rw [sum_comm (s := P) (t := logWindow X)]
    _ = _ := by
      simp only [logProb, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, mul_sum]
      refine sum_congr rfl fun n hn => sum_congr rfl fun p hP => ?_
      have hjfilter : Icc 1 (H / 2) = (Icc 1 H).filter (· ≤ H / 2) := by
        ext j
        simp only [mem_Icc, mem_filter]
        have := Nat.div_le_self H 2
        omega
      rw [hjfilter, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      by_cases hj' : j ≤ H / 2
      · have hk : p * a ≤ H / 2 := hp p hP
        have hfloor := Nat.div_mul_le_self H 2
        have hfit : j + p * a ≤ H := by omega
        have hnj : 0 < n + j := by have := (mem_Icc.mp hj).1; omega
        rw [if_pos hj', if_pos ⟨hj', hfit⟩, signValue_liouville hnj,
          signValue_liouville (by omega : 0 < n + j + p * a)]
        simp only [liouvilleTerm, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_intCast]
        rw [show (↑(if p ∣ n + j then (1 : ℝ) else 0) : ℂ) =
          (if p ∣ n + j then (1 : ℂ) else 0) by split_ifs <;> simp]
        simp
        ring
      · simp [hj']

private lemma blockCorr_limit {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {a : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p, Tendsto (corr a p) (u : Filter ℕ) (𝓝 (c p))) (H : ℕ) (P : Finset ℕ) :
    Tendsto (fun X => blockCorr a H X P) u
      (𝓝 (((H / 2 : ℕ) : ℝ) * ∑ p ∈ P, c p)) := by
  have ht := tendsto_finsetSum P fun p _ => tendsto_finsetSum (Icc 1 (H / 2)) fun j _ =>
    shift_corr_limit hu (hc p) j
  simpa only [blockCorr, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum] using ht

private lemma limit_entropy_concentration {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {a H k : ℕ} (hH : 0 < H) (hk : 0 < k) {V : ℝ} (hV0 : 0 < V)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hpH : ∀ p ∈ P, p ≤ H)
    (hpa : ∀ p ∈ P, p * a ≤ H / 2)
    (hV : 144 * (H : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ V)
    {c : ℕ → ℝ} (hc : ∀ p, Tendsto (corr a p) (u : Filter ℕ) (𝓝 (c p)))
    {e₁ e₂ : ℝ}
    (he₁ : Tendsto (entropyRate liouvilleSign H) (u : Filter ℕ) (𝓝 e₁))
    (he₂ : Tendsto (entropyRate liouvilleSign (k * H)) (u : Filter ℕ) (𝓝 e₂)) :
    (((H / 2 : ℕ) : ℝ) * ∑ p ∈ P, c p) ^ 2 ≤
      4 * V * (H : ℝ) * (e₁ - e₂ + Real.log ((∏ p ∈ P, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ)) := by
  let : ∀ p : P, NeZero p.1 := fun p => ⟨(hP p p.2).ne_zero⟩
  obtain ⟨U, hU⟩ := entropyRate_step P hP liouvilleSign hH hk
  let A : ℝ := Real.log ((∏ p ∈ P, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ)
  let B : ℝ := 4 * V * (H : ℝ)
  have he := (entropyError_limit U H).mono_left hu
  have ht₁ := (blockCorr_limit hu hc H P).pow 2
  have ht₂ : Tendsto (fun X => B * (entropyRate liouvilleSign H X -
      entropyRate liouvilleSign (k * H) X + A + entropyError U H X)) u
      (𝓝 (B * (e₁ - e₂ + A))) := by
    simpa only [add_zero] using (((he₁.sub he₂).add_const A).add he).const_mul B
  apply le_of_tendsto_of_tendsto ht₁ ht₂
  filter_upwards [(eventually_ge_atTop 100).filter_mono hu] with X hX
  have h₁ := bilinear_decoupling_bound a H X signValue signValue_bound liouvilleSign hP hpH hV hX hV0
  change _ ≤ 4 * V * deficit P liouvilleSign H X at h₁
  rw [← blockCorr_eq a H X P hpa, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h₁
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h₂ : deficit P liouvilleSign H X ≤ (H : ℝ) * (entropyRate liouvilleSign H X -
      entropyRate liouvilleSign (k * H) X + A + entropyError U H X) := by
    rw [mul_comm, ← div_le_iff₀ hH']
    have hh := hU X hX
    change _ ≤ _ - _ + (A + _) at hh
    linarith
  refine h₁.trans ?_
  dsimp [B]
  rw [mul_assoc (4 * V)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private def blockLength (a r : ℕ) : ℕ := (2 * a) * 16 ^ (r + 1)

private lemma blockLength_step (a r t : ℕ) : blockLength a (r + t) = 16 ^ t * blockLength a r := by
  simp only [blockLength, show r + t + 1 = r + 1 + t by omega, pow_add]
  ring

private lemma entropy_monotone {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {a : ℕ} (ha : 0 < a)
    {e : ℕ → ℝ} (he : ∀ r, Tendsto (entropyRate liouvilleSign (blockLength a r)) (u : Filter ℕ) (𝓝 (e r))) :
    Antitone e := by
  intro r s hrs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
  let : ∀ p : (∅ : Finset ℕ), NeZero p.1 := fun p => (notMem_empty _ p.2).elim
  obtain ⟨U, hU⟩ := entropyRate_step ∅ (by simp) liouvilleSign
    (show 0 < blockLength a r by dsimp [blockLength]; positivity)
    (show 0 < (16 : ℕ) ^ t by positivity)
  have he₂ := he (r + t)
  rw [blockLength_step] at he₂
  have hlim : Tendsto (fun X => entropyRate liouvilleSign (blockLength a r) X +
      entropyError U (blockLength a r) X) (u : Filter ℕ) (𝓝 (e r)) := by
    simpa only [add_zero] using (he r).add ((entropyError_limit U _).mono_left hu)
  apply le_of_tendsto_of_tendsto he₂ hlim
  filter_upwards [(eventually_ge_atTop 100).filter_mono hu] with X hX
  have hh := hU X hX
  simp only [prod_empty, Nat.cast_one, Real.log_one, zero_div, zero_add] at hh
  have h₀ := div_nonneg (deficit_nonneg ∅ liouvilleSign (blockLength a r) hX)
    (Nat.cast_nonneg (α := ℝ) (blockLength a r))
  linarith

private lemma shell_limit_estimate {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {a : ℕ} (ha : 0 < a)
    {e c : ℕ → ℝ} (he : ∀ r, Tendsto (entropyRate liouvilleSign (blockLength a r)) (u : Filter ℕ) (𝓝 (e r)))
    (hc : ∀ p, Tendsto (corr a p) (u : Filter ℕ) (𝓝 (c p))) (r t : ℕ) (hr : 1 ≤ r) :
    (∑ p ∈ shell r, c p) ^ 2 ≤ (2359296 * (a : ℝ) / (r + 1)) *
      (e r - e (r + t) + 1 / (16 : ℝ) ^ t) := by
  set H := blockLength a r
  set k : ℕ := 16 ^ t
  set Y : ℕ := 16 ^ (r + 1)
  have hH' : H = 2 * (a * Y) := by dsimp [H, blockLength, Y]; ring
  have hhalf : H / 2 = a * Y := by rw [hH', Nat.mul_div_cancel_left _ (by decide)]
  have hH : 0 < H := by rw [hH']; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hY : (0 : ℝ) < Y := by dsimp [Y]; positivity
  have hH_R : (0 : ℝ) < H := by exact_mod_cast hH
  have hk_R : (0 : ℝ) < k := by exact_mod_cast hk
  have hH_eq : (H : ℝ) = 2 * ((a : ℝ) * (Y : ℝ)) := by exact_mod_cast hH'
  have hhalf_R : ((H / 2 : ℕ) : ℝ) = (H : ℝ) / 2 := by rw [hhalf, hH_eq, Nat.cast_mul]; ring
  let V : ℝ := 73728 * (2 * (a : ℝ)) * (H : ℝ) / (r + 1)
  have hV0 : 0 < V := by dsimp [V]; positivity
  have hpPrime : ∀ p ∈ shell r, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hpY : ∀ p ∈ shell r, p ≤ Y := fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hpa : ∀ p ∈ shell r, p * a ≤ H / 2 := by
    intro p hp
    rw [hhalf, mul_comm p a]
    exact Nat.mul_le_mul_left _ (hpY p hp)
  have hpH : ∀ p ∈ shell r, p ≤ H := by
    intro p hp
    exact (hpY p hp).trans (Nat.le_mul_of_pos_left Y (by positivity : 0 < 2 * a))
  have hV : 144 * (H : ℝ) ^ 2 * ∑ p ∈ shell r, (1 : ℝ) / (p : ℝ) ^ 2 ≤ V := by
    have hh := shell_inv_sq r hr
    rw [← show (Y : ℝ) = (16 : ℝ) ^ (r + 1) by simp [Y]] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    dsimp [V]
    rw [hH_eq]
    field_simp
    ring
  have he₂ := he (r + t)
  rw [blockLength_step] at he₂
  have hh := limit_entropy_concentration hu hH hk hV0 (shell r) hpPrime hpH hpa hV hc (he r) he₂
  rw [hhalf_R] at hh
  have hQ : Real.log ((∏ p ∈ shell r, p : ℕ) : ℝ) / ((k * H : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
    have hh := shell_log_prod r
    rw [← show (Y : ℝ) = (16 : ℝ) ^ (r + 1) by simp [Y]] at hh
    have hh' : Real.log ((∏ p ∈ shell r, p : ℕ) : ℝ) ≤ (H : ℝ) := by
      refine hh.trans ?_
      rw [hH_eq]
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hk_R]
    nlinarith
  have bound : ((H : ℝ) / 2) ^ 2 * (∑ p ∈ shell r, c p) ^ 2 ≤
      4 * V * (H : ℝ) * (e r - e (r + t) + 1 / (k : ℝ)) := by
    rw [← mul_pow]
    exact hh.trans (by gcongr)
  apply le_of_mul_le_mul_left _ (show 0 < ((H : ℝ) / 2) ^ 2 by positivity)
  refine bound.trans_eq ?_
  have hk_eq : (k : ℝ) = (16 : ℝ) ^ t := by simp [k]
  rw [hk_eq]
  dsimp [V]
  ring

/- ### Selection of a prime interval -/

private lemma sum_growth_band {m : ℕ → ℝ} {r₀ : ℕ}
    (hm : ∀ r, r₀ ≤ r → (1 : ℝ) / (32 * (r + 1)) ≤ m r)
    {s : ℕ} (hs₀ : r₀ ≤ s) (hs : 0 < s) (L : ℕ) :
    (L : ℝ) / 64 ≤ ∑ r ∈ Ico s (2 ^ L * s), m r := by
  have oneBand (w : ℕ) (hw₀ : r₀ ≤ w) (hw : 0 < w) :
      (1 : ℝ) / 64 ≤ ∑ r ∈ Ico w (2 * w), m r := by
    have hwR : (0 : ℝ) < w := by exact_mod_cast hw
    calc
      _ = ∑ _r ∈ Ico w (2 * w), (1 : ℝ) / (64 * (w : ℝ)) := by
        have hcard : (Ico w (2 * w)).card = w := by rw [Nat.card_Ico]; omega
        rw [sum_const, nsmul_eq_mul, hcard]
        field_simp
      _ ≤ _ := by
        refine sum_le_sum fun r hr => ?_
        have h := mem_Ico.mp hr
        refine (one_div_le_one_div_of_le (by positivity) ?_).trans (hm r (hw₀.trans h.1))
        have hh : (r : ℝ) + 1 ≤ 2 * (w : ℝ) := by exact_mod_cast (show r + 1 ≤ 2 * w by omega)
        linarith
  induction L with
  | zero => simp
  | succ L ih =>
    have h₁ : s ≤ 2 ^ L * s := Nat.le_mul_of_pos_left _ (by positivity)
    have h₂ : 2 ^ L * s ≤ 2 * (2 ^ L * s) := by omega
    rw [show 2 ^ (L + 1) * s = 2 * (2 ^ L * s) by rw [pow_succ]; ring,
      ← sum_Ico_consecutive m h₁ h₂]
    have h := oneBand (2 ^ L * s) (hs₀.trans h₁) (hs.trans_le h₁)
    push_cast
    linarith

private lemma sum_entropy_drop (e : ℕ → ℝ) (he : Antitone e) {s y : ℕ}
    (hsy : s ≤ y) (t : ℕ) :
    ∑ r ∈ Ico s y, (e r - e (r + t)) ≤ (t : ℝ) * (e s - e (y + t)) := by
  have h₁ := sum_Ico_consecutive e hsy (Nat.le_add_right y t)
  have h₂ := sum_Ico_consecutive e (Nat.le_add_right s t) (Nat.add_le_add_right hsy t)
  rw [sum_sub_distrib, sum_Ico_add']
  have heq : (∑ r ∈ Ico s y, e r) - (∑ r ∈ Ico (s + t) (y + t), e r) =
      ∑ i ∈ range t, (e (i + s) - e (i + y)) := by
    rw [sum_sub_distrib, ← Nat.Ico_zero_eq_range, sum_Ico_add', sum_Ico_add']
    simp only [zero_add, add_comm t]
    linarith
  rw [heq]
  calc
    _ ≤ ∑ _r ∈ range t, (e s - e (y + t)) := by
      refine sum_le_sum fun i hi => sub_le_sub (he (by omega)) (he ?_)
      have := mem_range.mp hi
      omega
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

private lemma find_small_drop {e : ℕ → ℝ} (he : Antitone e) (he₀ : ∀ j, 0 ≤ e j)
    {s t : ℕ → ℕ} (hs : Monotone s) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (ht : ∀ j, (t j : ℝ) ≤ K * (j + 1)) :
    ∃ j, (t j : ℝ) * (e (s j) - e (s (j + 1))) ≤ δ := by
  by_contra! h
  have hh (j : ℕ) : (δ / K) * (1 / (j + 1 : ℝ)) ≤ e (s j) - e (s (j + 1)) := by
    have h₀ : 0 ≤ e (s j) - e (s (j + 1)) := sub_nonneg.mpr (he (hs (by omega)))
    have hh := (h j).le.trans (mul_le_mul_of_nonneg_right (ht j) h₀)
    rw [one_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    simpa only [mul_comm (e (s j) - e (s (j + 1)))] using hh
  have hunbounded :
      Tendsto (fun n => (δ / K) * ∑ j ∈ range n, (1 / (j + 1 : ℝ))) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hδ hK)
  obtain ⟨n, hn⟩ := (hunbounded.eventually_gt_atTop (e (s 0))).exists
  have hsum := sum_le_sum (s := range n) (fun j _ => hh j)
  have htel : ∑ j ∈ range n, (e (s j) - e (s (j + 1))) = e (s 0) - e (s n) := by
    exact sum_range_sub' (e ∘ s) n
  rw [← mul_sum, htel] at hsum
  linarith [he₀ (s n)]

private lemma two_mul_le_two_pow (x : ℕ) (hx : 1 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : x = 0
    · simp [h]
    · have h' := ih (by omega)
      rw [pow_succ]
      omega

/-- Summing the shell bounds over bands of comparable logarithmic scales costs
only a harmonic share of the total available entropy drop. -/
private lemma select_band (m b e : ℕ → ℝ) {r₀ : ℕ} {C H₀ η : ℝ}
    (hC : 0 < C) (hH₀ : 0 < H₀) (hη : 0 < η)
    (hm : ∀ r, r₀ ≤ r → (1 : ℝ) / (32 * (r + 1)) ≤ m r)
    (he₀ : ∀ r, 0 ≤ e r) (he : Antitone e)
    (hb : ∀ r, r₀ ≤ r → ∀ t,
      b r ^ 2 ≤ C / (r + 1) * (e r - e (r + t) + 1 / (16 : ℝ) ^ t)) :
    ∃ s y : ℕ, r₀ ≤ s ∧ s ≤ y ∧
      H₀ ≤ ∑ r ∈ Ico s y, m r ∧ ∑ r ∈ Ico s y, b r < η * H₀ := by
  obtain ⟨L, hL⟩ := exists_nat_ge (64 * H₀)
  let B : ℕ := 2 ^ L
  let δ : ℝ := (η * H₀) ^ 2 / (4 * (B : ℝ) * C)
  have hδ : 0 < δ := by dsimp [δ, B]; positivity
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  let M := max (max r₀ M₀) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM_r : r₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hsmall : 1 / (2 : ℝ) ^ M ≤ δ := by
    have h := hM₀.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      ((le_max_right r₀ M₀).trans (le_max_left _ _) : M₀ ≤ M))
    rw [div_le_iff₀ hδ] at h
    rw [div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using h
  let z (j : ℕ) := M + (L + 1) * j
  let s (j : ℕ) := 2 ^ z j
  let x (j : ℕ) := z j + L
  let y (j : ℕ) := 2 ^ x j
  let t (j : ℕ) := 2 * x j
  let K : ℝ := 2 * ((M : ℝ) + (L : ℝ) + ((L : ℝ) + 1))
  have hs : Monotone s := by
    intro i j hij
    exact Nat.pow_le_pow_right (by decide) (by dsimp [z]; gcongr)
  have hK : 0 < K := by dsimp [K]; positivity
  have ht (j : ℕ) : (t j : ℝ) ≤ K * (j + 1) := by
    dsimp [t, x, z, K]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) L,
      Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨j, hj⟩ := find_small_drop he he₀ hs hK hδ ht
  have hsy : y j = B * s j := by simp [y, x, B, s, pow_add, mul_comm]
  have hspos : 0 < s j := by dsimp [s]; positivity
  have hsle : s j ≤ y j := by rw [hsy]; apply Nat.le_mul_of_pos_left; dsimp [B]; positivity
  have hR : r₀ ≤ s j := by
    exact hM_r.trans ((Nat.le_add_right M ((L + 1) * j)).trans
      (Nat.lt_two_pow_self (n := z j)).le)
  have hnext : s (j + 1) = 2 * y j := by
    have hz : z (j + 1) = x j + 1 := by dsimp [z, x]; ring
    simp [s, y, hz, pow_succ, mul_comm]
  have ht_le : t j ≤ y j := two_mul_le_two_pow _ (by dsimp [x, z]; omega)
  have hj' : (t j : ℝ) * (e (s j) - e (y j + t j)) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (he ?_) _) (by positivity)).trans hj
    rw [hnext]
    omega
  have hm' : H₀ ≤ ∑ r ∈ Ico (s j) (y j), m r := by
    rw [hsy]
    exact (by linarith : H₀ ≤ (L : ℝ) / 64).trans (sum_growth_band hm hR hspos L)
  set I := Ico (s j) (y j)
  have hsR : (0 : ℝ) < s j := by exact_mod_cast hspos
  have hyR : (0 : ℝ) < y j := by dsimp [y]; positivity
  have hcard : (I.card : ℝ) ≤ y j := by
    dsimp [I]
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le (y j) (s j)
  have hpow : (y j : ℝ) ^ 2 ≤ (16 : ℝ) ^ t j := by
    have h : (y j : ℝ) = (2 : ℝ) ^ x j := by simp [y]
    rw [h, ← pow_mul, mul_comm (x j) 2]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) (t j)
  have hsM : (2 : ℝ) ^ M ≤ y j := by
    rw [show (y j : ℝ) = (2 : ℝ) ^ x j by simp [y]]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [x, z]; omega)
  have hcard_small : (I.card : ℝ) / (16 : ℝ) ^ t j ≤ δ := by
    calc
      _ ≤ (y j : ℝ) / (16 : ℝ) ^ t j := div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ (y j : ℝ) / (y j : ℝ) ^ 2 := div_le_div_of_nonneg_left hyR.le (by positivity) hpow
      _ = 1 / (y j : ℝ) := by field_simp
      _ ≤ 1 / (2 : ℝ) ^ M := one_div_le_one_div_of_le (by positivity) hsM
      _ ≤ δ := hsmall
  let D (r : ℕ) := e r - e (r + t j) + 1 / (16 : ℝ) ^ t j
  have hD₀ (r : ℕ) : 0 ≤ D r :=
    add_nonneg (sub_nonneg.mpr (he (Nat.le_add_right r _))) (by positivity)
  have hD : ∑ r ∈ I, D r ≤ 2 * δ := by
    dsimp [D]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
    have hh := (sum_entropy_drop e he hsle (t j)).trans hj'
    change ∑ r ∈ I, _ ≤ δ at hh
    linarith
  have hb' (r : ℕ) (hr : r ∈ I) : b r ^ 2 ≤ C / (s j : ℝ) * D r := by
    have h := (mem_Ico.mp hr).1
    refine (hb r (hR.trans h) (t j)).trans ?_
    have h' : (s j : ℝ) ≤ r + 1 := by exact_mod_cast h.trans (Nat.le_succ r)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le hsR h') (hD₀ r)
  have h_sq : (∑ r ∈ I, b r) ^ 2 ≤ (η * H₀) ^ 2 / 2 := by
    calc
      _ ≤ (I.card : ℝ) * ∑ r ∈ I, b r ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (y j : ℝ) * ∑ r ∈ I, C / (s j : ℝ) * D r := by
        exact mul_le_mul hcard (sum_le_sum hb') (sum_nonneg (fun _ _ => sq_nonneg _)) hyR.le
      _ = ((B : ℝ) * C) * ∑ r ∈ I, D r := by
        rw [← mul_sum, hsy, Nat.cast_mul]
        field_simp
      _ ≤ ((B : ℝ) * C) * (2 * δ) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by
        have hB : (B : ℝ) ≠ 0 := by dsimp [B]; positivity
        dsimp [δ]
        field_simp [hB, hC.ne']
        ring
  change _ ≤ ∑ r ∈ I, m r at hm'
  refine ⟨s j, y j, hR, hsle, hm', ?_⟩
  have hh : (∑ r ∈ I, b r) ^ 2 < (η * H₀) ^ 2 :=
    h_sq.trans_lt (by nlinarith [mul_pos hη hH₀])
  exact lt_of_not_ge (fun h => (not_le_of_gt hh) (sq_le_sq' (by linarith [mul_pos hη hH₀]) h))

private def intervalPrimes (q : ℕ × ℕ) : Finset ℕ := (Icc q.1 q.2).filter Nat.Prime

/-- If every finite family fails, one can take a common ultrafilter along which
every fixed eligible prime interval has large divisibility error. -/
private lemma finite_intervals (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η)
    (W₀ : ℕ) {H₀ : ℝ} (hH₀ : 0 < H₀) :
    ∃ F : Finset (ℕ × ℕ),
      (∀ q ∈ F, W₀ ≤ q.1 ∧ H₀ ≤ mass (intervalPrimes q)) ∧
      ∀ᶠ X : ℕ in atTop, ∃ q ∈ F,
        |∑ p ∈ intervalPrimes q, corr a p X| ≤ η * mass (intervalPrimes q) := by
  let valid (q : ℕ × ℕ) := W₀ ≤ q.1 ∧ H₀ ≤ mass (intervalPrimes q)
  let family (R : ℕ) : Finset (ℕ × ℕ) := ((range R) ×ˢ (range R)).filter valid
  by_contra h
  have hbad (R : ℕ) : ∃ X : ℕ, R ≤ X ∧ ∀ q ∈ family R,
      η * mass (intervalPrimes q) < |∑ p ∈ intervalPrimes q, corr a p X| := by
    have hn : ¬∀ᶠ X : ℕ in atTop, ∃ q ∈ family R,
        |∑ p ∈ intervalPrimes q, corr a p X| ≤ η * mass (intervalPrimes q) :=
      fun hh => h ⟨family R, fun q hq => (mem_filter.mp hq).2, hh⟩
    have hf : ∃ᶠ X : ℕ in atTop, ∀ q ∈ family R,
        η * mass (intervalPrimes q) < |∑ p ∈ intervalPrimes q, corr a p X| := by
      intro hf
      apply hn
      filter_upwards [hf] with X hX
      by_contra hnone
      apply hX
      intro q hq
      exact lt_of_not_ge fun hsmall => hnone ⟨q, hq, hsmall⟩
    obtain ⟨X, hX, hR⟩ := (hf.and_eventually (eventually_ge_atTop R)).exists
    exact ⟨X, hR, hX⟩
  choose X hXge hXbad using hbad
  obtain ⟨v, hv⟩ := exists_ultrafilter_le (f := atTop (α := ℕ))
  let u := v.map X
  have hu : (u : Filter ℕ) ≤ atTop := (tendsto_atTop_mono hXge tendsto_id).mono_left hv
  have h100 := (eventually_ge_atTop (100 : ℕ)).filter_mono hu
  have hcExist (p : ℕ) : ∃ c ∈ Set.Icc (-2 : ℝ) 2, Tendsto (corr a p) (u : Filter ℕ) (𝓝 c) :=
    bounded_ultralimit u _ (h100.mono fun _ hN => abs_le.mp (corr_abs_le a p hN))
  choose c _ hc using hcExist
  have heExist (r : ℕ) : ∃ e ∈ Set.Icc (0 : ℝ) (Real.log 2),
      Tendsto (entropyRate liouvilleSign (blockLength a r)) (u : Filter ℕ) (𝓝 e) := by
    refine bounded_ultralimit u _ (h100.mono fun _ hN => entropyRate_mem _ ?_ hN)
    have hpos : 0 < blockLength a r := by dsimp [blockLength]; positivity
    exact hpos.ne'
  choose e he' he using heExist
  obtain ⟨rmin, hrmin⟩ := eventually_atTop.mp shell_mass_lower
  let r₀ := max (max rmin W₀) 1
  have hrmin' : rmin ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hW : W₀ ≤ r₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h1 : 1 ≤ r₀ := le_max_right _ _
  obtain ⟨s, y, hs, hsy, hmass, hsmall⟩ := select_band (mass ∘ shell)
    (fun r => |∑ p ∈ shell r, c p|) e
    (show 0 < 2359296 * (a : ℝ) by positivity) hH₀ hη
    (fun r hr => hrmin r (hrmin'.trans hr))
    (fun r => (he' r).1) (entropy_monotone hu ha he) (fun r hr t => by
      rw [sq_abs]
      exact shell_limit_estimate hu ha he hc r t (h1.trans hr))
  let q : ℕ × ℕ := (16 ^ s + 1, 16 ^ y)
  have hqP : intervalPrimes q = primeInterval (16 ^ s) (16 ^ y) := by
    ext p
    simp only [intervalPrimes, primeInterval, q, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨hp₁, hp₂⟩, hp⟩ <;> exact ⟨⟨by omega, hp₂⟩, hp⟩
  have hq : valid q := by
    refine ⟨?_, ?_⟩
    · change W₀ ≤ 16 ^ s + 1
      have hs' : s < (2 : ℕ) ^ s := Nat.lt_two_pow_self
      have hpow : (2 : ℕ) ^ s ≤ 16 ^ s := Nat.pow_le_pow_left (by decide) _
      omega
    · rw [hqP, mass, ← sum_shells _ hsy]
      exact hmass
  have hcsmall : |∑ p ∈ intervalPrimes q, c p| < η * H₀ := by
    rw [hqP, ← sum_shells _ hsy]
    exact (abs_sum_le_sum_abs _ _).trans_lt hsmall
  have hineq : ∀ᶠ N in (u : Filter ℕ),
      η * mass (intervalPrimes q) ≤ |∑ p ∈ intervalPrimes q, corr a p N| := by
    change ∀ᶠ R in (v : Filter ℕ),
      η * mass (intervalPrimes q) ≤ |∑ p ∈ intervalPrimes q, corr a p (X R)|
    filter_upwards [(eventually_gt_atTop (max q.1 q.2)).filter_mono hv] with R hR
    apply (hXbad R q ?_).le
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((le_max_left _ _).trans_lt hR),
      mem_range.mpr ((le_max_right _ _).trans_lt hR)⟩, hq⟩
  have hcLarge := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_finsetSum (intervalPrimes q) (fun p _ => hc p)).abs hineq
  exact (not_le_of_gt hcsmall) ((mul_le_mul_of_nonneg_left hq.2 hη.le).trans hcLarge)

end ChowlaR3H1

open ChowlaR3H1 in
theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3.H1 := by
  intro a ha ε hε W₀ H₀ hH₀
  obtain ⟨F, hF, hev⟩ := finite_intervals a (by omega) (show 0 < ε / 2 by positivity) W₀ hH₀
  refine ⟨F, hF, ?_⟩
  filter_upwards [hev, weight_le_two_log, eventually_ge_atTop (100 : ℕ)] with N hN hlog hlarge
  obtain ⟨q, hq, hsmall⟩ := hN
  refine ⟨q, hq, ?_⟩
  change |∑ n ∈ Icc 1 N, _ * ∑ p ∈ intervalPrimes q, _| ≤
    ε * mass (intervalPrimes q) * Real.log (N : ℝ)
  rw [← log_corr_identity, abs_mul, abs_of_nonneg (zero_le_one.trans (logWeightSum_ge_one hlarge))]
  have hm := hF q hq
  calc
    _ ≤ logWeightSum N * ((ε / 2) * mass (intervalPrimes q)) :=
      mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans (logWeightSum_ge_one hlarge))
    _ ≤ (2 * Real.log (N : ℝ)) * ((ε / 2) * mass (intervalPrimes q)) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (by positivity) (hH₀.le.trans hm.2))
    _ = _ := by ring
