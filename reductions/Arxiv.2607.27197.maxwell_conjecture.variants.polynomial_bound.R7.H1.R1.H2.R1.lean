import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1

/-! A right-sided secant lower bound for the second derivative forces the third
derivative to diverge wherever the primitive is three times differentiable. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1

open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The primitive is three times continuously differentiable on some open
interval immediately to the right of every critical value. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
      ContDiffOn ℝ 3 I (Ioo (potential q a x) b)

/-- The secant slopes of the second derivative uniformly exceed any given
lower bound in a sufficiently small right interval at each critical value. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let F := deriv (deriv I)
    ∀ x ∈ equilibria q a, ∀ K : ℝ, ∃ b : ℝ, potential q a x < b ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b →
        K * (v - u) ≤ F v - F u

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H2 := by
  intro hSmooth hSecant n hn q a ha hq htotal hmorse hdistinct
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let F := deriv (deriv I)
  change ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
    ContinuousOn (deriv F) (Ioc (potential q a x) b) ∧
    Tendsto (deriv F) (𝓝[Ioi (potential q a x)] (potential q a x)) atTop
  intro x hx
  let c := potential q a x
  obtain ⟨b, hcb, hI⟩ := hSmooth n hn q a ha hq htotal hmorse hdistinct x hx
  have hI' : ContDiffOn ℝ 2 (deriv I) (Ioo c b) :=
    hI.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF : ContDiffOn ℝ 1 F (Ioo c b) :=
    hI'.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF' : ContinuousOn (deriv F) (Ioo c b) :=
    hF.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  let d := (c + b) / 2
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [c, d]; linarith
  refine ⟨d, hcd, hF'.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hdb⟩), ?_⟩
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨b', hcb', hsec⟩ := hSecant n hn q a ha hq htotal hmorse hdistinct x hx K
  let G (t : ℝ) := F t - K * t
  have hG : MonotoneOn G (Ioo c (min b b')) := by
    intro u hu v hv huv
    rcases huv.lt_or_eq with huv | rfl
    · have h := hsec u v hu.1 huv (hv.2.trans_le (min_le_right _ _))
      dsimp [G]
      linarith
    · exact le_rfl
  filter_upwards [Ioo_mem_nhdsGT (lt_min hcb hcb')] with t ht
  have ht' : t ∈ Ioo c b := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hdF : DifferentiableAt ℝ F t :=
    (hF.differentiableOn (by norm_num) t ht').differentiableAt (isOpen_Ioo.mem_nhds ht')
  have hdG : HasDerivAt G (deriv F t - K) t := by
    exact hdF.hasDerivAt.fun_sub (hasDerivAt_const_mul K)
  have hnonneg : 0 ≤ derivWithin G (Ioo c (min b b')) t := hG.derivWithin_nonneg
  rwa [derivWithin_of_isOpen isOpen_Ioo ht, hdG.deriv, sub_nonneg] at hnonneg

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1
