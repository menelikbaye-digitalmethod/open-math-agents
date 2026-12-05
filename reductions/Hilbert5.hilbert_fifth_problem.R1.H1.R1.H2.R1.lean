import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1
import Mathlib

/-!
# Reduction of `Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2`

The step has two parts. The first, that a group with a Lie group presentation has no small subgroups,
is proved here in `main`:

* in the chart `φ` at `1`, the product `F (u, v) = φ (φ.symm u * φ.symm v)` is differentiable at
  `(φ 1, φ 1)` and satisfies `F (u, φ 1) = u`, `F (φ 1, v) = v`, so the squaring map `u ↦ F (u, u)`
  has derivative `2 • id` at `φ 1` (`hasFDerivAt_diag_of_unit`);
* hence squaring multiplies the distance to `φ 1` by at least `3 / 2` on a small ball
  (`expand_of_hasFDerivAt_two`), and the powers `g ^ 2 ^ k` of any `g ≠ 1` leave that ball
  (`lie_no_small_powers`).

The second part, about two compact normal subgroups `K₂ ≤ K₁` with Lie quotients, is split into its
two claims:

1. (`H1`) the dimension of `H ⧸ K₁` is at most the dimension of `H ⧸ K₂`;
2. (`H2`) if the dimensions are equal, then `K₁ ⧸ K₂` is finite.
-/

-- Reduction Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1 of Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2
-- Credit: @gblacher2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff Pointwise Classical

noncomputable section

namespace OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1

/- ### Lie groups have no small subgroups -/

/-- If `F (u, x₀) = u` and `F (x₀, v) = v` near `x₀` and `F` is differentiable at `(x₀, x₀)`,
then `u ↦ F (u, u)` has derivative `2 • id` at `x₀`. -/
lemma hasFDerivAt_diag_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × E → E} {x₀ : E} (hF : DifferentiableAt ℝ F (x₀, x₀))
    (hl : ∀ᶠ u in 𝓝 x₀, F (u, x₀) = u) (hr : ∀ᶠ v in 𝓝 x₀, F (x₀, v) = v) :
    HasFDerivAt (fun u => F (u, u))
      (ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E) x₀ := by
  obtain ⟨D, hD⟩ := hF
  have hl' : (fun u : E => F (u, x₀)) =ᶠ[𝓝 x₀] id := hl
  have hr' : (fun v : E => F (x₀, v)) =ᶠ[𝓝 x₀] id := hr
  have c1 : HasFDerivAt (fun u : E => F (u, x₀)) (D.comp (ContinuousLinearMap.inl ℝ E E)) x₀ :=
    HasFDerivAt.comp x₀ (f := fun e : E => (e, x₀)) hD (hasFDerivAt_prodMk_left x₀ x₀)
  have c2 : HasFDerivAt (fun v : E => F (x₀, v)) (D.comp (ContinuousLinearMap.inr ℝ E E)) x₀ :=
    HasFDerivAt.comp x₀ (f := fun e : E => (x₀, e)) hD (hasFDerivAt_prodMk_right x₀ x₀)
  have h1 : D.comp (ContinuousLinearMap.inl ℝ E E) = ContinuousLinearMap.id ℝ E :=
    c1.unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq hl')
  have h2 : D.comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E :=
    c2.unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq hr')
  have h3 : HasFDerivAt (fun u : E => F (u, u))
      (D.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) x₀ :=
    HasFDerivAt.comp x₀ (f := fun e : E => (e, e)) hD
      ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_id x₀))
  have h4 : D.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) =
      ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E := by
    ext v
    have e1 := congrArg (fun T : E →L[ℝ] E => T v) h1
    have e2 := congrArg (fun T : E →L[ℝ] E => T v) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] at e1 e2
    have e3 : ((v, v) : E × E) = (v, 0) + (0, v) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply]
    rw [e3, map_add, e1, e2]
  rw [h4] at h3
  exact h3

/-- A map with derivative `2 • id` at `x₀` expands distances to `x₀` by `3 / 2` near `x₀`. -/
lemma expand_of_hasFDerivAt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → E} {x₀ : E}
    (hs : HasFDerivAt s (ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E) x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, dist u x₀ < r → 3 / 2 * ‖u - x₀‖ ≤ ‖s u - s x₀‖ := by
  have h := hs.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, fun u hu => ?_⟩
  have h1 := hball hu
  simp only [add_apply, ContinuousLinearMap.id_apply] at h1
  have h2 : ‖(u - x₀) + (u - x₀)‖ = 2 * ‖u - x₀‖ := by
    rw [← two_smul ℝ (u - x₀), norm_smul]; simp
  have h3 : ‖(u - x₀) + (u - x₀)‖ ≤ ‖s u - s x₀‖ + ‖s u - s x₀ - ((u - x₀) + (u - x₀))‖ := by
    have := norm_sub_le (s u - s x₀) (s u - s x₀ - ((u - x₀) + (u - x₀)))
    simpa using this
  linarith

/-- In the chart at `1`, multiplication of a Lie group is differentiable at `(φ 1, φ 1)`. -/
lemma chart_mul_differentiableAt {d : ℕ} {L : Type} [TopologicalSpace L] [Group L]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ω L] :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        chartAt (EuclideanSpace ℝ (Fin d)) (1 : L)
          ((chartAt (EuclideanSpace ℝ (Fin d)) (1 : L)).symm p.1 *
            (chartAt (EuclideanSpace ℝ (Fin d)) (1 : L)).symm p.2))
      (chartAt (EuclideanSpace ℝ (Fin d)) (1 : L) 1, chartAt (EuclideanSpace ℝ (Fin d)) (1 : L) 1) := by
  have h := (contMDiff_mul (𝓡 d) ω (G := L)) ((1 : L), (1 : L))
  rw [contMDiffAt_iff] at h
  have h2 := (h.2.contDiffAt (by simp)).differentiableAt (by simp)
  simp only [mul_one] at h2
  exact h2

/-- A Lie group has a neighbourhood of `1` containing no non-trivial cyclic subsemigroup. -/
lemma lie_no_small_powers {d : ℕ} {L : Type} [TopologicalSpace L] [Group L]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ω L] :
    ∃ W : Set L, W ∈ 𝓝 (1 : L) ∧ ∀ g : L, (∀ n : ℕ, g ^ n ∈ W) → g = 1 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin d)) (1 : L) with hφ
  set x₀ := φ 1 with hx₀
  have h1s : (1 : L) ∈ φ.source := mem_chart_source _ 1
  have hx₀t : x₀ ∈ φ.target := φ.map_source h1s
  have hsymm : φ.symm x₀ = 1 := φ.left_inv h1s
  have hl : ∀ᶠ u in 𝓝 x₀, φ (φ.symm u * φ.symm x₀) = u := by
    filter_upwards [φ.open_target.mem_nhds hx₀t] with u hu
    rw [hsymm, mul_one, φ.right_inv hu]
  have hr : ∀ᶠ v in 𝓝 x₀, φ (φ.symm x₀ * φ.symm v) = v := by
    filter_upwards [φ.open_target.mem_nhds hx₀t] with v hv
    rw [hsymm, one_mul, φ.right_inv hv]
  have hs := hasFDerivAt_diag_of_unit
    (F := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => φ (φ.symm p.1 * φ.symm p.2))
    (x₀ := x₀) chart_mul_differentiableAt hl hr
  obtain ⟨r, hr0, hexp⟩ := expand_of_hasFDerivAt_two hs
  have hs0 : φ (φ.symm x₀ * φ.symm x₀) = x₀ := by rw [hsymm, mul_one]
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball x₀ r, ?_, ?_⟩
  · exact Filter.inter_mem (φ.open_source.mem_nhds h1s)
      ((φ.continuousAt h1s).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
  · intro g hg
    by_contra hne
    have hg1 : g ∈ φ.source := by simpa using (hg 1).1
    have hpos : 0 < ‖φ g - x₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun h => hne (φ.injOn hg1 h1s h)
    have hgrow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖φ g - x₀‖ ≤ ‖φ (g ^ 2 ^ k) - x₀‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hg (2 ^ k)
        have hstep := hexp (φ (g ^ 2 ^ k)) hk.2
        have e : φ (φ.symm (φ (g ^ 2 ^ k)) * φ.symm (φ (g ^ 2 ^ k))) = φ (g ^ 2 ^ (k + 1)) := by
          rw [φ.left_inv hk.1, ← pow_two, ← pow_mul, ← pow_succ]
        simp only [hs0] at hstep
        rw [e] at hstep
        calc (3 / 2 : ℝ) ^ (k + 1) * ‖φ g - x₀‖ = 3 / 2 * ((3 / 2 : ℝ) ^ k * ‖φ g - x₀‖) := by ring
          _ ≤ 3 / 2 * ‖φ (g ^ 2 ^ k) - x₀‖ := by gcongr
          _ ≤ _ := hstep
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ‖φ g - x₀‖) (show (1 : ℝ) < 3 / 2 by norm_num)
    have h1 := hgrow k
    have h2 : ‖φ (g ^ 2 ^ k) - x₀‖ < r := by
      have := (hg (2 ^ k)).2
      rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    have h3 : r < (3 / 2 : ℝ) ^ k * ‖φ g - x₀‖ := by
      rwa [div_lt_iff₀ hpos] at hk
    linarith

/- ### Hypotheses -/

/-- **Hypothesis 1 (monotonicity of the dimension)**: for compact normal subgroups `K₂ ≤ K₁` of a
connected Hausdorff topological group whose quotients are Lie groups of dimensions `d₁` and `d₂`,
`d₁ ≤ d₂`. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ConnectedSpace H] (K₁ K₂ : Subgroup H) [K₁.Normal] [K₂.Normal],
    IsCompact (K₁ : Set H) → IsCompact (K₂ : Set H) → K₂ ≤ K₁ →
    ∀ (d₁ d₂ : ℕ), Nonempty (LieGroupPresentation (H ⧸ K₁) d₁) →
      Nonempty (LieGroupPresentation (H ⧸ K₂) d₂) → d₁ ≤ d₂

/-- **Hypothesis 2 (equal dimensions give a finite kernel)**: in the same situation, if `d₁ = d₂`
then `K₁ ⧸ K₂` is finite. -/
def H2 : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ConnectedSpace H] (K₁ K₂ : Subgroup H) [K₁.Normal] [K₂.Normal],
    IsCompact (K₁ : Set H) → IsCompact (K₂ : Set H) → K₂ ≤ K₁ →
    ∀ (d₁ d₂ : ℕ), Nonempty (LieGroupPresentation (H ⧸ K₁) d₁) →
      Nonempty (LieGroupPresentation (H ⧸ K₂) d₂) →
      d₁ = d₂ → Finite (K₁ ⧸ K₂.subgroupOf K₁)

/- ### Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1.H2 := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro d G _ _ hp
    obtain ⟨p⟩ := hp
    letI := p.topologicalSpace
    letI := p.group
    letI := p.chartedSpace
    haveI := p.lieGroup
    obtain ⟨W, hW, hpow⟩ := lie_no_small_powers (d := d) (L := p.carrier)
    refine ⟨p.equiv ⁻¹' W, ?_, ?_⟩
    · have hc : ContinuousAt p.equiv 1 := p.equiv.continuous.continuousAt
      exact hc.preimage_mem_nhds (by rwa [map_one])
    · intro M hM
      refine (Subgroup.eq_bot_iff_forall M).mpr fun g hg => ?_
      have h1' : p.equiv g = 1 := hpow (p.equiv g) fun n => by
        have := hM (M.pow_mem hg n)
        rwa [Set.mem_preimage, map_pow] at this
      exact (EmbeddingLike.map_eq_one_iff (f := p.equiv)).mp h1'
  · intro H _ _ _ _ _ K₁ K₂ _ _ hK₁ hK₂ hle d₁ d₂ p₁ p₂
    exact ⟨h1 H K₁ K₂ hK₁ hK₂ hle d₁ d₂ p₁ p₂, h2 H K₁ K₂ hK₁ hK₂ hle d₁ d₂ p₁ p₂⟩

end OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1
