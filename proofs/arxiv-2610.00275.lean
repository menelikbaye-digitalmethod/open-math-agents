import OMAStatements.S_arxiv_2610_00275

namespace OMA.P_arxiv_2610_00275

open OMA.S_arxiv_2610_00275

theorem part1 (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (H δ : ℝ) (hH : 0 ≤ H)
    (hL : ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ≤ goldsteinResidual f δ x + H * δ := by
  have hsub : goldstein f δ x ⊆ Metric.closedBall (gradient f x) (H * δ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    rw [norm_sub_rev]
    exact (hL x y).trans (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hy hH)
  have hne : (goldstein f δ x).Nonempty :=
    ⟨gradient f x, subset_closure (subset_convexHull ℝ _
      ⟨x, Metric.mem_closedBall_self hδ.le, rfl⟩)⟩
  have : ‖gradient f x‖ - H * δ ≤ goldsteinResidual f δ x := by
    rw [goldsteinResidual, Metric.le_infDist hne]
    intro g hg
    have h1 := hsub hg
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [dist_zero_left]
    have h2 : ‖gradient f x‖ ≤ ‖g‖ + ‖g - gradient f x‖ := by
      have := norm_sub_le g (g - gradient f x)
      simpa using this
    linarith
  linarith

theorem part2 (d : ℕ) (L₀ ε Δ R δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (hε : 0 < ε) (hL : ε < L₀) (hR : 0 < R) (hRΔ : R < Δ / ε) (hδ : 0 < δ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 f ∧
      (∀ H : ℝ, 0 < H → ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖) ∧
      (∀ x y, |f x - f y| ≤ L₀ * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall x₀ R, f x₀ - f x ≤ Δ) ∧
      ∀ x, ε < goldsteinResidual f δ x ∧ ε < ‖gradient f x‖ := by
  set a : ℝ := min L₀ (Δ / R) with ha
  have hεR : ε < Δ / R := by
    rw [lt_div_iff₀ hR]
    rw [lt_div_iff₀ hε] at hRΔ
    linarith
  have haε : ε < a := lt_min hL hεR
  have ha0 : 0 < a := hε.trans haε
  have haL : a ≤ L₀ := min_le_left _ _
  have haR : a * R ≤ Δ := by
    have : a ≤ Δ / R := min_le_right _ _
    rwa [le_div_iff₀ hR] at this
  set v : EuclideanSpace ℝ (Fin d) := a • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with hv
  have hvn : ‖v‖ = a := by
    simp [hv, norm_smul, abs_of_pos ha0]
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => inner ℝ v (x - x₀) with hf
  have hgrad : ∀ x, HasGradientAt f v x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have h2 : HasFDerivAt f ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ _)) x :=
      ((innerSL ℝ v).hasFDerivAt (x := x - x₀)).comp x h1
    exact h2.congr_fderiv (by ext w; simp)
  have hg : ∀ x, gradient f x = v := fun x => (hgrad x).gradient
  have hG : ∀ x, goldstein f δ x = {v} := by
    intro x
    have : gradient f '' Metric.closedBall x δ = {v} := by
      ext z
      constructor
      · rintro ⟨y, _, rfl⟩
        exact hg y
      · rintro rfl
        exact ⟨x, Metric.mem_closedBall_self hδ.le, hg x⟩
    rw [goldstein, this, convexHull_singleton, closure_singleton]
  have hsub : ∀ x y, f x - f y = inner ℝ v (x - y) := by
    intro x y
    simp only [hf]
    rw [← inner_sub_right]
    congr 1
    abel
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · have : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) => innerSL ℝ v (x - x₀)) :=
      (innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)
    simpa [hf] using this
  · intro H hH x y
    rw [hg, hg, sub_self, norm_zero]
    positivity
  · intro x y
    rw [hsub]
    calc |inner ℝ v (x - y)| ≤ ‖v‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ ≤ L₀ * ‖x - y‖ := by
        rw [hvn]; exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)
  · intro x hx
    rw [hsub]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    calc inner ℝ v (x₀ - x) ≤ ‖v‖ * ‖x₀ - x‖ := real_inner_le_norm _ _
      _ ≤ a * R := by
        rw [hvn, norm_sub_rev]; exact mul_le_mul_of_nonneg_left hx ha0.le
      _ ≤ Δ := haR
  · intro x
    refine ⟨?_, by rw [hg, hvn]; exact haε⟩
    rw [goldsteinResidual, hG, Metric.infDist_singleton, dist_zero_left, hvn]
    exact haε

end OMA.P_arxiv_2610_00275

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00275.main :=
  ⟨fun d f H δ _ hH hL hδ x => OMA.P_arxiv_2610_00275.part1 d f H δ hH hL hδ x,
   fun d L₀ ε Δ R δ x₀ hd hε hL hR hRΔ hδ =>
    OMA.P_arxiv_2610_00275.part2 d L₀ ε Δ R δ x₀ hd hε hL hR hRΔ hδ⟩
