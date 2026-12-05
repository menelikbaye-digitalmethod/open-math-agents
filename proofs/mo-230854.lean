import OMAStatements.S_mo_230854

open Set Topology
open scoped BoundedContinuousFunction Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_230854.main := by
  classical
  intro G _ _ _ _ H hH hquot ε hε K hK
  let K₂ : Set H := Subtype.val ⁻¹' (K⁻¹ * K)
  refine ⟨ε / 2, K, K₂, half_pos hε, hK,
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.inv.mul hK), ?_⟩
  intro f₁ _ happrox
  let : IsClosed (H : Set G) := hH
  let : CompactSpace (G ⧸ H) := ⟨hquot⟩
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ : Continuous π := QuotientGroup.continuous_mk
  -- The tested translations include every pair of points of K in the same coset.
  have hfiber (x y : G) (hx : x ∈ K) (hy : y ∈ K) (hxy : π x = π y) :
      dist (f₁ y) (f₁ x) ≤ ε / 2 := by
    let h : H := ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy⟩
    have hh : h ∈ K₂ := Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hy
    have hmul : x * (h : G) = y := by simp [h]
    simpa only [hmul, dist_eq_norm] using happrox x hx h hh
  let allowed (q : G ⧸ H) : Set ℂ :=
    ⋂ x : G, ⋂ (_ : x ∈ K), ⋂ (_ : π x = q), Metric.closedBall (f₁ x) ε
  have hconvex (q : G ⧸ H) : Convex ℝ (allowed q) :=
    convex_iInter fun x => convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _
  have hlocal (q : G ⧸ H) : ∃ c : ℂ, ∀ᶠ y in 𝓝 q, c ∈ allowed y := by
    have hcenter : ∃ c : ℂ, ∀ x ∈ K, π x = q → dist (f₁ x) c < ε := by
      by_cases hq : q ∈ π '' K
      · obtain ⟨x, hx, rfl⟩ := hq
        exact ⟨f₁ x, fun y hy h => (hfiber x y hx hy h.symm).trans_lt (half_lt_self hε)⟩
      · exact ⟨0, fun x hx h => (hq ⟨x, hx, h⟩).elim⟩
    obtain ⟨c, hc⟩ := hcenter
    -- The cosets with a point of K outside the open ball form a closed set.
    let bad : Set (G ⧸ H) := π '' (K \ f₁ ⁻¹' Metric.ball c ε)
    have hbad : IsClosed bad :=
      ((hK.diff (Metric.isOpen_ball.preimage f₁.continuous)).image hπ).isClosed
    have hq : q ∈ badᶜ := by
      rintro ⟨x, hx, hcoset⟩
      exact hx.2 (hc x hx.1 hcoset)
    refine ⟨c, Filter.mem_of_superset (hbad.isOpen_compl.mem_nhds hq) ?_⟩
    intro y hy
    simp only [allowed, mem_iInter, Metric.mem_closedBall]
    intro x hx hxy
    rw [dist_comm]
    exact le_of_lt (not_not.mp (fun h => hy ⟨x, ⟨hx, h⟩, hxy⟩))
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const hconvex hlocal
  let f₂ := (BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨π, hπ⟩
  refine ⟨f₂, ?_, ?_⟩
  · intro g h
    change f (π (g * (h : G))) = f (π g)
    exact congrArg f (QuotientGroup.mk_mul_of_mem g h.property)
  · intro g hg
    change ‖f (π g) - f₁ g‖ ≤ ε
    have h := hf (π g)
    simp only [allowed, mem_iInter, Metric.mem_closedBall] at h
    simpa only [dist_eq_norm] using h g hg rfl
