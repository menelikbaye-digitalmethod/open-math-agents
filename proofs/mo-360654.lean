import OMAStatements.S_mo_360654

/-!
Put `δ = ε / (1 + ε)`. The unit sphere of the finite-dimensional space `U` is compact, so it has a
finite `δ`-net `t`. For each `x ∈ t` pick, by Hahn–Banach, a functional `g x` of norm at most `1`
with `g x x = ‖x‖ = 1`, and let `V` be the intersection of the kernels of the `g x`; it has finite
codimension because `X ⧸ V` embeds in `𝕜 ^ t`.

For a unit vector `u ∈ U` and `v ∈ V`, choose `x ∈ t` with `‖u - x‖ < δ`. Then
`‖u + v‖ ≥ ‖g x (u + v)‖ = ‖1 + g x (u - x)‖ ≥ 1 - δ`, and `(1 + ε) (1 - δ) = 1`. The general case
follows by scaling, and `U ∩ V = 0` follows from the inequality with `v = -u`.
-/

namespace MO360654

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem exists_V (U : Submodule 𝕜 X) [FiniteDimensional 𝕜 U] (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧
      ∀ u ∈ U, ‖u‖ = 1 → ∀ v ∈ V, 1 ≤ (1 + ε) * ‖u + v‖ := by
  have hproper : ProperSpace U := FiniteDimensional.proper_rclike 𝕜 U
  have hcomp : IsCompact (Metric.sphere (0 : U) 1) := isCompact_sphere 0 1
  have hδ : 0 < ε / (1 + ε) := by positivity
  obtain ⟨t, htS, htfin, htcover⟩ := hcomp.finite_cover_balls hδ
  choose g hg1 hg2 using fun x : X => exists_dual_vector'' 𝕜 x
  have hfin : Finite ↥t := htfin.to_subtype
  refine ⟨LinearMap.ker
    (LinearMap.pi fun i : ↥t => (g ((i : U) : X) : X →ₗ[𝕜] 𝕜)), ?_, ?_⟩
  · exact Module.Finite.equiv
      (LinearMap.pi fun i : ↥t => (g ((i : U) : X) : X →ₗ[𝕜] 𝕜)).quotKerEquivRange.symm
  · intro u hu hu1 v hv
    have hmem : (⟨u, hu⟩ : U) ∈ Metric.sphere (0 : U) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hu1
    obtain ⟨x, hx, hxu⟩ := Set.mem_iUnion₂.mp (htcover hmem)
    have hdist : ‖u - (x : X)‖ < ε / (1 + ε) := by
      have h := Metric.mem_ball.mp hxu
      rw [dist_eq_norm] at h
      exact h
    have hx1 : ‖(x : X)‖ = 1 := by
      have h := htS hx
      rw [mem_sphere_zero_iff_norm] at h
      exact h
    have hv0 : g (x : X) v = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨x, hx⟩
    have hgx : g (x : X) (x : X) = 1 := by
      rw [hg2, hx1, RCLike.ofReal_one]
    have e : g (x : X) (u + v) = 1 + g (x : X) (u - x) := by
      rw [map_add, hv0, add_zero, map_sub, hgx]
      ring
    have h1 : ‖g (x : X) (u + v)‖ ≤ ‖u + v‖ :=
      calc ‖g (x : X) (u + v)‖ ≤ ‖g (x : X)‖ * ‖u + v‖ := (g (x : X)).le_opNorm _
        _ ≤ 1 * ‖u + v‖ := mul_le_mul_of_nonneg_right (hg1 _) (norm_nonneg _)
        _ = ‖u + v‖ := one_mul _
    have h2 : ‖g (x : X) (u - x)‖ ≤ ‖u - (x : X)‖ :=
      calc ‖g (x : X) (u - x)‖ ≤ ‖g (x : X)‖ * ‖u - (x : X)‖ := (g (x : X)).le_opNorm _
        _ ≤ 1 * ‖u - (x : X)‖ := mul_le_mul_of_nonneg_right (hg1 _) (norm_nonneg _)
        _ = ‖u - (x : X)‖ := one_mul _
    have h3 : 1 - ‖g (x : X) (u - x)‖ ≤ ‖g (x : X) (u + v)‖ := by
      have h := norm_sub_norm_le (1 : 𝕜) (-(g (x : X) (u - x)))
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      rw [e]
      exact h
    have h4 : 1 - ε / (1 + ε) ≤ ‖u + v‖ := by linarith
    have h5 : (1 + ε) * (1 - ε / (1 + ε)) = 1 := by
      field_simp
      ring
    calc (1 : ℝ) = (1 + ε) * (1 - ε / (1 + ε)) := h5.symm
      _ ≤ (1 + ε) * ‖u + v‖ := mul_le_mul_of_nonneg_left h4 (by positivity)

end MO360654

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  obtain ⟨V, hV, hineq⟩ := MO360654.exists_V U ε hε
  have hgen : ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases h0 : u = 0
    · rw [h0, norm_zero]
      positivity
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr h0
      have hnorm : ‖((‖u‖⁻¹ : ℝ) : 𝕜) • u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have key := hineq (((‖u‖⁻¹ : ℝ) : 𝕜) • u) (U.smul_mem _ hu) hnorm
        (((‖u‖⁻¹ : ℝ) : 𝕜) • v) (V.smul_mem _ hv)
      rw [← smul_add, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn)] at key
      have h2 : ‖u‖ * 1 ≤ ‖u‖ * ((1 + ε) * (‖u‖⁻¹ * ‖u + v‖)) :=
        mul_le_mul_of_nonneg_left key hn.le
      calc ‖u‖ = ‖u‖ * 1 := (mul_one _).symm
        _ ≤ ‖u‖ * ((1 + ε) * (‖u‖⁻¹ * ‖u + v‖)) := h2
        _ = (1 + ε) * ‖u + v‖ := by
          field_simp
  refine ⟨V, hV, ?_, hgen⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h := hgen x (Submodule.mem_inf.mp hx).1 (-x) (V.neg_mem (Submodule.mem_inf.mp hx).2)
  rw [add_neg_cancel, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h
