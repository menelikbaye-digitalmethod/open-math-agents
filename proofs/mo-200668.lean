import OMAStatements.S_mo_200668
import Mathlib

/-!
`K` is the cube `{x | ∀ i, |x i| ≤ 1}`. Given `S(B) ⊆ T(K) ⊆ c S(B)`, put `M = S⁻¹ T`.
* `T⁻¹ S (B) ⊆ K` gives `|(T⁻¹ S u) i| ≤ ‖u‖`; applied to `u = M eᵢ` (with `T⁻¹ S u = eᵢ`) this
  gives `1 ≤ ‖M eᵢ‖`.
* `K ⊆ c T⁻¹ S (B)` gives `‖M v‖ ≤ c` for every `v ∈ K`. Choosing the signs of a vertex `v` of
  the cube one coordinate at a time (each new cross term nonnegative) gives
  `∑ᵢ ‖M eᵢ‖² ≤ ‖M v‖²`.
Hence `n ≤ ∑ᵢ ‖M eᵢ‖² ≤ c²`.
-/

open scoped Pointwise

namespace MO200668

variable {n : ℕ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) : Set (V n) := {x | ∀ i, |x i| ≤ 1}

lemma cube_convex : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx i; exact hy i]
    _ = 1 := by rw [mul_one, mul_one, hab]

lemma cube_neg : ∀ x ∈ cube n, -x ∈ cube n := by
  intro x hx i
  simpa using hx i

lemma ball_sub_cube : Metric.ball (0 : V n) 1 ⊆ cube n := by
  intro x hx i
  have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [mem_ball_zero_iff] at hx
  rw [Real.norm_eq_abs] at h1
  linarith

lemma cube_compact : IsCompact (cube n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : cube n = ⋂ i, {x : V n | |x i| ≤ 1} := by ext x; simp [cube]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : V n)) (r := Real.sqrt n)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, sq_abs]
          have := hx i
          have h0 := abs_nonneg (x i)
          nlinarith [sq_abs (x i)]
      _ = n := by simp

/-- Sign choice: a vertex `v` of the cube with `∑ᵢ ‖M eᵢ‖² ≤ ‖M v‖²`. -/
lemma exists_vertex (M : V n →ₗ[ℝ] V n) :
    ∀ s : Finset (Fin n), ∃ v : V n, (∀ i, |v i| ≤ 1) ∧ (∀ i ∉ s, v i = 0) ∧
      ∑ i ∈ s, ‖M (EuclideanSpace.single i 1)‖ ^ 2 ≤ ‖M v‖ ^ 2 := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨v, hv1, hv0, hvs⟩ := ih
    set w := M (EuclideanSpace.single k 1) with hw
    set σ : ℝ := if 0 ≤ inner ℝ (M v) w then 1 else -1 with hσ
    have hσ2 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
    have hσi : 0 ≤ σ * inner ℝ (M v) w := by
      rw [hσ]; split_ifs with h
      · linarith
      · push_neg at h; linarith
    refine ⟨v + σ • EuclideanSpace.single k 1, ?_, ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik
        rw [PiLp.add_apply, PiLp.smul_apply, hv0 i hk]
        simp only [EuclideanSpace.single_apply, if_pos rfl, smul_eq_mul, mul_one, zero_add]
        rw [hσ]; split_ifs <;> norm_num
      · rw [PiLp.add_apply, PiLp.smul_apply]
        simp only [EuclideanSpace.single_apply, if_neg hik, smul_eq_mul, mul_zero, add_zero]
        exact hv1 i
    · intro i hi
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      rw [PiLp.add_apply, PiLp.smul_apply, hv0 i his]
      simp [EuclideanSpace.single_apply, hik]
    · rw [Finset.sum_insert hk, map_add, map_smul, ← hw, norm_add_sq_real, norm_smul,
        inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, hσ2]
      nlinarith

lemma main_ineq (S T : V n ≃ₗ[ℝ] V n) (c : ℝ) (hc : 0 ≤ c)
    (h1 : S '' Metric.closedBall 0 1 ⊆ T '' cube n)
    (h2 : T '' cube n ⊆ c • (S '' Metric.closedBall 0 1)) : Real.sqrt n ≤ c := by
  -- coordinate bound
  have hcoord : ∀ u : V n, ∀ i, |(T.symm (S u)) i| ≤ ‖u‖ := by
    intro u i
    by_cases hu : u = 0
    · subst hu; simp
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : S (‖u‖⁻¹ • u) ∈ S '' Metric.closedBall 0 1 :=
      ⟨_, by rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hu'.ne'], rfl⟩
    obtain ⟨k, hk, hTk⟩ := h1 hmem
    have hk' : T.symm (S (‖u‖⁻¹ • u)) = k := by rw [← hTk, LinearEquiv.symm_apply_apply]
    have := hk i
    rw [← hk', map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
      at this
    rwa [inv_mul_le_iff₀ hu', mul_one] at this
  -- vertex bound
  have hvert : ∀ v ∈ cube n, ‖S.symm (T v)‖ ≤ c := by
    intro v hv
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := Set.mem_smul_set.mp (h2 ⟨v, hv, rfl⟩)
    rw [← hy, map_smul, LinearEquiv.symm_apply_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc]
    rw [mem_closedBall_zero_iff] at hu
    nlinarith [norm_nonneg u]
  set M : V n →ₗ[ℝ] V n := (S.symm.toLinearMap).comp T.toLinearMap with hM
  have hMe : ∀ i, 1 ≤ ‖M (EuclideanSpace.single i 1)‖ := by
    intro i
    have := hcoord (M (EuclideanSpace.single i 1)) i
    simp only [hM, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
      EuclideanSpace.single_apply] at this
    have h' : 1 ≤ ‖S.symm (T (EuclideanSpace.single i 1))‖ := by simpa using this
    exact h'
  obtain ⟨v, hv1, -, hvs⟩ := exists_vertex M Finset.univ
  have hMv : ‖M v‖ ≤ c := hvert v hv1
  have hsum : (n : ℝ) ≤ ∑ i, ‖M (EuclideanSpace.single i 1)‖ ^ 2 := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by nlinarith [hMe i]
  have hn : (n : ℝ) ≤ c ^ 2 := by nlinarith [norm_nonneg (M v)]
  calc Real.sqrt n ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hn
    _ = c := Real.sqrt_sq hc

end MO200668

open MO200668 in
theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  intro n
  refine ⟨cube n, cube_convex, cube_neg, cube_compact, ⟨0, ?_⟩, ?_⟩
  · exact mem_interior.mpr ⟨Metric.ball 0 1, ball_sub_cube, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩
  · intro S T c hc h1 h2
    exact main_ineq S T c hc h1 h2
