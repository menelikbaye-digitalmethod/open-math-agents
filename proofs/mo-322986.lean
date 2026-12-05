import OMAStatements.S_mo_322986

open Set
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_322986.main := by
  intro d n X Y
  let C := convexHull ℝ (range X)
  let P := Ici (0 : Fin d → ℝ)
  have hOrthant : OMA.S_mo_322986.upperOrthant X = C + P := by
    ext z
    constructor
    · rintro ⟨x, hx, hxz⟩
      exact mem_add.mpr ⟨x, hx, z - x, sub_nonneg.mpr hxz, by abel⟩
    · rintro h
      obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.mp h
      exact ⟨x, hx, le_add_of_nonneg_right hw⟩
  constructor
  · intro hY
    cases isEmpty_or_nonempty (Fin n) with
    | inl hEmpty => exact ⟨0, fun _ => le_rfl, fun i => isEmptyElim i⟩
    | inr hNonempty =>
      obtain ⟨i₀⟩ := hNonempty
      have hClosed : IsClosed (C + P) :=
        isClosed_Ici.add_left_of_isCompact ((finite_range X).isCompact_convexHull ℝ)
      have hConvex : Convex ℝ (C + P) := (convex_convexHull ℝ _).add (convex_Ici _)
      rw [hOrthant] at hY
      obtain ⟨f, c, hYc, hf⟩ := geometric_hahn_banach_point_closed hConvex hClosed hY
      let b := Pi.basisFun ℝ (Fin d)
      let v : Fin d → ℝ := fun j => f (b j)
      have hCoord (z : Fin d → ℝ) : f z = ∑ j, v j * z j := by
        calc
          f z = f (∑ j, z j • b j) := by
            congr 1
            symm
            simpa only [b, Pi.basisFun_repr] using b.sum_repr z
          _ = ∑ j, v j * z j := by
            simp [map_sum, v, smul_eq_mul, mul_comm]
      have hVertex (i : Fin n) : X i ∈ C := subset_convexHull ℝ _ (mem_range_self i)
      have hUpper (i : Fin n) : X i ∈ C + P := by
        have hZero : (0 : Fin d → ℝ) ∈ P := by
          change (0 : Fin d → ℝ) ≤ 0
          exact le_rfl
        exact mem_add.mpr ⟨X i, hVertex i, 0, hZero, add_zero _⟩
      -- A negative weight would take the separator below c on a positive coordinate ray.
      have hv (j : Fin d) : 0 ≤ v j := by
        by_contra! hNeg
        have hBasis : (0 : Fin d → ℝ) ≤ b j := by
          intro k
          simp only [b, Pi.basisFun_apply, Pi.zero_apply, Pi.single_apply]
          split <;> norm_num
        let t := (f (X i₀) - c + 1) / (-v j)
        have ht : 0 ≤ t := div_nonneg (by linarith [hf _ (hUpper i₀)]) (by linarith)
        have hRay : X i₀ + t • b j ∈ C + P :=
          mem_add.mpr ⟨X i₀, hVertex i₀, t • b j, smul_nonneg ht hBasis, rfl⟩
        have hRayValue := hf _ hRay
        rw [map_add, map_smul, smul_eq_mul] at hRayValue
        change c < f (X i₀) + t * v j at hRayValue
        have hCancel : t * (-v j) = f (X i₀) - c + 1 :=
          div_mul_cancel₀ _ (by linarith)
        linarith
      refine ⟨v, hv, fun i => ?_⟩
      rw [← hCoord, ← hCoord]
      exact hYc.trans (hf _ (hUpper i))
  · rintro ⟨v, hv, hSep⟩ ⟨x, hx, hxY⟩
    let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ j, v j • LinearMap.proj j
    have hL (z : Fin d → ℝ) : L z = ∑ j, v j * z j := by
      simp [L, LinearMap.sum_apply, smul_eq_mul]
    have hHull : C ⊆ {z | L Y < L z} := by
      refine convexHull_min ?_ (convex_halfSpace_gt L.isLinear (L Y))
      rintro _ ⟨i, rfl⟩
      change L Y < L (X i)
      simpa only [hL] using hSep i
    have hLe : L x ≤ L Y := by
      rw [hL, hL]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxY j) (hv j)
    exact not_lt_of_ge hLe (hHull hx)
