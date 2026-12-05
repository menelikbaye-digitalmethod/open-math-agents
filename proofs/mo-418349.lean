import OMAStatements.S_mo_418349

open OMA.S_mo_418349

theorem OMA.solution : type_of% @OMA.S_mo_418349.main := by
  intro K L _ _ _ _ _ n x
  induction x using Projectivization.ind with
  | h v hv =>
    intro hfixed
    -- Proof T in https://mathoverflow.net/questions/418349 normalizes a nonzero coordinate.
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have hratio (j : Fin (n + 1)) (σ : L ≃ₐ[K] L) : σ (v j / v i) = v j / v i := by
      have h := hfixed σ
      unfold mapCoordinates at h
      erw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨a, ha⟩ := h
      have hcoord (k : Fin (n + 1)) : (a : L) * v k = σ (v k) := congrFun ha k
      rw [map_div₀, ← hcoord j, ← hcoord i, mul_div_mul_left _ _ a.ne_zero]
    have hrange (j : Fin (n + 1)) : ∃ c : K, algebraMap K L c = v j / v i :=
      (IsGalois.mem_range_algebraMap_iff_fixed (v j / v i)).2 (hratio j)
    choose w hw using hrange
    have hw₀ : w ≠ 0 := by
      intro hzero
      have h := hw i
      have hwi : w i = 0 := congrFun hzero i
      rw [hwi, map_zero, div_self hi] at h
      exact zero_ne_one h
    refine ⟨Projectivization.mk K w hw₀, ?_⟩
    unfold mapCoordinates
    erw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨(v i)⁻¹, funext fun j => ?_⟩
    change (v i)⁻¹ * v j = algebraMap K L (w j)
    rw [hw j, div_eq_mul_inv, mul_comm]
