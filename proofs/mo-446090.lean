import OMAStatements.S_mo_446090

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_446090.main := by
  intro n m a _hsc
  ext x
  constructor
  · rintro ⟨⟨α, hα, v, hv, rfl⟩, ⟨zx, hzx⟩⟩
    have hβ : -v ∈ OMA.S_mo_446090.cone a := Set.mem_neg.mp hv
    rcases hα with ⟨c, hc_nonneg, hα_eq⟩
    rcases hβ with ⟨d, _hd_nonneg, hβ_eq⟩
    let M : Fin m → ℕ := fun i => ⌈d i⌉₊
    let g : Fin n → ℝ := ∑ i : Fin m, (M i : ℝ) • (fun j => (a i j : ℝ))
    have hg_cone : g ∈ OMA.S_mo_446090.cone a :=
      ⟨fun i => (M i : ℝ), fun i => Nat.cast_nonneg (M i), rfl⟩
    have hg_int : g ∈ OMA.S_mo_446090.intPts n := by
      refine ⟨fun j => ∑ i : Fin m, (M i : ℤ) * a i j, ?_⟩
      funext j
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast]
    have hng_neg_cone : -g ∈ -OMA.S_mo_446090.cone a := by
      rw [Set.mem_neg, neg_neg]
      exact hg_cone
    have hng_int : -g ∈ OMA.S_mo_446090.intPts n := by
      rcases hg_int with ⟨zg, hzg⟩
      refine ⟨fun j => -zg j, ?_⟩
      funext j
      simp only [Pi.neg_apply, hzg, Int.cast_neg]
    have hxg_cone : (α + v) + g ∈ OMA.S_mo_446090.cone a := by
      refine ⟨fun i => c i + ((M i : ℝ) - d i),
        fun i => add_nonneg (hc_nonneg i) (sub_nonneg.mpr (Nat.le_ceil (d i))), ?_⟩
      have hv_eq : v = -(∑ i : Fin m, d i • (fun j => (a i j : ℝ))) := by
        rw [← neg_neg v, hβ_eq]
      funext j
      rw [hα_eq, hv_eq]
      simp only [g, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hxg_int : (α + v) + g ∈ OMA.S_mo_446090.intPts n := by
      rcases hg_int with ⟨zg, hzg⟩
      refine ⟨fun j => zx j + zg j, ?_⟩
      funext j
      simp only [Pi.add_apply, hzx, hzg, Int.cast_add]
    exact ⟨(α + v) + g, ⟨hxg_cone, hxg_int⟩, -g, ⟨hng_neg_cone, hng_int⟩,
      add_neg_cancel_right (α + v) g⟩
  · rintro ⟨u, ⟨hu_cone, ⟨zu, hzu⟩⟩, v, ⟨hv_neg, ⟨zv, hzv⟩⟩, rfl⟩
    refine ⟨⟨u, hu_cone, v, hv_neg, rfl⟩, ⟨fun j => zu j + zv j, ?_⟩⟩
    funext j
    simp only [Pi.add_apply, hzu, hzv, Int.cast_add]
