import OMAStatements.S_mo_331067
import Mathlib
open OMA.S_mo_331067
noncomputable section
private abbrev π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
private def f (a : ℝ) : ℚ →+ C := π.comp ((AddMonoidHom.mulRight a).comp (Rat.castHom ℝ).toAddMonoidHom)
private lemma fd (a : ℝ) (ha : a ≠ 0) : Dense ((f a).range : Set C) := by
  change DenseRange (fun q : ℚ => π ((q : ℝ) * a))
  have h : DenseRange (fun x : ℝ => (x : C)) := by
    exact (QuotientAddGroup.mk'_surjective _).denseRange
  have hr : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hs : Function.Surjective (fun x : ℝ => x * a) := fun y => ⟨y / a, div_mul_cancel₀ y ha⟩
  exact h.comp (hs.denseRange.comp hr (by fun_prop)) (by fun_prop)
private lemma eqmod {x y : ℝ} (h : π x = π y) : ∃ n : ℤ, (n : ℝ) = x-y := by
  have hh : π (x-y) = 0 := by simp [map_sub,h]
  simpa using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hh
private lemma half : π (1/2) ∉ (f (Real.sqrt 2)).range := by
  rintro ⟨q,hq⟩
  obtain ⟨n,hn⟩ := eqmod (show π ((q:ℝ)*Real.sqrt 2) = π (1/2) from hq)
  by_cases h : q = 0
  · subst q; norm_num at hn; have : (2:ℝ)*n = -1 := by linarith
    have : 2*n = -1 := by exact_mod_cast this
    omega
  · apply irrational_sqrt_two ⟨((n:ℚ)+1/2)/q, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast h : (q:ℝ) ≠ 0)).2
    linarith [mul_comm (Real.sqrt 2) (q:ℝ)]
private lemma sat {x : C} (hx : 2 • x ∈ (f 1).range) : x ∈ (f 1).range := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) x
  obtain ⟨q,h⟩ := hx
  change π ((q:ℝ) * 1) = 2 • π r at h
  rw [two_nsmul, ← map_add] at h
  obtain ⟨n,hn⟩ := eqmod h
  refine ⟨(q-n)/2, ?_⟩
  change π ((_ : ℚ) * (1:ℝ)) = π r
  congr 1
  push_cast
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_331067.main := by
  let H := (f 1).range
  let K := (f (Real.sqrt 2)).range
  refine ⟨H,K,?_,?_,fd 1 one_ne_zero,fd _ (by positivity),⟨?_⟩⟩
  · intro h
    have hh : π (Real.sqrt 2) ∈ H := h ▸ AddSubgroup.mem_top _
    obtain ⟨q,hq⟩ := hh
    change π ((q:ℝ) * 1) = π (Real.sqrt 2) at hq
    obtain ⟨n,hn⟩ := eqmod hq
    exact irrational_sqrt_two ⟨q-n,by push_cast; linarith⟩
  · intro h
    exact half (show π (1/2) ∈ K from h ▸ AddSubgroup.mem_top _)
  · intro e
    let y := QuotientAddGroup.mk' K (π (1/2))
    have hy0 : 2 • (π (1/2) : C) = 0 := by
      rw [← map_nsmul]
      norm_num [two_nsmul, π, AddCircle.coe_eq_zero_iff]
    have hy : 2 • y = 0 := by
      change QuotientAddGroup.mk' K (2 • π (1/2)) = 0
      rw [hy0, map_zero]
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective H (e.symm y)
    have h : 2 • x ∈ H := (QuotientAddGroup.eq_zero_iff _).mp (by
      change QuotientAddGroup.mk' H (2 • x) = 0
      rw [map_nsmul, hx, ← map_nsmul, hy, map_zero])
    have hz := (QuotientAddGroup.eq_zero_iff x).mpr (sat h)
    have hz' : e.symm y = 0 := hx ▸ hz
    have hy' : y = 0 := e.symm.injective (by simpa using hz')
    exact half ((QuotientAddGroup.eq_zero_iff (N := K) (π (1/2))).mp hy')
end
