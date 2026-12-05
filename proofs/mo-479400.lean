import OMAStatements.S_mo_479400

open scoped InnerProductSpace
open Set OMA.S_mo_479400

theorem OMA.solution : type_of% @OMA.S_mo_479400.main := by
  classical
  intro m n k W hk
  let V : Submodule ℝ (Space m) := LinearMap.range W
  let d := Module.finrank ℝ V
  constructor
  · change d ≤ k → _
    intro hdk
    have hdm : d ≤ m := hdk.trans hk
    let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
    let s : Set (Fin m) := {i | i.val < d}
    let v : Fin m → Space m := fun i => if h : i.val < d then (b ⟨i.val, h⟩ : Space m) else 0
    let j : s → Fin d := fun i => ⟨i.val.val, i.property⟩
    have hj : Function.Injective j := by
      intro a c h
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun q : Fin d => q.val) h
    have hOrtho : Orthonormal ℝ (s.domRestrict v) := by
      have h := (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ).comp j hj
      convert h using 1
      ext i
      simp [v, j, show i.val.val < d from i.property]
    obtain ⟨a, ha⟩ := hOrtho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    use a.repr.symm
    refine ⟨?_, fun X x => congrArg X (a.repr.symm_apply_apply (W x))⟩
    intro x i hi
    change a.repr (W x) i = 0
    rw [a.repr_apply_apply]
    have hBasis (u : Fin d) : a (Fin.castLE hdm u) = (b u : Space m) := by
      rw [ha _ (show (Fin.castLE hdm u) ∈ s from u.isLt)]
      simp [v, show (Fin.castLE hdm u).val < d from u.isLt]
    let wx : V := ⟨W x, LinearMap.mem_range_self W x⟩
    have hsum : (∑ u, b.repr wx u • (b u : Space m)) = W x := by
      simpa [wx] using congrArg (fun z : V => (z : Space m)) (b.sum_repr wx)
    rw [← hsum, inner_sum]
    apply Finset.sum_eq_zero
    intro u _
    have hne : i ≠ Fin.castLE hdm u := by
      intro he
      have hv : i.val = u.val := congrArg Fin.val he
      exact (not_lt_of_ge (hdk.trans hi)) (hv ▸ u.isLt)
    rw [inner_smul_right, ← hBasis u, a.orthonormal.inner_eq_zero hne, mul_zero]
  · rintro ⟨P, hP, _⟩
    let L : V →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v i => (P.symm v) (Fin.castLE hk i)
        map_add' := by
          intro v w
          ext i
          change (P.symm ((v : Space m) + (w : Space m))) (Fin.castLE hk i) = _
          rw [map_add]
          rfl
        map_smul' := by
          intro c v
          ext i
          change (P.symm (c • (v : Space m))) (Fin.castLE hk i) = _
          rw [map_smul]
          rfl }
    have hout (v : V) (i : Fin m) (hi : k ≤ i.val) : (P.symm v) i = 0 := by
      obtain ⟨x, hx⟩ := v.property
      rw [← hx]
      exact hP x i hi
    have hL : Function.Injective L := by
      intro v w h
      apply Subtype.ext
      apply P.symm.injective
      ext i
      by_cases hi : i.val < k
      · exact congrFun h ⟨i.val, hi⟩
      · exact (hout v i (Nat.le_of_not_gt hi)).trans (hout w i (Nat.le_of_not_gt hi)).symm
    change Module.finrank ℝ V ≤ k
    simpa using LinearMap.finrank_le_finrank_of_injective hL
