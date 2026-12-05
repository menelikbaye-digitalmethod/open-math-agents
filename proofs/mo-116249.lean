import OMAStatements.S_mo_116249

open OMA.S_mo_116249 Function

theorem OMA.solution : type_of% @OMA.S_mo_116249.main := by
  classical
  intro R M _ _ _ d p v hv
  constructor
  · intro h
    let q : M →ₗ[R] (Fin d → R) := LinearMap.pi fun i => p.toMultilinearMap.toLinearMap v i
    let s := Fintype.linearCombination R v
    have hq (x : M) (i : Fin d) : q x i = p (update v i x) := rfl
    have qb (i : Fin d) : q (v i) = Pi.single i 1 := by
      ext j
      rw [hq, Pi.single_apply]
      split_ifs with hj
      · subst j
        simpa using hv
      · exact p.map_update_self v hj
    have rightInv (y : Fin d → R) : q (s y) = y := by
      change q (∑ i, y i • v i) = y
      ext j
      simp [map_sum, map_smul, qb, Finset.sum_apply, Pi.single_apply]
    refine ⟨q, fun y => ⟨s y, rightInv y⟩, ?_⟩
    have replace (u : Fin d → M) (j : Fin d) (x : M) :
        p (update u j x) = p (update u j (s (q x))) := by
      change _ = p (update u j (∑ i, q x i • v i))
      rw [p.map_update_sum]
      simpa only [p.map_update_smul, smul_eq_mul, hq, hv, one_mul] using h u v j x
    intro w
    let w' := fun i => s (q (w i))
    have swap (t : Finset (Fin d)) : p (t.piecewise w' w) = p w := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.piecewise_insert]
        rw [← replace (t.piecewise w' w) j (w j)]
        have hx : t.piecewise w' w j = w j := by simp [hj]
        rwa [← hx, Function.update_eq_self]
    have hw : p w' = p w := by simpa using swap Finset.univ
    let a := p.compLinearMap s
    have hstd : a (Pi.basisFun R (Fin d)) = 1 := by
      change p (fun i => s (Pi.basisFun R (Fin d) i)) = 1
      simpa [s, Pi.basisFun_apply] using hv
    have ha := a.eq_smul_basis_det (Pi.basisFun R (Fin d))
    rw [hstd, one_smul, Pi.basisFun_det] at ha
    calc
      p w = p w' := hw.symm
      _ = a (q ∘ w) := rfl
      _ = _ := congrArg (fun m : (Fin d → R) [⋀^Fin d]→ₗ[R] R => m (q ∘ w)) ha
  · rintro ⟨q, _, hq⟩ u v' j x
    let V := Matrix.of (q ∘ v')
    let W := Matrix.of (q ∘ u)
    let b := q x
    let L := (Matrix.detRowAlternating : (Fin d → R) [⋀^Fin d]→ₗ[R] R).toMultilinearMap.toLinearMap W j
    have hc : (∑ i, (V.transpose.cramer b i) • V i) = V.det • b := by
      ext k
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
        congrFun (Matrix.mulVec_cramer V.transpose b) k
    have hf (y : M) : L (q y) = p (update u j y) := by
      rw [hq, Function.comp_update]
      rfl
    have hcr (i : Fin d) : V.transpose.cramer b i = p (update v' i x) := by
      rw [hq, Function.comp_update, Matrix.cramer_transpose_apply]
      rfl
    have he := congrArg L hc
    rw [map_sum, map_smul] at he
    simp only [map_smul, smul_eq_mul, hcr] at he
    change (∑ i, p (update v' i x) * L (q (v' i))) = V.det * L (q x) at he
    rw [hq v']
    simpa only [hf] using he.symm
