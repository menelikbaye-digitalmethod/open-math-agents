import OMAStatements.S_mo_484915

-- Problem: involutions on simple algebras with centre larger than K (MathOverflow 484915)
-- Upstream: formal-conjectures statements/mo-484915.lean (declaration OMA.S_mo_484915.main)
-- Credit: @yhay81
-- Disproof: K = R (identity involution), D = C, n = 2, and the involution X -> adj(X) of M_2(C).
-- If e intertwined it with a sigma-transpose involution, X = e^-1(diag(1, 0)) would be an
-- idempotent with adj X = X; for 2 x 2 matrices this forces X = 0 or X = 1, a contradiction.

namespace OMA.P484915

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

theorem adj_add (X Y : M2) : adjugate (X + Y) = adjugate X + adjugate Y := by
  rw [adjugate_fin_two, adjugate_fin_two, adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem adj_adj (X : M2) : adjugate (adjugate X) = X := by
  rw [adjugate_fin_two, adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The adjugate as an involutive anti-automorphism of `M_2(ℂ)`. -/
noncomputable def sAdj : M2 ≃+* M2ᵐᵒᵖ where
  toFun X := MulOpposite.op (adjugate X)
  invFun Y := adjugate (MulOpposite.unop Y)
  left_inv X := adj_adj X
  right_inv Y := by simp [adj_adj]
  map_mul' X Y := by simp [adjugate_mul_distrib]
  map_add' X Y := by simp [adj_add]

theorem sAdj_apply (X : M2) : MulOpposite.unop (sAdj X) = adjugate X := rfl

theorem scalar_fixed (k : ℝ) :
    MulOpposite.unop (sAdj (algebraMap ℝ M2 k)) = algebraMap ℝ M2 ((RingEquiv.refl ℝ) k) := by
  rw [sAdj_apply, adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- A `2 × 2` idempotent fixed by the adjugate is `0` or `1`. -/
theorem idem_adj (X : M2) (h1 : adjugate X = X) (h2 : X * X = X) : X = 0 ∨ X = 1 := by
  rw [adjugate_fin_two] at h1
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 0) 1
  have e10 := congrFun (congrFun h1 1) 0
  have f00 := congrFun (congrFun h2 0) 0
  simp at e00 e01 e10
  simp [Matrix.mul_apply, Fin.sum_univ_two] at f00
  have hb : X 0 1 = 0 := by linear_combination -e01 / 2
  have hc : X 1 0 = 0 := by linear_combination -e10 / 2
  have hd : X 1 1 = X 0 0 := e00
  rw [hb] at f00
  have ha : X 0 0 * (X 0 0 - 1) = 0 := by linear_combination f00
  rcases mul_eq_zero.1 ha with h | h
  · left
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h]
  · right
    have h' : X 0 0 = 1 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h']

end OMA.P484915

open OMA.S_mo_484915 OMA.P484915 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484915.main) := by
  intro h
  obtain ⟨t, e, -, -, hc⟩ := h ℝ ℂ (RingEquiv.refl ℝ) (fun _ => rfl)
    ⟨Complex.I, fun d => mul_comm _ _, by
      rintro ⟨r, hr⟩
      have := congrArg Complex.im hr
      simp at this⟩ 2 (by norm_num) sAdj (fun X => adj_adj X) scalar_fixed
  let Q : M2 := !![1, 0; 0, 0]
  let X : M2 := e.symm Q
  have heX : e X = Q := e.apply_symm_apply Q
  have h1 : e (Matrix.adjugate X) = e X := by
    rw [heX]
    ext i j
    have := hc X i j
    rw [sAdj_apply, heX] at this
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [Q]
  have h2 : e (X * X) = e X := by
    rw [map_mul, heX]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  rcases idem_adj X (e.injective h1) (e.injective h2) with h0 | h0
  · have := congrFun (congrFun heX 0) 0
    rw [h0, map_zero] at this
    simp [Q] at this
  · have := congrFun (congrFun heX 1) 1
    rw [h0, map_one] at this
    simp [Q] at this
