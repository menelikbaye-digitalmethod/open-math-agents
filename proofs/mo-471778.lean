import OMAStatements.S_mo_471778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471778.main := by
  intro F _ a b p r h2 ha hb h
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![p, -(a * r); r, -p]
      k := !![a * r, -(a * p); p, -(a * r)]
      i_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination h
      i_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective B.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h00 := congrFun (congrFun hq 0) 0
    have h01 := congrFun (congrFun hq 0) 1
    have h10 := congrFun (congrFun hq 1) 0
    have h11 := congrFun (congrFun hq 1) 1
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B,
      Algebra.algebraMap_eq_smul_one] at h00 h01 h10 h11
    have ht : q.re = 0 := by
      have : 2 * q.re = 0 := by linear_combination h00 + h11
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · exact h'
    have hx : q.imI = 0 := by
      have : (2 * a) * q.imI = 0 := by linear_combination h01 + a * h10
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (mul_ne_zero h2 ha)
      · exact h'
    have hy : q.imJ = 0 := by
      have : b * q.imJ = 0 := by
        linear_combination p * h00 - a * r * h10 - p * ht + a * r * hx - q.imJ * h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hb
      · exact h'
    have hz : q.imK = 0 := by
      have : b * q.imK = 0 := by
        linear_combination p * h10 - r * h00 + r * ht - p * hx - q.imK * h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hb
      · exact h'
    ext <;> simp [ht, hx, hy, hz]
  have hfr : Module.finrank F (QuaternionAlgebra F a 0 b)
      = Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  have hsurj : Function.Surjective B.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := B.liftHom.toLinearMap)).mp hinj
  refine ⟨AlgEquiv.ofBijective B.liftHom ⟨hinj, hsurj⟩, ?_, ?_⟩
  · simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B]
  · simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B]
