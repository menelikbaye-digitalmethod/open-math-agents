import OMAStatements.S_mo_273645
import Mathlib
open OMA.S_mo_273645
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_273645.main := by
  classical
  intro F _ p _ _ z hz a b c d A _ _ e h
  let m := Matrix.stdBasis F (N p) (N p)
  have entry (i j : I p) : m i j.1 j.2 = if i = j then 1 else 0 := by
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    simp [m, Matrix.stdBasis_eq_single, Matrix.single_apply, Prod.ext_iff, eq_comm]
  have coord (X : M p F) (j : I p) : m.repr X j = X j.1 j.2 := by
    have H := congrArg (fun Y : M p F => Y j.1 j.2) (m.sum_repr X)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, entry, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using H
  constructor
  · rintro ⟨f⟩
    refine ⟨fun s => f (e s), fun i t => e.repr (f.symm (m i)) t, ?_, ?_, ?_⟩
    · intro s t
      rw [← map_mul, h, map_smul]
    · intro s t
      have H := m.sum_repr (f (e s))
      apply_fun (fun X => e.repr (f.symm X) t) at H
      simp only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply] at H
      simpa [coord, Finsupp.single_apply] using H
    · intro i j
      have H := e.sum_repr (f.symm (m i))
      apply_fun (fun x => f x j.1 j.2) at H
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply] at H
      simpa [entry] using H
  · rintro ⟨T,U,hm,hL,hR⟩
    let L := e.constr F T
    let R := m.constr F (fun i => ∑ t, U i t • e t)
    have hl : R.comp L = LinearMap.id := by
      apply e.ext
      intro s
      apply e.repr.injective
      ext t
      simp only [LinearMap.comp_apply, L, Module.Basis.constr_basis, LinearMap.id_apply]
      simp [R,Module.Basis.constr_apply,coord,Finsupp.finset_sum_apply,Finsupp.single_apply,hL]
    have hr : L.comp R = LinearMap.id := by
      apply m.ext
      intro i
      ext k l
      simp only [LinearMap.comp_apply, R, Module.Basis.constr_basis, LinearMap.id_apply, map_sum, map_smul, L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show m i k l = _ from entry i (k,l)]
      exact hR i (k,l)
    let E : A ≃ₗ[F] M p F := LinearEquiv.ofLinear L R hr hl
    have mult : ∀ x y : A, E (x*y) = E x * E y := by
      intro x y
      change L (x*y) = L x * L y
      generalize hx : x = X
      rw [← e.sum_repr X, ← e.sum_repr y]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, h, hm, L, Module.Basis.constr_basis]
    apply Nonempty.intro
    apply AlgEquiv.ofLinearEquiv E
    · obtain ⟨x,hx⟩ := E.surjective 1
      simpa [hx] using (mult 1 x).symm
    · exact mult
