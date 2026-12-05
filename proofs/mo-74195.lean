import OMAStatements.S_mo_74195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74195.main := by
  intro k A B C _ _ _ _ _ _ _ _ i hi f
  let j : TensorProduct k A B →ₐ[k] TensorProduct k A C :=
    Algebra.TensorProduct.map (AlgHom.id k A) i
  have hj : Function.Injective j := by
    exact Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap hi
  constructor
  · intro h
    let e := AlgEquiv.ofInjective j hj
    let q : B →ₐ[k] j.range := (f.comp i).codRestrict j.range h
    let g : B →ₐ[k] TensorProduct k A B := e.symm.toAlgHom.comp q
    have hg : j.comp g = f.comp i := by
      ext b
      have he := e.apply_symm_apply (q b)
      have he' := congrArg (fun x : j.range => (x : TensorProduct k A C)) he
      exact he'
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    ext b
    apply hj
    exact (DFunLike.congr_fun hg' b).trans (DFunLike.congr_fun hg b).symm
  · rintro ⟨g, hg, _⟩ b
    exact ⟨g b, DFunLike.congr_fun hg b⟩
