import OMAStatements.S_mo_298489
import Mathlib

open scoped Manifold TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_298489.main := by
  intro C tC cC L aL mL e
  constructor
  · infer_instance
  intro φ h
  rcases h with ⟨n, hn, h⟩
  funext x
  apply LinearMap.ext_ring
  change φ x 1 = 0
  apply (TensorProduct.lid ℂ (L x)).injective
  simp only [map_zero]
  apply (e x).injective
  simp only [map_zero]
  have hx := congrArg (TensorAlgebra.lift ℂ (e x).toLinearMap) (h x)
  simp only [map_pow, TensorAlgebra.lift_ι_apply, map_zero] at hx
  by_contra hne
  exact (pow_ne_zero n hne) hx
