import Mathlib

/-! # How do you compute the w₂ of Freedman's E8 manifold?
Source: https://mathoverflow.net/questions/394097

We use the Wu characterization in homology coordinates: for a closed simply
connected oriented topological four-manifold, a degree-two mod-2 class is a
covector on the reduction of the integral intersection lattice. The covector
of the second Stiefel–Whitney class evaluates on each vector as its mod-2
self-intersection. In the E₈ basis we compute the entire set of covectors
satisfying that characterization. -/
namespace OMA.S_mo_394097

open Matrix

theorem main : {w : Fin 8 → ZMod 2 | ∀ x : Fin 8 → ZMod 2,
    w ⬝ᵥ x = x ⬝ᵥ ((CartanMatrix.E₈.map (fun a : ℤ => (a : ZMod 2))) *ᵥ x)} = {0} := by
  sorry

end OMA.S_mo_394097
