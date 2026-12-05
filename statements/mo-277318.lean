import Mathlib

/-! # Computing h¹ of the dual graph of a central fibre
https://mathoverflow.net/questions/277318

Input the finite dual graph by its components `V`, edges `E`, and a choice
of initial and terminal vertex for each edge. The first cellular cohomology
is the space of edge cochains modulo coboundaries (there are no 2-cells).
The right side uses the rank of an explicit integer-entry matrix, obtainable
by row reduction; no connectivity or simplicity assumption is needed. -/
namespace OMA.S_mo_277318
noncomputable def cob {V E : Type*} (s t : E → V) : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f e := f (t e) - f (s e)
  map_add' f g := by ext e; simp; abel
  map_smul' c f := by ext e; simp [mul_sub]

theorem main : ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V),
    Module.finrank ℚ ((E → ℚ) ⧸ LinearMap.range (cob s t)) = Fintype.card E -
      Matrix.rank (fun (e : E) (v : V) => (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) := by sorry
end OMA.S_mo_277318
