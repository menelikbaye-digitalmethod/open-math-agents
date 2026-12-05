import Mathlib
/-! # Volume form on real Grassmanian
https://mathoverflow.net/questions/258135

Use unit oriented Plücker representatives, as skew 4 by 4 matrices. At the
coordinate plane a tangent vector is a variation of e₁ ∧ e₂, with four free
mixed Plücker entries. Transport these coordinates by an oriented orthonormal
frame. The Pfaffian of the pairings below gives a polynomial four-form; the
determinant identity says its restriction is the coordinate volume in every
such frame (and hence is invariant and nowhere vanishing).
-/
namespace OMA.S_mo_258135
abbrev M := Matrix (Fin 4) (Fin 4) ℝ
abbrev V := Fin 4 → ℝ
noncomputable def rot (g x : M) := g * x * g.transpose
noncomputable def base : M := !![0,1,0,0; -1,0,0,0; 0,0,0,0; 0,0,0,0]
noncomputable def mixed (v : V) : M := !![0,0,v 0,v 1; 0,0,v 2,v 3; -v 0,-v 2,0,0; -v 1,-v 3,0,0]
noncomputable def pairing (p u v : M) : ℝ := (p * (u*v-v*u)).trace / 2
noncomputable def form (p : M) (u : Fin 4 → M) : ℝ :=
  -(pairing p (u 0) (u 1) * pairing p (u 2) (u 3) - pairing p (u 0) (u 2) * pairing p (u 1) (u 3) + pairing p (u 0) (u 3) * pairing p (u 1) (u 2))
theorem main : ∀ (g : M), g.transpose * g = 1 → g.det = 1 → ∀ (v : Matrix (Fin 4) (Fin 4) ℝ),
  form (rot g base) (fun i => rot g (mixed (v i))) = v.det := by sorry
end OMA.S_mo_258135
