import Mathlib

/-! # B(O)-orbits in the affine Grassmannian
Source: https://mathoverflow.net/questions/497156

For GL₃ use integral matrix representatives of the cell through D = diag(1,t⁴,t⁸).
Right multiplication by GL₃(O) changes the representative of a Grassmannian point;
left multiplication by an upper triangular unit gives the B(O)-action. Thus the
distinct double cosets counted below are exactly the B(O)-orbits in this cell.
-/
noncomputable section
namespace OMA.S_mo_497156
abbrev R := PowerSeries ℂ
abbrev M := Matrix (Fin 3) (Fin 3) R
abbrev t : R := PowerSeries.X
def D : M := !![1,0,0; 0,t^4,0; 0,0,t^8]
def orbit (A : M) : Set M := {Y | ∃ B V : Mˣ, (∀ i j : Fin 3, j < i → (B : M) i j = 0) ∧ Y = (B : M) * A * (V : M)}
theorem main : (Set.range (fun U : Mˣ => orbit ((U : M) * D))).Infinite := by sorry
end OMA.S_mo_497156
