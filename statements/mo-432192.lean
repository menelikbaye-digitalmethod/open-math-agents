import Mathlib

/-! # Non-tree models of Lagrange inversion polynomials
https://mathoverflow.net/questions/432192

Use signed perfect matchings of a square board. At an ordinary edge from row k
to column d, distribute d units among k ordered slots, weighting a slot of
size m by the m-th input coefficient. The last row is the coefficient row of X.
-/
namespace OMA.S_mo_432192
open PowerSeries Matrix
noncomputable section

def board {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.updateRow (fun (i j : Fin (n+1)) => ∑ l ∈ (Finset.range i.val).finsuppAntidiag j.val,
    ∏ t ∈ Finset.range i.val, coeff (l t) f) (Fin.last n) (fun j => coeff j.val (X : PowerSeries R))

theorem main : ∀ {R : Type*} [CommRing R] (f g : PowerSeries R) (u : Rˣ),
    constantCoeff f = 0 → coeff 1 f = ↑u → subst f g = X → ∀ n : ℕ,
    coeff n g = ((↑(u⁻¹) : R) ^ (∑ i : Fin (n+1), i.val)) *
      ∑ σ : Equiv.Perm (Fin (n+1)), Equiv.Perm.sign σ • ∏ i, board f n (σ i) i := by sorry
end
end OMA.S_mo_432192
