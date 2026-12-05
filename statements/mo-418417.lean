import Mathlib

/-!
# A determinant-like function for three-by-three matrices without associativity

Source: https://mathoverflow.net/questions/418417

The signed expansion uses a triple product symmetrized over all orders
of the factors and both parenthesizations. It changes by the sign of any
row or column permutation. Over a commutative ring it is twelve times
the usual determinant, so over a characteristic-zero field it can be
normalized by dividing by twelve.
-/

namespace OMA.S_mo_418417

abbrev P := Equiv.Perm (Fin 3)

def word {A : Type*} [Mul A] [Add A] (M : Matrix (Fin 3) (Fin 3) A) (σ ρ : P) : A :=
  let x := M (σ (ρ 0)) (ρ 0)
  let y := M (σ (ρ 1)) (ρ 1)
  let z := M (σ (ρ 2)) (ρ 2)
  (x * y) * z + x * (y * z)

def detLike {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) : A :=
  ∑ σ : P, Equiv.Perm.sign σ • ∑ ρ : P, word M σ ρ

theorem main :
    (∀ (A : Type*) [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P),
      detLike (fun i j => M (p i) j) = Equiv.Perm.sign p • detLike M ∧
      detLike (fun i j => M i (p j)) = Equiv.Perm.sign p • detLike M) ∧
    (∀ (R : Type*) [CommRing R] (M : Matrix (Fin 3) (Fin 3) R),
      detLike M = 12 • M.det) := by
  sorry

end OMA.S_mo_418417
