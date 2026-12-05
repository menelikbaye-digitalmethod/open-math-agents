import Mathlib

/-! # Chow form of the closure of a product
https://mathoverflow.net/questions/354568 -/
namespace OMA.S_mo_354568

abbrev Points (k : Type*) (ι : Type*) := ι → k
def evalZero {k ι : Type*} [Field k] (S : Set (Points k ι)) :=
  {p : MvPolynomial ι k | ∀ x ∈ S, MvPolynomial.eval x p = 0}
def algClosure {k ι : Type*} [Field k] (S : Set (Points k ι)) : Set (Points k ι) :=
  {x | ∀ p ∈ evalZero S, MvPolynomial.eval x p = 0}
def affineCone {k ι : Type*} [Field k] (S : Set (Points k ι)) :=
  {z | ∃ t ≠ (0 : k), ∃ x ∈ S, z = Option.elim' t (t • x)}
def segreProjection {k ι κ : Type*} [Field k]
    (z : Points k (Option ι × Option κ)) : Points k (Option (ι ⊕ κ))
  | none => z (none, none)
  | some (Sum.inl i) => z (some i, none)
  | some (Sum.inr j) => z (none, some j)
def segre {k ι κ : Type*} [Field k] (x : Points k (Option ι))
    (y : Points k (Option κ)) : Points k (Option ι × Option κ) := fun ij => x ij.1 * y ij.2

theorem main : ∀ {k ι κ : Type} [Field k] [IsAlgClosed k]
    (X : Set (Points k ι)) (Y : Set (Points k κ)),
    algClosure (affineCone {z | (fun i => z (.inl i)) ∈ X ∧ (fun j => z (.inr j)) ∈ Y}) =
      algClosure (segreProjection '' Set.image2 segre (algClosure (affineCone X))
        (algClosure (affineCone Y))) := by sorry
end OMA.S_mo_354568
