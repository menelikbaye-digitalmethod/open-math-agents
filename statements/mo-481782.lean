import Mathlib

/-!
# Symmetry of commutation characterizes orthomodularity

Source: https://mathoverflow.net/questions/481782
-/

namespace OMA.S_mo_481782

/-- An orthocomplemented lattice: a bounded lattice equipped with an antitone
involution sending each element to a complement. -/
class OrthocomplementedLattice (L : Type*) extends Lattice L, BoundedOrder L, Compl L where
  inf_compl_eq_bot : ∀ a : L, a ⊓ aᶜ = ⊥
  sup_compl_eq_top : ∀ a : L, a ⊔ aᶜ = ⊤
  compl_compl : ∀ a : L, aᶜᶜ = a
  compl_antitone : ∀ {a b : L}, a ≤ b → bᶜ ≤ aᶜ

/-- An orthocomplemented lattice is orthomodular if whenever `p ≤ q`,
we have `q = p ⊔ (q ⊓ pᶜ)`. -/
def IsOrthomodular (L : Type*) [OrthocomplementedLattice L] : Prop :=
  ∀ p q : L, p ≤ q → q = p ⊔ (q ⊓ pᶜ)

/-- In an orthocomplemented lattice, `p` commutes with `q` when
`p = (p ⊓ q) ⊔ (p ⊓ qᶜ)`. -/
def Commutes {L : Type*} [OrthocomplementedLattice L] (p q : L) : Prop :=
  p = (p ⊓ q) ⊔ (p ⊓ qᶜ)

/-- An orthocomplemented lattice is orthomodular if and only if the
commutation relation is symmetric. -/
theorem main :
    ∀ (L : Type*) [OrthocomplementedLattice L],
      IsOrthomodular L ↔ ∀ p q : L, Commutes p q → Commutes q p := by
  sorry

end OMA.S_mo_481782
