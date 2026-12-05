import Mathlib

/-!
# Stem extensions and quotients of Schur covers (MathOverflow 476575)

Let `G` be a finite group. A group `Γ` with a surjective homomorphism `π : Γ →* G`
is a stem extension of `G` if `ker π ≤ Z(Γ)` and `ker π ≤ [Γ, Γ]`.
A Schur cover of `G` is a finite stem extension `p : C →* G` of maximal order
among all finite stem extensions of `G`.

We formalize that:
1. Every stem extension `π : Γ →* G` of a finite group `G` is finite and arises
   as a quotient of some Schur cover `p : C →* G` (via a surjection `φ : C →* Γ`
   with `π ∘ φ = p`).
2. Conversely, for any Schur cover `p : C →* G` and any subgroup `N ≤ ker p`,
   `N` is normal in `C` and the induced quotient map `C ⧸ N →* G` is a stem
   extension of `G`.
-/

namespace OMA.S_mo_476575

universe u

/-- A surjective homomorphism `π : Γ →* G` is a stem extension if its kernel lies
in both the center and the commutator subgroup of `Γ`. -/
def IsStemExtension {G Γ : Type*} [Group G] [Group Γ] (π : Γ →* G) : Prop :=
  Function.Surjective π ∧ π.ker ≤ Subgroup.center Γ ∧ π.ker ≤ commutator Γ

/-- A Schur cover of a finite group `G` is a finite stem extension of maximal
cardinality among all finite stem extensions of `G`. -/
def IsSchurCover {G C : Type u} [Group G] [Group C] (p : C →* G) : Prop :=
  IsStemExtension p ∧ Finite C ∧
    ∀ (H : Type u) [Group H] [Finite H] (q : H →* G),
      IsStemExtension q → Nat.card H ≤ Nat.card C

/-- Every stem extension of a finite group `G` is finite and is a quotient of a
Schur cover of `G`; conversely, every quotient of a Schur cover by a subgroup of
its kernel is a stem extension of `G`. -/
theorem main :
    ∀ {G Γ : Type u} [Group G] [Finite G] [Group Γ] (π : Γ →* G),
      (IsStemExtension π →
        Finite Γ ∧
          ∃ (C : Type u) (_ : Group C) (p : C →* G) (φ : C →* Γ),
            IsSchurCover p ∧ Function.Surjective φ ∧ π.comp φ = p) ∧
      (∀ (C : Type u) [Group C] (p : C →* G), IsSchurCover p →
        ∀ (N : Subgroup C), N ≤ p.ker →
          N.Normal ∧
            ∀ [N.Normal] (q : C ⧸ N →* G),
              q.comp (QuotientGroup.mk' N) = p → IsStemExtension q) := by
  sorry

end OMA.S_mo_476575
