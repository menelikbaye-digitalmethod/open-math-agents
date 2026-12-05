import Mathlib

/-! Bipolar Minds, MathOverflow 478461 (2024-09-08),
https://mathoverflow.net/questions/478461 . The edit asks whether `a+b=n+k`
is necessary and sufficient for a commuting square in Δ to be relative
bicartesian. The final edit asserts this without proof. We use ordinary Δ
(nonempty finite ordinals), as in Stacks Project, Tag 0164; Tim Campion
points out in the thread that some intersections can be empty.

The middle of the author's figure uses the epi/mono factorizations of the
four legs, a pushout of the two top epis, a pullback of the two bottom monos,
and two mixed commuting squares. The dotted maps on the outside are the
common quotient of the top two epis relative to their source, and the common
face of the two bottom monos relative to their target. The dotted quotient
is the identity precisely when there is no proper common epi factor: the
top legs have the same fibers as their epi parts. Dually the dotted face is
the identity precisely when no proper face contains both lower images.
In skeletal Δ an isomorphism is an identity up to equality of objects. -/
namespace OMA.S_mo_478461

open CategoryTheory CategoryTheory.Limits SimplexCategory

def HasMiddle {K A B N : SimplexCategory} (α : K ⟶ A) (β : K ⟶ B)
    (φ : A ⟶ N) (ψ : B ⟶ N) : Prop :=
  ∃ (U V X S T : SimplexCategory) (e : K ⟶ U) (f : K ⟶ V)
    (i : U ⟶ A) (j : V ⟶ B) (g : A ⟶ S) (h : B ⟶ T)
    (p : S ⟶ N) (q : T ⟶ N) (u : U ⟶ X) (v : V ⟶ X) (s : X ⟶ S) (t : X ⟶ T),
    Epi e ∧ Epi f ∧ Mono i ∧ Mono j ∧ Epi g ∧ Epi h ∧ Mono p ∧ Mono q ∧
    e ≫ i = α ∧ f ≫ j = β ∧ g ≫ p = φ ∧ h ≫ q = ψ ∧
    IsPushout e f u v ∧ IsPullback s t p q ∧ u ≫ s = i ≫ g ∧ v ≫ t = j ≫ h

def RelativeBicartesian {K A B N : SimplexCategory} (α : K ⟶ A) (β : K ⟶ B)
    (φ : A ⟶ N) (ψ : B ⟶ N) : Prop :=
  HasMiddle α β φ ψ ∧
  (∀ (Q : SimplexCategory) (e : K ⟶ Q) (u : Q ⟶ A) (v : Q ⟶ B),
    Epi e → e ≫ u = α → e ≫ v = β → IsIso e) ∧
  (∀ (F : SimplexCategory) (m : F ⟶ N) (u : A ⟶ F) (v : B ⟶ F),
    Mono m → u ≫ m = φ → v ≫ m = ψ → IsIso m)

theorem main : ∀ (K A B N : SimplexCategory) (α : K ⟶ A) (β : K ⟶ B)
    (φ : A ⟶ N) (ψ : B ⟶ N), α ≫ φ = β ≫ ψ →
    (A.len + B.len = N.len + K.len ↔ RelativeBicartesian α β φ ψ) := by sorry

end OMA.S_mo_478461
