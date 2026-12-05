import Mathlib

/-!
# Groupoids vs. action groupoids
Source: https://mathoverflow.net/questions/130950
Credit: @Aryan-Poonacha
Question 1 asks whether every connected Γ-groupoid is isomorphic to an action
Γ-groupoid. Question 2, on weak equivalences, is separate. Mikhail Borovoi's
answer of 2013-06-01 gives the negative answer and the five-object pair groupoid
argument. Only the Lean formalization is this submission’s own.

L is the strict action on arrows. Transport along an isomorphism's object bijection lets us use X for both object sets.
The hom-set equivalences preserve identities, composition and the action of Γ.
-/
namespace OMA.S_mo_130950

open CategoryTheory

universe u

theorem main : ∀ (Γ X : Type u) [Group Γ] [Groupoid.{u} X] [MulAction Γ X],
    Nonempty X → (∀ x y : X, Nonempty (x ⟶ y)) →
    ∀ L : ∀ (γ : Γ) (x y : X), (x ⟶ y) → ((γ • x) ⟶ (γ • y)),
      (∀ x y (f : x ⟶ y), HEq (L 1 x y f) f) →
      (∀ (γ δ : Γ) x y (f : x ⟶ y),
        HEq (L (γ * δ) x y f) (L γ (δ • x) (δ • y) (L δ x y f))) →
      (∀ (γ : Γ) x, L γ x x (𝟙 x) = 𝟙 (γ • x)) →
      (∀ (γ : Γ) x y z (f : x ⟶ y) (g : y ⟶ z),
        L γ x z (f ≫ g) = L γ x y f ≫ L γ y z g) →
      ∃ (G : Type u) (hG : Group G),
        letI : Group G := hG
        ∃ a : MulAction G X,
          letI : MulAction G X := a
          ∃ (ρ : Γ →* MulAut G)
            (e : ∀ x y : X, (x ⟶ y) ≃ {g : G // g • x = y}),
            (∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = (ρ γ g) • (γ • x)) ∧
            (∀ x, (e x x (𝟙 x)).val = 1) ∧
            (∀ x y z (f : x ⟶ y) (g : y ⟶ z),
              (e x z (f ≫ g)).val = (e y z g).val * (e x y f).val) ∧
            (∀ (γ : Γ) x y (f : x ⟶ y),
              (e (γ • x) (γ • y) (L γ x y f)).val = ρ γ (e x y f).val) := by
  sorry

end OMA.S_mo_130950
