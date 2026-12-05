import Mathlib

/-! # Universal vectorial bi-extension as a scheme
Source: https://mathoverflow.net/questions/288073

We state the general scheme-theoretic construction used for the Poincare
biextension. Take `B = A × Aᵛ`, `L` the total space of the Poincare line
bundle, `z` its zero section, and `e` the map from the product of universal
vectorial extensions. The Poincare torsor is the complement of the zero
section. The theorem constructs a scheme representing its sheaf pullback:
its maps from every test scheme are precisely compatible pairs whose
line-bundle coordinate avoids the zero section. No representability of the
pullback is assumed. The hypotheses are more general than line bundles:
only the closedness of the zero section is needed.
-/
namespace OMA.S_mo_288073
open CategoryTheory AlgebraicGeometry

theorem main :
    ∀ (B L E : Scheme) (q : L ⟶ B) (z : B ⟶ L),
    IsClosedImmersion z → ∀ (e : E ⟶ B),
    ∃ (Q : Scheme) (r : Q ⟶ E) (s : Q ⟶ L),
      r ≫ e = s ≫ q ∧
      (∀ x : Q, s x ∉ Set.range z) ∧
      (∀ (T : Scheme) (a : T ⟶ E) (b : T ⟶ L),
        a ≫ e = b ≫ q → (∀ x : T, b x ∉ Set.range z) →
        ∃! h : T ⟶ Q, h ≫ r = a ∧ h ≫ s = b) := by sorry
end OMA.S_mo_288073
