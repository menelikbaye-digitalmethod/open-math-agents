import Mathlib

/-! # Let $U \in V$ be universes. Is $U$-Sp always $V$-complete?
Source: https://mathoverflow.net/questions/393615

The obstruction is formulated at the homotopy-category level. In the
homotopy category of U-spectra, hom types are U-small, while the sphere has
at least two distinct endomorphisms (zero and identity in its stable
endomorphism group ℤ). An infinity-categorical product gives an ordinary
product in the homotopy category, by taking components of its mapping-space
universal property. The index type of this constant family of spheres is
in the successor universe, hence is V-small.
-/
namespace OMA.S_mo_393615
open CategoryTheory CategoryTheory.Limits
universe u v w

theorem main : ∀ (C : Type w) [Category.{v} C] (S : C),
    (∀ Y : C, Small.{u} (S ⟶ Y)) →
    (∃ a b : S ⟶ S, a ≠ b) →
    ¬ HasProduct (fun _ : (Σ i : Type u, i) => S) := by sorry

end OMA.S_mo_393615
