import Mathlib
/-! # Spin-c structures for a null homologous knot
Source: https://mathoverflow.net/questions/91023

Affine Mayer–Vietoris formulation: E is H¹ of the exterior; A, B, C
are H² of Y, its knot exterior, and the boundary torus. In meridian and
Seifert longitude coordinates the Seifert surface dual maps to (1,0),
and the solid torus contributes (0,n). The two exactness conditions
are the relevant Mayer–Vietoris segment. S and T are the Spin-c torsors
of Y and the exterior; U parametrizes Spin-c structures on zero surgery.
R and R₀ are restriction. Boundary compatibility records that both
solid-torus fillings restrict to the unique Spin-c structure of Chern
class zero on the boundary torus.
-/
namespace OMA.S_mo_91023
theorem main : ∀ {E A B C : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {S T U : Type*} [AddTorsor A S] [AddTorsor B T]
    (i : E →+ ℤ × ℤ) (δ : ℤ × ℤ →+ A) (r : A →+ B) (j : B →+ C),
    (∃ e, i e = (1,0)) →
    (∀ e n, δ (i e + (0,n)) = 0) →
    (∀ a, r a = 0 ↔ ∃ x, δ x = a) →
    (∀ b, j b = 0 ↔ ∃ a, r a = b) →
    ∀ (R : S → T) (R₀ : U → T), (∀ a s, R (a +ᵥ s) = r a +ᵥ R s) →
    (∀ u s, j (R₀ u -ᵥ R s) = 0) →
    ∀ u, ∃! s, R s = R₀ u := by sorry
end OMA.S_mo_91023
