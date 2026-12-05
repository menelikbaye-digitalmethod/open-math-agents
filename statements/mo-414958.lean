import Mathlib

/-! # The Tate twist in the upper triangular cocycle
Source: https://mathoverflow.net/questions/414958

Work in the indicated triangular basis. The calculation works for any group
and coefficient ring; in the application `eps` is the cyclotomic character.
On the underlying additive group of A, M has scalar action by chi1/chi2;
its Tate twist M(1) has this action multiplied by eps.
-/
namespace OMA.S_mo_414958

theorem main : ∀ {G A : Type} [Group G] [CommRing A]
    (chi1 chi2 eps : G →* Aˣ) (rho : G →* Matrix (Fin 2) (Fin 2) A),
    (∀ g, rho g 0 0 = (chi1 g : A) * (eps g : A)) →
    (∀ g, rho g 1 0 = 0) → (∀ g, rho g 1 1 = (chi2 g : A)) →
    let phi := chi1 * chi2⁻¹
    let t := fun g => rho g 0 1 * (↑((chi2 g)⁻¹) : A)
    ∀ g h, t (g * h) = t g + ((phi g : A) * (eps g : A)) * t h := by sorry
end OMA.S_mo_414958
