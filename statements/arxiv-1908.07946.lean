import Mathlib

/-!
# Bounded morphisms of permutation modules

Shivam Arora, Ilaria Castellano, Ged Corob Cook, and Eduardo Martínez-Pedroza,
*Subgroups, hyperbolicity and cohomological dimension for totally
disconnected locally compact groups*, Proposition 4.1.
https://arxiv.org/abs/1908.07946

A permutation module is the space of finitely supported rational
coefficients on a group action. Finite generation is expressed by a
finite set meeting every orbit. Each equivariant linear map between
such modules is bounded for the coefficient ℓ¹ norms.
-/

namespace OMA.S_arxiv_1908_07946

def l1 {X : Type*} (x : X →₀ ℚ) : ℚ :=
  x.sum fun _ q => |q|

theorem main : ∀ (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (R : Finset X) (S : Finset Y),
    (∀ x : X, ∃ r ∈ R, ∃ g : G, g • r = x) →
    (∀ y : Y, ∃ s ∈ S, ∃ g : G, g • s = y) →
    ∀ φ : (X →₀ ℚ) →ₗ[ℚ] (Y →₀ ℚ),
    (∀ (g : G) (x : X →₀ ℚ),
      φ (x.equivMapDomain (MulAction.toPerm g)) =
        (φ x).equivMapDomain (MulAction.toPerm g)) →
    ∃ C : ℚ, 0 < C ∧ ∀ x, l1 (φ x) ≤ C * l1 x := by
  sorry

end OMA.S_arxiv_1908_07946
