import Mathlib
/-! # Blow-up of projective four-space along a smooth surface
https://mathoverflow.net/questions/195560

Intersection-ring formulation. X, E and S are the Chow rings of the blow-up,
exceptional divisor and centre; r is exceptional restriction and p is pullback
from the centre. H,h denote hyperplanes, D the exceptional class, z the dual
tautological class, k the surface canonical class, and t its second Chern class.
The inputs are the divisor integration rule, projective bundle rules and the
normal bundle Chern identities from the tangent sequence. Degrees stand for
integration (extended by zero outside top degree).
-/
namespace OMA.S_mo_195560
theorem main : ∀ (X E S : Type*) [CommRing X] [CommRing E] [CommRing S]
    (r : X →+* E) (p : S →+* E) (dx : X →+ ℤ) (de : E →+ ℤ) (ds : S →+ ℤ)
    (H D K : X) (z : E) (h k t n m : S),
    K = -5*H+D → dx (H^4) = 1 → r H = p h → r D = -z →
    (∀ a, dx (D*a) = de (r a)) → z^2 + p n*z + p m = 0 →
    (∀ a, de (p a) = 0) → (∀ a, de (p a*z) = ds a) →
    n = 5*h+k → t - k*n + m = 10*h^2 →
    dx (K^4) = 625 - 65*ds (h^2) + 15*ds (h*k) - ds t := by sorry
end OMA.S_mo_195560
