import Mathlib
/-! # Lie Theory: Included in normalizer of a maximal Torus
https://mathoverflow.net/questions/143127

Necessary type A₁ case of the proposed assertion, in the double-cover model of
PSL₂(k) for odd q ≥ 5. A projective subgroup is specified by its full matrix
preimage (so its order is |K|/2). The maximal tori are the images of the
centralizers of regular semisimple determinant-one matrices: over the algebraic
closure these are the diagonal groups on the two eigenlines, whether split or
Frobenius-conjugate. For q ≥ 5 both kinds contain non-scalar elements.
-/
namespace OMA.S_mo_143127
abbrev M (k : Type) := k × k × k × k
namespace Mat
def mul {k : Type} [CommRing k] (x y : M k) : M k :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def adj {k : Type} [CommRing k] (x : M k) : M k := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
def det {k : Type} [CommRing k] (x : M k) := x.1*x.2.2.2-x.2.1*x.2.2.1
def reg {k : Type} [CommRing k] (x : M k) : Prop := det x = 1 ∧ (x.1+x.2.2.2)^2 ≠ 4
def comm {k : Type} [CommRing k] (x y : M k) : Prop := mul x y = mul y x
end Mat
open Mat
theorem main : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (r : ℕ) [CharP k r], r.Prime → r ≠ 2 → 5 ≤ Fintype.card k →
    ∀ K : Finset (M k), (1,0,0,1) ∈ K → (-1,0,0,-1) ∈ K →
    (∀ x ∈ K, det x = 1) → (∀ x ∈ K, ∀ y ∈ K, mul x y ∈ K) →
    Nat.Coprime (K.card / 2) r → ∃ t : M k, reg t ∧
      ∀ x ∈ K, ∀ u : M k, det u = 1 → comm t u → comm t (mul (mul x u) (adj x)) := by sorry
end OMA.S_mo_143127
