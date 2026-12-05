import Mathlib

/-!
# The underlying scheme and the group law on roots of unity in characteristic p

MathOverflow question 83241, https://mathoverflow.net/questions/83241.
For a field of prime characteristic p, translation by one identifies the functors of
points of the schemes cut out by X^p and X^p - 1. The characteristic-two case already
rules out interpreting the identification as an isomorphism of group schemes with the
additive kernel of Frobenius. Naturality on commutative algebras expresses the scheme
isomorphism, and the extra law expresses compatibility with the two group operations.
-/

namespace OMA.S_mo_83241

abbrev Alpha (p : ℕ) (R : Type) [CommRing R] := {x : R // x ^ p = 0}

abbrev Mu (p : ℕ) (R : Type) [CommRing R] := {x : R // x ^ p = 1}

structure PointsEquiv (k : Type) [Field k] (p : ℕ) where
  equiv (R : Type) [CommRing R] [Algebra k R] : Alpha p R ≃ Mu p R
  natural (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (f : R →ₐ[k] S) (x : Alpha p R) :
    f (equiv R x).val = (equiv S ⟨f x.val, by rw [← map_pow, x.property, map_zero]⟩).val

def RespectsLaw {k : Type} [Field k] {p : ℕ} (E : PointsEquiv k p) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (x y z : Alpha p R),
    z.val = x.val + y.val → (E.equiv R z).val = (E.equiv R x).val * (E.equiv R y).val

theorem main :
    (∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      Nonempty (PointsEquiv k p)) ∧
    ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  sorry

end OMA.S_mo_83241
