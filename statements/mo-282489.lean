import Mathlib

/-!
MathOverflow 282489: Proof of this 'lemme connu' (SGA 1, Expose I, Corollary 10.12)

Let k be an infinite field and B a finite (commutative) k-algebra. If B is not a
product of separable field extensions of k, then there exists an element of B whose
minimal polynomial over k has degree greater than the separable degree of B
(defined as the sum of the separable degrees of the residue fields of B over k).
-/

namespace OMA.S_mo_282489

/-- A commutative `k`-algebra `B` is a finite product of separable field extensions of `k`. -/
def IsProdSeparableFields (k B : Type) [Field k] [CommRing B] [Algebra k B] : Prop :=
  ∃ (n : ℕ) (F : Fin n → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, Algebra k (F i)),
    (∀ i, Algebra.IsSeparable k (F i)) ∧ Nonempty (B ≃ₐ[k] ∀ i, F i)

/-- The separable degree of a finite commutative `k`-algebra `B`, defined as the sum of the
separable degrees `[B / m : k]_s` of its residue fields `B ⧸ m` for `m ∈ MaximalSpectrum B`. -/
noncomputable def algebraSepDegree (k B : Type) [Field k] [CommRing B] [Algebra k B] : ℕ :=
  ∑ᶠ m : MaximalSpectrum B,
    letI : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    Field.finSepDegree k (B ⧸ m.asIdeal)

/-- SGA 1, Expose I, Corollary 10.12 ('lemme connu'): If `k` is an infinite field and `B` is a
finite commutative `k`-algebra that is not a product of separable field extensions of `k`, then
there exists `b : B` whose minimal polynomial over `k` has degree strictly greater than the
separable degree `algebraSepDegree k B`. -/
theorem main :
    ∀ (k B : Type) [Field k] [Infinite k] [CommRing B] [Algebra k B] [Module.Finite k B],
      ¬ IsProdSeparableFields k B →
      ∃ b : B, algebraSepDegree k B < (minpoly k b).natDegree := by
  sorry

end OMA.S_mo_282489
