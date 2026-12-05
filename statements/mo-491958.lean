import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Existence of balanced big Cohen-Macaulay algebras

Source: https://mathoverflow.net/questions/491958

For every Noetherian local ring \(R\) with maximal ideal \(\mathfrak m\) and residue field \(k\),
the proposed algebra \(S\) is commutative and the structure map \(R \to S\) is injective.
Balanced big Cohen-Macaulay means that \(\mathfrak m S\) is proper and every system of
parameters of \(R\) is a regular sequence on the \(R\)-module \(S\). A system of parameters
has length equal to the Krull dimension and generates an ideal with radical \(\mathfrak m\).
The quotient \(S/\mathfrak m S\) must be isomorphic as a ring to \(k\) and admit a finite flat
resolution as an \(S\)-module.
-/

namespace OMA.S_mo_491958

universe u v

/-- A module has finite flat dimension if it admits a finite augmented flat resolution. -/
def HasFiniteFlatDimension (S : Type v) [CommRing S]
    (M : Type v) [AddCommGroup M] [Module S M] : Prop :=
  ∃ (C : ChainComplex (ModuleCat.{v} S) ℕ) (ε : C.X 0 →ₗ[S] M) (n : ℕ),
    Function.Surjective ε ∧
    Function.Exact (C.d 1 0).hom ε ∧
    (∀ i : ℕ, Function.Exact (C.d (i + 2) (i + 1)).hom (C.d (i + 1) i).hom) ∧
    (∀ i : ℕ, Module.Flat S (C.X i)) ∧
    (∀ i : ℕ, n < i → CategoryTheory.Limits.IsZero (C.X i))

/-- Does every Noetherian local ring admit an algebra with all the stated properties? -/
theorem main : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S),
      let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
      Function.Injective (algebraMap R S) ∧
      mS ≠ ⊤ ∧
      (∀ xs : List R, (xs.length : WithBot ℕ∞) = ringKrullDim R →
        (Ideal.ofList xs).radical = IsLocalRing.maximalIdeal R →
        RingTheory.Sequence.IsRegular S xs) ∧
      Nonempty ((S ⧸ mS) ≃+* IsLocalRing.ResidueField R) ∧
      HasFiniteFlatDimension S (S ⧸ mS) := by sorry

end OMA.S_mo_491958
