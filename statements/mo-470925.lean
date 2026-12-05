import Mathlib

/-!
Source: https://mathoverflow.net/questions/470925

For a residual Galois representation of a number field with target GL₂ over
the algebraic closure of the prime field, what is the smallest extension on
which the image lies in the identity component? The claimed answer is the
base field itself, including when the number field is totally real.

The ambient extension is the compositum of all finite Galois extensions
unramified at every finite place outside S. A residual representation has open
kernel for the Krull topology. Restriction to an intermediate field means
restricting to its pointwise fixing subgroup, and the bottom intermediate
field is the copy of the base field. The group scheme GL₂ in the special
fiber is the basic open where the generic determinant is nonzero. A matrix
gives its point in this open by evaluation of coordinate polynomials.
LSpice and naf explained the answer in the MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_470925

open scoped NumberField
open IsDedekindDomain

noncomputable def unramifiedField (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : IntermediateField F (AlgebraicClosure F) :=
  sSup {E | FiniteDimensional F E ∧ IsGalois F E ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

abbrev GLTwo (k : Type*) [Field k] := Matrix.GeneralLinearGroup (Fin 2) k
abbrev Coord (k : Type*) [Field k] := MvPolynomial (Fin 2 × Fin 2) k

noncomputable def glOpen (k : Type*) [Field k] : TopologicalSpace.Opens (PrimeSpectrum (Coord k)) :=
  PrimeSpectrum.basicOpen (Matrix.mvPolynomialX (Fin 2) (Fin 2) k).det

noncomputable def point {k : Type*} [Field k] (g : GLTwo k) : PrimeSpectrum (Coord k) :=
  let f := MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2)
  ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

def inIdentityComponent {k : Type*} [Field k] (g : GLTwo k) : Prop :=
  point g ∈ connectedComponentIn (glOpen k : Set _) (point (1 : GLTwo k))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ρ : ((unramifiedField F S) ≃ₐ[F] (unramifiedField F S)) →* GLTwo (AlgebraicClosure (ZMod p))),
    IsOpen (ρ.ker : Set ((unramifiedField F S) ≃ₐ[F] (unramifiedField F S))) →
    IsLeast {E : IntermediateField F (unramifiedField F S) |
      ∀ σ ∈ E.fixingSubgroup, inIdentityComponent (ρ σ)} ⊥ := by
  sorry

end OMA.S_mo_470925

