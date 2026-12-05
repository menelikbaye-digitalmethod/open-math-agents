import Mathlib

/-!
# The Mumford–Tate conjecture for abelian varieties over number fields

Fix a complex embedding of the number field and an integral basis of the
period lattice of the complex abelian variety. Every complex abelian variety
admits such a presentation. The basis identifies Betti homology with the
lattice and its ℓ-adic completion with the Tate module. At every level the
comparison sends a period divided by ℓ^m to its image in the abelian variety.
Dualizing both representations gives the usual first-cohomology formulation.

Multiplication by nonzero complex numbers gives the Hodge action. Its
smallest rational algebraic subgroup is tested on geometric points after
extension to ℚ_ℓ. Galois acts on the actual points of the same variety.
Every torsion point is algebraic over the number field, and each automorphism
of an algebraic closure over a finite extension extends to ℂ. Thus the
matrices obtained by restricting to automorphisms fixing that extension give
the usual restricted Galois image. The closure over a connectedness field
is the identity component, which is contained in the closure over every
finite extension.

The catalogue uses the connected-monodromy formulation. See David Zywina,
Determining monodromy groups of abelian varieties, Proposition 3.2,
Definition 4.1 and Conjecture 4.3, and Ben Moonen, Families of motives
and the Mumford–Tate conjecture, Conjecture 2.3.1.

https://en.wikipedia.org/wiki/Mumford%E2%80%93Tate_group
https://pi.math.cornell.edu/~zywina/papers/Monodromy.pdf
https://www.math.ru.nl/~bmoonen/Papers/FMMTC.pdf

Credit: @betaww
-/

namespace OMA.S_wpc_mumford_tate_conjecture

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry CategoryTheory.MonObj



/-- The complex spectrum with its structural map supplied by the given embedding of K. -/
abbrev complexBase (K : Type) [Field K] [Algebra K ℂ] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))

/-- The actual group-scheme points over the chosen complex embedding. -/
abbrev ComplexPoint (K : Type) [Field K] [Algebra K ℂ] (A : Over (Spec (.of K))) :=
  complexBase K ⟶ A

/-- Changing the coordinates of a point by a K-automorphism of ℂ. -/
def actOnPoint {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) : ComplexPoint K A := by
  let f : complexBase K ⟶ complexBase K :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap K ℂ))
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact σ.commutes a)
  exact f ≫ x

/-- The scheme point underlying a complex-valued point. -/
def pointSupport {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (P : ComplexPoint K A) : A.left :=
  (Scheme.SpecToEquivOfField ℂ A.left P.left).1

/-- Evaluate a regular section in ℂ at P using its residue-field map. The value
outside U is immaterial to the differentiability test on the inverse image of U. -/
def sectionValue {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (P : ComplexPoint K A) (U : A.left.Opens) (s : Γ(A.left, U)) : ℂ := by
  classical
  exact if h : pointSupport P ∈ U then
    (Scheme.SpecToEquivOfField ℂ A.left P.left).2 (A.left.evaluation U (pointSupport P) h s)
  else 0

/-- A complex uniformization of A with an ordered integral period basis.
Pullbacks of regular functions on affine opens test holomorphy in the actual
algebraic coordinates of A. -/
structure PeriodPresentation (K : Type) [Field K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] (g : ℕ) where
  periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)
  uniformize : (Fin g → ℂ) → ComplexPoint K A
  map_zero : uniformize 0 = 1
  map_add (z w : Fin g → ℂ) : uniformize (z + w) = uniformize z * uniformize w
  surjective : Function.Surjective uniformize
  kernel_iff (z : Fin g → ℂ) :
    uniformize z = 1 ↔ ∃ m : Fin (2 * g) → ℤ, periods (fun i => (m i : ℝ)) = z
  holomorphic (U : A.left.Opens) (_ : IsAffineOpen U) :
    IsOpen {z : Fin g → ℂ | pointSupport (uniformize z) ∈ U} ∧
    ∀ s : Γ(A.left, U), DifferentiableOn ℂ (fun z => sectionValue (uniformize z) U s)
      {z : Fin g → ℂ | pointSupport (uniformize z) ∈ U}


/-- Complex scalar multiplication on the universal cover, expressed in the
real coordinates of the chosen integral period basis. -/
noncomputable def hodgeMatrix {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  fun i j => periods.symm (fun a => z * periods (Pi.single j 1) a) i

/-- The point labelled by the residue vector a at level ℓ^m. The presentation
has exactly the integral period lattice as its kernel. -/
noncomputable def divisionPoint {g : ℕ} {Point : Type*}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ))
    (uniformize : (Fin g → ℂ) → Point) (ℓ m : ℕ) (a : Fin (2 * g) → ℕ) : Point :=
  uniformize (fun j => periods (fun i => (a i : ℝ)) j / (ℓ : ℂ) ^ m)

/-- A column of the integral ℓ-adic matrix describes the Galois image of one
period generator modulo ℓ^m, simultaneously for every m. -/
def describesTorsionAction {g : ℕ} {Point : Type*}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ))
    (uniformize : (Fin g → ℂ) → Point) (action : Point → Point)
    (ℓ : ℕ) [Fact ℓ.Prime] (M : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]) : Prop :=
  ∀ (m : ℕ) (j : Fin (2 * g)),
    action (divisionPoint periods uniformize ℓ m (Pi.single j 1)) =
      divisionPoint periods uniformize ℓ m
        (fun i => (PadicInt.toZModPow m (M.val i j)).val)

/-- Images after finite extensions of K, in the same period basis. The action
on points will be pullback along an actual automorphism of ℂ over K.
All the torsion points of the abelian variety are algebraic over K. -/
def torsionImages (K : Type) [Field K] [Algebra K ℂ] {g : ℕ} {Point : Type*}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ))
    (uniformize : (Fin g → ℂ) → Point) (action : (ℂ ≃ₐ[K] ℂ) → Point → Point)
    (ℓ : ℕ) [Fact ℓ.Prime] : Set (Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ])) :=
  {S | ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧
    S = {B | ∃ σ : ℂ ≃ₐ[K] ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) ∧
      ∃ M : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ],
        B = M.val.map (fun x => (x : ℚ_[ℓ])) ∧
        describesTorsionAction periods uniformize (action σ) ℓ M}}

/-- Equations on matrix entries cut out every closed locus relative to GL:
on GL, powers of the determinant can be cleared from the denominators. -/
abbrev EntryPolynomial (n : ℕ) (k : Type*) [CommRing k] :=
  MvPolynomial (Fin n × Fin n) k

/-- Evaluate a coefficient-field polynomial after extending scalars to the matrix field. -/
def zeroAtMatrix {n : ℕ} {k F : Type*} [Field k] [Field F] [Algebra k F]
    (f : EntryPolynomial n k) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  MvPolynomial.aeval (fun ij : Fin n × Fin n => M ij.1 ij.2) f = 0

def satisfiesEquations {n : ℕ} {k F : Type*} [Field k] [Field F] [Algebra k F]
    (equations : Set (EntryPolynomial n k)) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ f ∈ equations, zeroAtMatrix f M

/-- The complex zero locus of these rational equations, inside GL, is a subgroup. -/
def rationalGroupEquations {n : ℕ} (equations : Set (EntryPolynomial n ℚ)) : Prop :=
  ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
    ∀ h : Matrix.GeneralLinearGroup (Fin n) ℂ,
      h ∈ H ↔ satisfiesEquations equations (h : Matrix (Fin n) (Fin n) ℂ)

/-- Geometric points of the smallest rational algebraic subgroup containing the real
Hodge action. Rational equations are evaluated over each of the two coefficient fields. -/
def isMTPoint (n : ℕ) (hod : ℂ → Matrix (Fin n) (Fin n) ℝ) (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ_[ℓ])) : Prop :=
  ∀ equations : Set (EntryPolynomial n ℚ), rationalGroupEquations equations →
    (∀ z : ℂ, z ≠ 0 → IsUnit (hod z) ∧ satisfiesEquations equations (hod z)) →
    satisfiesEquations equations (g : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[ℓ]))

/-- A point satisfies each ℓ-adic equation that vanishes on a member of the family.
For images of Galois groups of all finite extensions, this gives precisely the geometric
points of the identity component of algebraic monodromy. -/
def inPotentialClosure (ℓ n : ℕ) [Fact ℓ.Prime]
    (families : Set (Set (Matrix (Fin n) (Fin n) ℚ_[ℓ])))
    (g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ_[ℓ])) : Prop :=
  ∀ f : EntryPolynomial n ℚ_[ℓ],
    (∃ image ∈ families, ∀ M ∈ image, zeroAtMatrix f M) →
    zeroAtMatrix f (g : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[ℓ]))

/-- The connected Mumford–Tate conjecture in the common period basis. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
      (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
      [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ)
      (P : PeriodPresentation K A g),
      {M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M} := by
  sorry

end

end OMA.S_wpc_mumford_tate_conjecture
