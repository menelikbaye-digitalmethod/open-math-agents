import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Is there a prime degree endomorphism on supersingular elliptic curves?

Source: https://mathoverflow.net/questions/232844

The curve is defined over `GaloisField p 2`. Endomorphisms and cyclic subgroups are
geometric, so they are taken over the algebraic closure of that field. Supersingularity
is expressed by vanishing of the Hasse invariant. In odd characteristic the criterion
uses the coefficient of degree `p - 1` after completing the square. In characteristic
two it uses the vanishing of the Weierstrass coefficient `a₁`. See Silverman,
*The Arithmetic of Elliptic Curves*, Chapter V, Sections 3–4.

The first question uses the Vélu normal form for prime-to-characteristic endomorphisms.
An endomorphism of degree `ℓ` is separable and its kernel is a cyclic group of order `ℓ`.
The separable isogeny with that kernel is the Vélu quotient followed by a pointed
isomorphism, represented by a Weierstrass variable change. Conversely, every such
composition is an endomorphism of degree `ℓ`. See Silverman, Chapter III,
Corollary 4.11, and Theorem 1 of *Radical Isogenies*
(https://eprint.iacr.org/2020/1108).

For the second question, at the same given curve and prime, we ask whether there is a
cyclic subgroup `H` of order `ℓ` for which the Vélu quotient has the original
`j`-invariant. The quotient uses the full Weierstrass formulas in every characteristic.
-/

namespace OMA.S_mo_232844

open Polynomial WeierstrassCurve

/-- The Hasse-invariant criterion for a Weierstrass elliptic curve in characteristic `p`. -/
def Supersingular {F : Type*} [Field F] (p : ℕ) (E : WeierstrassCurve F) : Prop :=
  if p = 2 then E.a₁ = 0
  else (((4 : Polynomial F) * X ^ 3 + C E.b₂ * X ^ 2 +
    C (2 * E.b₄) * X + C E.b₆) ^ (p / 2)).coeff (p - 1) = 0

/-- The base change from the field with `p²` elements to its algebraic closure. -/
noncomputable abbrev geometricCurve {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (GaloisField p 2)) :
    WeierstrassCurve (AlgebraicClosure (GaloisField p 2)) :=
  E.map (algebraMap _ _)

open Classical in
/-- A cyclic subgroup of the indicated order on the elliptic curve. -/
structure CyclicKernel {F : Type*} [Field F] (E : WeierstrassCurve F) (ℓ : ℕ) where
  subgroup : AddSubgroup E.toAffine.Point
  finite : (subgroup : Set E.toAffine.Point).Finite
  cyclic : IsAddCyclic subgroup
  card : Nat.card subgroup = ℓ

open Classical in
/-- The nonidentity points of the kernel. -/
noncomputable def CyclicKernel.points {F : Type*} [Field F] {E : WeierstrassCurve F} {ℓ : ℕ}
    (H : CyclicKernel E ℓ) : Finset E.toAffine.Point :=
  H.finite.toFinset.erase 0

/-- The affine coordinates, with a default used only at the point at infinity. -/
def pointCoordinates {F : Type*} [Field F] {E : WeierstrassCurve F} :
    E.toAffine.Point → F × F
  | .zero => (0, 0)
  | .some x y _ => (x, y)

open Classical in
/-- Vélu's coefficient sums over the nonidentity kernel points. The terms involving
the horizontal derivative are summed over all points. The square of the vertical
derivative is counted once for each pair `{P, -P}`, including singleton pairs.
Points with the same affine x-coordinate are equal or negatives, and the square
has the same value on both points. The image finset therefore counts it once
without dividing by two. -/
noncomputable def veluQuotient {F : Type*} [Field F] {E : WeierstrassCurve F} {ℓ : ℕ}
    (H : CyclicKernel E ℓ) : WeierstrassCurve F :=
  let coords := H.points.image pointCoordinates
  let gx := fun (Q : F × F) => 3 * Q.1 ^ 2 + 2 * E.a₂ * Q.1 + E.a₄ - E.a₁ * Q.2
  let gy := fun (Q : F × F) => -2 * Q.2 - E.a₁ * Q.1 - E.a₃
  let v := ∑ Q ∈ coords, gx Q
  let w := (∑ Q ∈ coords, Q.1 * gx Q) +
    ∑ Q ∈ coords.image (fun Q => (Q.1, gy Q ^ 2)), Q.2
  { E with
    a₄ := E.a₄ - 5 * v
    a₆ := E.a₆ - E.b₂ * v - 7 * w }

/-- Existence of a separable endomorphism of degree `ℓ`, in Vélu normal form. -/
def HasPrimeDegreeEndomorphism {F : Type*} [Field F] (E : WeierstrassCurve F) (ℓ : ℕ) : Prop :=
  ∃ (H : CyclicKernel E ℓ) (C : VariableChange F), C • veluQuotient H = E

/-- The Vélu quotient by this particular kernel has the same `j`-invariant. -/
def VeluPreservesJ {F : Type*} [Field F] {E : WeierstrassCurve F} [E.IsElliptic] {ℓ : ℕ}
    (H : CyclicKernel E ℓ) : Prop :=
  ∃ _h : (veluQuotient H).IsElliptic, (veluQuotient H).j = E.j

/-- Both existence questions, for the given characteristic, curve and isogeny degree. -/
theorem main :
    ∀ (p ℓ : ℕ) [Fact p.Prime], ℓ.Prime → p.Coprime ℓ →
      ∀ (E : WeierstrassCurve (GaloisField p 2)) [E.IsElliptic], Supersingular p E →
        HasPrimeDegreeEndomorphism (geometricCurve E) ℓ ∧
          ∃ H : CyclicKernel (geometricCurve E) ℓ, VeluPreservesJ H := by
  sorry

end OMA.S_mo_232844
