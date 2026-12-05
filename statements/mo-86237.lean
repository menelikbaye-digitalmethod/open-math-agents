import Mathlib

/-!
# Detecting linear dependence on multiplicative groups

Source: https://mathoverflow.net/questions/86237 (Tzanko Matev, 2012-01-20; CC BY-SA).
Credit: @Toolbloxindex

Let G = $\mathbb{G}_m^2/\mathbb{Q}$ and let $\Gamma \subseteq G(\mathbb{Q})$ be a free abelian group of rank 2. Assume that the set of primes $p$ for which $\Gamma \mod p$ is cyclic has positive density. Does this imply that $\Gamma$ is contained in a proper algebraic subgroup of G?

Conventions: The split torus over a field has points given by pairs of units, and
rank two means a multiplicative group isomorphism with the additive group
$\mathbb{Z}^2$. For a natural prime $p$, reduction uses the residue field
`ZMod p` and is defined on a rational unit when it reduces to a unit there.
The reduction of $\Gamma$ is used at primes where every element reduces, and
cyclicity is `IsCyclic` of the resulting subgroup. Density is natural density
relative to primes, taken as a real limit of counts up to $N+2$ with
$N \in \mathbb{N}$ and denominator `Nat.primeCounting (N + 2)`.
A proper algebraic subgroup is a subgroup of the torus points over
$\overline{\mathbb{Q}}$ cut out there by polynomials over $\mathbb{Q}$, using
`MvPolynomial.zeroLocus` in the two torus coordinates. Properness is strict
containment in the geometric torus. Rational points are included by scalar
extension.

Not stated here: nothing.
-/

namespace OMA.S_mo_86237

open scoped Classical

/-- Pairs of units, giving the points of the split two-dimensional torus. -/
abbrev TorusPoints (R : Type*) [Monoid R] := Rˣ × Rˣ

/-- The residue of a rational coordinate, with the denominator invertible at prime `p`. -/
abbrev ReducesCoordinateTo (p : ℕ) (q : ℚ) (z : ZMod p) : Prop :=
  (q.den : ZMod p) ≠ 0 ∧ z * (q.den : ZMod p) = (q.num : ZMod p)

/-- A torus point reduces to another torus point if both coordinates reduce to its units. -/
abbrev ReducesTo {p : ℕ} (x : TorusPoints ℚ) (y : TorusPoints (ZMod p)) : Prop :=
  ReducesCoordinateTo p x.1.val y.1.val ∧ ReducesCoordinateTo p x.2.val y.2.val

/-- The primes where every element of the subgroup reduces and the reduced image is cyclic. -/
def cyclicReductionPrimes (Γ : Subgroup (TorusPoints ℚ)) : Set ℕ :=
  {p | p.Prime ∧
    (∀ x : Γ, ∃ y : TorusPoints (ZMod p), ReducesTo x.val y) ∧
    IsCyclic ↥(Subgroup.closure {y : TorusPoints (ZMod p) | ∃ x : Γ, ReducesTo x.val y})}

/-- Positivity of the natural density of a set relative to all primes. -/
def HasPositivePrimeDensity (S : Set ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range (N + 3)).filter (fun p => p.Prime ∧ p ∈ S)).card : ℝ) /
          (Nat.primeCounting (N + 2) : ℝ))
      Filter.atTop (nhds d)

/-- A rational torus point viewed over the algebraic closure of the rationals. -/
noncomputable def geometricPoint (x : TorusPoints ℚ) : TorusPoints (AlgebraicClosure ℚ) :=
  let f := Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom
  (f x.1, f x.2)

/-- A geometric subgroup defined by a polynomial zero locus over the rationals in the torus. -/
def IsAlgebraicSubgroup (H : Subgroup (TorusPoints (AlgebraicClosure ℚ))) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin 2) ℚ),
    ∀ x : TorusPoints (AlgebraicClosure ℚ),
      (x ∈ H ↔ ![x.1.val, x.2.val] ∈ MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I)

theorem main :
    ∀ Γ : Subgroup (TorusPoints ℚ),
      (Nonempty (Multiplicative (ℤ × ℤ) ≃* Γ) →
        (HasPositivePrimeDensity (cyclicReductionPrimes Γ) →
          ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
            H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧
              ∀ x : Γ, geometricPoint x.val ∈ H)) := by
  sorry

end OMA.S_mo_86237
