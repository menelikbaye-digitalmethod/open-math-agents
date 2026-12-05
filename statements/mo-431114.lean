import Mathlib

/-!
# Nonabelian complement groups for plane curves with unramified normalization

Source: https://mathoverflow.net/questions/431114 (Serge Lvovski, 2022-09-24; CC BY-SA).
Credit: @Toolbloxindex

The question asks for an irreducible complex projective plane curve whose normalization
morphism is unramified and whose complement has a noncommutative fundamental group.
Could you help me with examples of curves with this property for which $\pi_1(\mathbb P^2-C)$ is not commutative?

Conventions: The curve is reduced and is represented by an irreducible homogeneous
polynomial in three variables over ℂ, with variables indexed by Fin 3. Projective points use
Mathlib's Projectivization with the quotient topology from nonzero complex triples.
In chart i, the i-th homogeneous coordinate is set to 1, and the other coordinates
are indexed in order by Fin 2. Unramified normalization means that at each curve point
the germ is a finite union of smooth complex analytic branches. Each branch is the zero
germ of a function analytic on a neighborhood and with nonzero complex Fréchet derivative
at the point. The complement has the subspace topology and uses Mathlib's FundamentalGroup.
The complement is path connected, so the noncommutativity condition is independent
of the basepoint.

Not stated here: The comments' claims about cuspidal curves, Milnor fibers, or the abelian
complement group of a quartic with one simple triple point.
-/

namespace OMA.S_mo_431114

/-- The projectivization of the three-dimensional complex coordinate space. -/
abbrev ComplexProjectivePlane := Projectivization ℂ (Fin 3 → ℂ)

/-- The complex projective topology induced by the quotient from nonzero triples. -/
noncomputable local instance : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- The projective points represented by nonzero vectors on which the polynomial vanishes. -/
def projectiveZeroLocus (F : MvPolynomial (Fin 3) ℂ) : Set ComplexProjectivePlane :=
  Projectivization.mk' ℂ '' {v : {v : Fin 3 → ℂ // v ≠ 0} | F.eval v.val = 0}

/-- The zero locus in the affine chart where the i-th projective coordinate is set to 1. -/
def affineZeroLocus (F : MvPolynomial (Fin 3) ℂ) (i : Fin 3) : Set (Fin 2 → ℂ) :=
  {z | F.eval (Fin.insertNth i (1 : ℂ) z) = 0}

/-- At each point, the germ is a finite union of smooth complex analytic hypersurface germs. -/
def HasSmoothBranches (S : Set (Fin 2 → ℂ)) : Prop :=
  ∀ x ∈ S, ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ x ∈ U ∧
    ∃ (k : ℕ) (g : Fin (k + 1) → (Fin 2 → ℂ) → ℂ),
      (∀ j, AnalyticOnNhd ℂ (g j) U ∧ g j x = 0 ∧ fderiv ℂ (g j) x ≠ 0) ∧
      (∀ y ∈ U, (y ∈ S ↔ ∃ j, g j y = 0))

theorem main :
    ∃ F : MvPolynomial (Fin 3) ℂ,
      Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ i : Fin 3, HasSmoothBranches (affineZeroLocus F i)) ∧
      (∃ x : ↥((projectiveZeroLocus F)ᶜ),
        ¬ IsMulCommutative (FundamentalGroup ↥((projectiveZeroLocus F)ᶜ) x)) := by
  sorry

end OMA.S_mo_431114
