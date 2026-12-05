import Mathlib

/-!
# Reflexivity of the space $L^{p}_{0}(\mu)$

Source: https://mathoverflow.net/questions/328719
Credit: @lucataco

The question (asked by Dongyang Chen). Let `X` be a Banach lattice and let
`K = {x* ∈ B_{X*} : x* ≥ 0}`, a compact Hausdorff space under the weak-* topology. Let `μ` be a
regular Borel probability measure on `K`. Let `i_X : X → C(K)` be the embedding
`⟨i_X(x), x*⟩ = ⟨x*, x⟩`. Let `1 ≤ p < ∞`. Define a seminorm on the vector space `i_X(X)` by

  `|||f||| = (∫_K ⟨x*, |x|⟩^p dμ(x*))^(1/p)`,  for `f = i_X(x)`,

put `R = {f ∈ i_X(X) : |||f||| = 0}`, give `i_X(X)/R` the norm `‖[f]‖ = |||f|||`, and let
`L^p_0(μ)` be the completion of this normed space. The question then asks:

  Question 1. What is the dual of `L^p_0(μ)`?
  Question 2. Is `L^p_0(μ)` reflexive for `1 < p < ∞`?
  Question 3. Is `L^p_0(μ)` an `ℒ_p`-space?

Status on the page: the question has no answer and no comments.

What `main` states: Question 2, in the affirmative reading and in the generality of the question.
For every Banach lattice `X`, every regular Borel probability measure `μ` on `K` and every real
`p > 1`, the space `L^p_0(μ)` is reflexive.

Encoding.
* Scalars are real. A Banach lattice is a complete normed real vector space `X` with a lattice
  order that is compatible with addition (`IsOrderedAddMonoid X`) and with multiplication by
  positive scalars (`IsOrderedModule ℝ X`), and whose norm is a lattice norm: `|x| ≤ |y|` implies
  `‖x‖ ≤ ‖y‖` (`HasSolidNorm X`). Here `|x| = x ⊔ -x`.
* `posBall X` is the set `K`: the functionals `x*` in the dual with `‖x*‖ ≤ 1` and `x*(x) ≥ 0` for
  all `x ≥ 0`. It is a subset of `WeakDual ℝ X`, the dual of `X` with the weak-* topology, and
  carries the subspace topology and its Borel sigma-algebra.
* `μ` is a measure on the Borel sets of `K` that is a probability measure and is regular
  (`MeasureTheory.Measure.Regular`: finite on compact sets, outer regular, and inner regular on
  open sets with respect to compact sets).
* `tripleNorm X μ p x` is the number `|||i_X(x)||| = (∫_K ⟨x*, |x|⟩^p dμ(x*))^(1/p)`. Since `i_X`
  is injective, the seminorm is regarded as a function of `x ∈ X`, as in the displayed formula of
  the question. The integrand is a continuous bounded non-negative function on `K`, so the
  integral is an ordinary (Bochner) integral and the power is a real power of a non-negative real.
* The completion is described by its universal property instead of by a particular construction:
  a completion of the normed space `(i_X(X)/R, |||·|||)` is a Banach space `E` together with a
  linear map `j : X → E` with `‖j x‖ = |||i_X(x)|||` for all `x` and with dense range. (Such a `j`
  vanishes exactly on `R` and induces a linear isometry of `i_X(X)/R` onto a dense subspace of the
  complete space `E`.) Any two such pairs are isometrically isomorphic and at least one exists, so
  the statement that `L^p_0(μ)` is reflexive is expressed as: every such `E` is reflexive.
* `Reflexive E`: the canonical map of `E` into its bidual is surjective.
* `X` and `E` range over types in the lowest universe `Type`. A completion of a quotient of `X`
  lives in the same universe as `X`, so no completion is missed.

Not stated here: Question 1 (a description of the dual) and Question 3 (whether the space is an
`ℒ_p`-space). The case `p = 1` is not part of Question 2.
-/

namespace OMA.S_mo_328719

open MeasureTheory

/-- The set `K = {x* ∈ B_{X*} : x* ≥ 0}` of positive functionals of norm at most one, inside the
dual of `X` with the weak-* topology. -/
def posBall (X : Type) [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X] :
    Set (WeakDual ℝ X) :=
  {f | ‖WeakDual.toStrongDual f‖ ≤ 1 ∧ ∀ x : X, 0 ≤ x → 0 ≤ f x}

/-- `K` carries the Borel sigma-algebra of the weak-* topology. -/
noncomputable instance instMeasurableSpacePosBall (X : Type) [NormedAddCommGroup X] [Lattice X]
    [NormedSpace ℝ X] : MeasurableSpace (posBall X) :=
  borel (posBall X)

instance instBorelSpacePosBall (X : Type) [NormedAddCommGroup X] [Lattice X]
    [NormedSpace ℝ X] : BorelSpace (posBall X) :=
  ⟨rfl⟩

/-- The seminorm of the question, as a function of `x ∈ X`:
`|||i_X(x)||| = (∫_K ⟨x*, |x|⟩^p dμ(x*))^(1/p)`. -/
noncomputable def tripleNorm (X : Type) [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (μ : Measure (posBall X)) (p : ℝ) (x : X) : ℝ :=
  (∫ f : posBall X, (f.1 |x|) ^ p ∂μ) ^ (1 / p)

/-- A real normed space is reflexive if the canonical map into its bidual is surjective. -/
def Reflexive (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X]
    [IsOrderedAddMonoid X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
    (μ : Measure (posBall X)) [IsProbabilityMeasure μ] [μ.Regular] (p : ℝ), 1 < p →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (j : X →ₗ[ℝ] E),
      (∀ x : X, ‖j x‖ = tripleNorm X μ p x) → DenseRange j → Reflexive E := by
  sorry

end OMA.S_mo_328719
