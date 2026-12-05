import Mathlib

/-!
# First Betti number of a Reeb graph is not greater than that of the space?

Source: https://mathoverflow.net/questions/280806 (Alexander Gelbukh, 10 September 2017)
Credit: @sobrien032

Question (MathOverflow 280806, Alexander Gelbukh, 2017).

"It is well-known that $\beta_1(R(f))\le\beta_1(X)$, where $\beta_1$ is the first Betti
number (number of loops), $X$ is a topological space, $f:X\to\mathbb R$ a continuous
funcion, and $R(f)$ its Reeb graph, i.e., the space of contours of $f$ (connected
components of levels of $f$): see, e.g., Computational Topology: An Introduction
by Edelsbrunner & Harer, page 141."

"Where am I wrong?"

"And even if this particular counterexample is wrong, still how to prove that
$R(f)$ does not have other cycles?"

`main` states the universal first Betti number inequality questioned in the post.

Conventions:
* `X` ranges over all topological spaces, and `f : C(X, ℝ)` is an arbitrary continuous
  real-valued function. The relation `contour f` identifies points in the same connected
  component of one level set. `Reeb f` has the quotient topology.
* `bettiOne X` is the dimension of Mathlib's first singular homology with rational
  coefficients. Rational singular homology is the usual first Betti number here,
  consistent with the post's value for the Warsaw circle. Cardinal-valued dimension
  accommodates infinite first Betti numbers. `ULift` places the rational coefficient
  module in the universe of the space.
* The Warsaw circle motivates the question and is a proposed witness. The request to
  identify an error and the conditional request for a cycle-lifting argument concern
  the proposed disproof and proof of the inequality. They do not add hypotheses to
  the inequality. The motivating images, bibliographic links and request for an
  explanation have no separate formal assertion in `main`.
-/

open Set Topology AlgebraicTopology

namespace OMA.S_mo_280806

universe v

variable {X : Type v} [TopologicalSpace X]

/-- Two points lie on the same contour if they share a connected level component. -/
def contour (f : C(X, ℝ)) : Setoid X where
  r x y := y ∈ connectedComponentIn (f ⁻¹' {f x}) x
  iseqv := by
    have level {x y : X} (h : y ∈ connectedComponentIn (f ⁻¹' {f x}) x) :
        f y = f x :=
      connectedComponentIn_subset (f ⁻¹' {f x}) x h
    refine ⟨fun x ↦ mem_connectedComponentIn rfl, ?_, ?_⟩
    · intro x y h
      rw [level h, ← connectedComponentIn_eq h]
      exact mem_connectedComponentIn rfl
    · intro x y z h₁ h₂
      rwa [level h₁, ← connectedComponentIn_eq h₁] at h₂

/-- The Reeb space with Mathlib's quotient topology. -/
abbrev Reeb (f : C(X, ℝ)) := Quotient (contour f)

/-- First singular homology with rational coefficients. -/
noncomputable def H1 (X : TopCat.{v}) : ModuleCat.{v} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{v} ℚ) 1).obj (ModuleCat.of ℚ (ULift.{v} ℚ))).obj X

/-- The first Betti number, allowing infinite dimensions. -/
noncomputable def bettiOne (X : Type v) [TopologicalSpace X] : Cardinal.{v} :=
  Module.rank ℚ (H1 (TopCat.of X))

theorem main : ∀ (X : Type v) [TopologicalSpace X] (f : C(X, ℝ)),
    bettiOne (Reeb f) ≤ bettiOne X := by
  sorry

end OMA.S_mo_280806
