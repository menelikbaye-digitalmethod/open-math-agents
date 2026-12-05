import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Annihilating functionals on the quantum torus

Source: https://mathoverflow.net/questions/513626
Credit: @alexbesp18

The condition `B = C*(U,V)` is expressed by norm-closed star generation. With the
universal-algebra presentation, the property also passes to every generated quotient.
Pullback by the quotient embeds the dual isometrically and preserves all of the right
translates that define absolute continuity, as well as the distance test for singularity.
A continuous
linear functional annihilates the norm-closed span of the analytic monomials exactly when it
vanishes on each monomial. The absolute-continuity and singularity predicates below use
intrinsic dual-norm descriptions of the Clouâtre–Timko decomposition.
-/

namespace OMA.S_mo_513626

universe u

variable {B : Type u} [CStarAlgebra B]

/-- Positivity and normalization for a continuous complex-linear functional. -/
def IsState (δ : B →L[ℂ] ℂ) : Prop :=
  δ 1 = 1 ∧ ∀ b : B, (δ (star b * b)).im = 0 ∧ 0 ≤ (δ (star b * b)).re

/-- The norm-closure description from Clouâtre–Timko, Theorem 2.7(i).
See https://arxiv.org/abs/2105.11295. -/
def AbsolutelyContinuous (Δ : Set (B →L[ℂ] ℂ)) (φ : B →L[ℂ] ℂ) : Prop :=
  ∃ δ ∈ Δ, φ ∈ closure {ψ : B →L[ℂ] ℂ | ∃ t : B, ∀ b : B, ψ b = δ (b * t)}

/-- Singularity in the decomposition of Theorem 3.5, expressed by distance to its
absolutely continuous subspace. If `p` is the supremum of the supports in `Δ`, the
singular component is `φ((1 - p)·)`. Cutting a functional by `1 - p` is contractive,
and subtracting the absolutely continuous component attains the distance. Equality
of the cut norm with `‖φ‖` forces `|φ|(p) = 0` by polar decomposition and
Cauchy–Schwarz. This uses the cut on the left of the argument, as in Theorem 3.5. -/
def Singular (Δ : Set (B →L[ℂ] ℂ)) (φ : B →L[ℂ] ℂ) : Prop :=
  ∀ ψ : B →L[ℂ] ℂ, AbsolutelyContinuous Δ ψ → ‖φ‖ ≤ ‖φ - ψ‖

theorem main :
    ∀ (B : Type u) [CStarAlgebra B] (q : ℂ), ‖q‖ = 1 →
      ∀ (U V : unitary B),
        (U : B) * (V : B) = q • ((V : B) * (U : B)) →
        (StarAlgebra.adjoin ℂ ({(U : B), (V : B)} : Set B)).topologicalClosure = ⊤ →
        ∀ (Δ : Set (B →L[ℂ] ℂ)), IsClosed Δ → Convex ℝ Δ → (∀ δ ∈ Δ, IsState δ) →
          ∀ (φa φs : B →L[ℂ] ℂ), AbsolutelyContinuous Δ φa → Singular Δ φs →
            (∀ m n : ℕ, (φa + φs) ((U : B) ^ m * (V : B) ^ n) = 0) →
            (∀ m n : ℕ, φa ((U : B) ^ m * (V : B) ^ n) = 0) ∧
            (∀ m n : ℕ, φs ((U : B) ^ m * (V : B) ^ n) = 0) := by
  sorry

end OMA.S_mo_513626
