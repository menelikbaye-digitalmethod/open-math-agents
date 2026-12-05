import Mathlib

/-!
# Commuting projections for the electromagnetic Stekloff problem

Martin Halla, *Electromagnetic Stekloff eigenvalues: approximation analysis*,
arXiv:1909.00689v2, Section 4, Assumptions 4.1 and 4.2.

The question is whether the finite-dimensional Galerkin approximations for the
original problem can admit the uniformly bounded projections in (25)–(29).
Write (V) for the volume (L²) space of vector fields and (B) for the
boundary (L²) space of tangential fields. The common domain of weak curl and
the square-integrable tangential trace has the norm from (2d).
Compactly supported smooth vector fields have zero trace and are dense in
(V). Constant vector fields belong to the common domain and some have
nonzero trace, since an outer unit normal cannot be parallel to all coordinate
vectors. We use these intrinsic properties to present the question in terms
of the graph of the two operators. The same obstruction will apply to every
such graph, irrespective of the shape of the domain.
-/

open Filter Set
open scoped Topology

namespace OMA.S_arxiv_1909_00689

/-- The graph of the two operators on their common domain of definition. -/
structure CurlTraceGraph (V B : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B] where
  domain : Submodule ℂ V
  curl : domain →ₗ[ℂ] V
  trace : domain →ₗ[ℂ] B
  denseZeroTrace : Dense ((↑) '' (LinearMap.ker trace : Set domain) : Set V)
  nonzeroTrace : trace ≠ 0

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

def Approximates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : ℕ → Submodule ℂ E) : Prop :=
  ∀ x : E, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ S n, ‖x - y‖ < ε

def IsProjector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E →L[ℂ] E) : Prop :=
  ∀ x, p (p x) = p x

def UniformlyBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ → E →L[ℂ] E) : Prop :=
  ∃ C : ℝ, ∀ n, ‖p n‖ ≤ C

def HasGalerkinProjections (D : CurlTraceGraph V B) : Prop :=
  ∃ (X : ℕ → Submodule ℂ D.domain) (Y : ℕ → Submodule ℂ V)
    (Z : ℕ → Submodule ℂ B)
    (p q : ℕ → V →L[ℂ] V) (r : ℕ → B →L[ℂ] B),
    (∀ n, Module.Finite ℂ (X n)) ∧
    (∀ u : D.domain, ∀ ε > 0, ∀ᶠ n in atTop, ∃ v ∈ X n,
      ‖((u : V) - (v : V))‖ ^ 2 + ‖D.curl u - D.curl v‖ ^ 2 +
        ‖D.trace u - D.trace v‖ ^ 2 < ε ^ 2) ∧
    (∀ n, IsProjector (p n) ∧ IsProjector (q n) ∧ IsProjector (r n)) ∧
    (∀ n, LinearMap.range (p n).toLinearMap = (X n).map D.domain.subtype) ∧
    (∀ n, Y n ≤ LinearMap.range (q n).toLinearMap ∧ Z n ≤ LinearMap.range (r n).toLinearMap) ∧
    UniformlyBounded p ∧ UniformlyBounded q ∧ UniformlyBounded r ∧
    Approximates Y ∧ Approximates Z ∧
    (∀ n (u : D.domain), ∃ v : D.domain, (v : V) = p n u ∧
      D.curl v = q n (D.curl u) ∧ D.trace v = r n (D.trace u))

theorem main :
    ∃ (V B : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
      (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (D : CurlTraceGraph V B),
      HasGalerkinProjections D := by
  sorry

end OMA.S_arxiv_1909_00689
