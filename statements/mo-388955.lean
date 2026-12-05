import Mathlib

/-!
# Mazur-Ulam bases in finite-dimensional Banach spaces

Source: https://mathoverflow.net/questions/388955 (Lviv Scottish Book, CC BY-SA 4.0).
Credit: @jeremyfo

The source: Definition. A basis `e_1, …, e_n` of a finite-dimensional Banach space `X` is
called Mazur-Ulam if all vectors `e_1, …, e_n` have norm one and every self-isometry
`f : S_X → S_X` of the unit sphere `S_X = {x ∈ X : ‖x‖ = 1}` that does not move the basic
vectors is the identity map of `S_X`. Banach spaces are considered over the field of real
numbers.

Problem 1. Has every finite-dimensional Banach space a Mazur-Ulam basis?

`main` states the positive answer to Problem 1. A counterexample is a proof of the negation
of `main`.

Reading choices, where the source leaves something implicit:
* A self-isometry of the unit sphere is a distance-preserving map `S_X → S_X` for the metric
  induced by the norm (Mathlib's `Isometry`). The sphere is compact, so such a map is
  automatically bijective.
* A basis of `X` is indexed by `Fin n` with `n` the dimension of `X`.

Status (not part of the statement): posed by Taras Banakh in the Lviv Scottish Book (2021).
The source remarks that the answer is affirmative in dimension at most `3`, and that the
problem is a special case of Tingley's problem, which is open. No answer was posted.

Not stated here: Problem 2 of the source (is every basis of norm-one vectors in a
finite-dimensional Banach space a Mazur-Ulam basis?).
-/

namespace OMA.S_mo_388955

universe u

/-- A basis `e` of the real normed space `X` is Mazur-Ulam: its vectors have norm one, and
every isometry of the unit sphere into itself that fixes each basis vector is the identity. -/
def IsMazurUlamBasis {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (e : Module.Basis (Fin n) ℝ X) : Prop :=
  (∀ i, ‖e i‖ = 1) ∧
    ∀ f : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1, Isometry f →
      (∀ x : Metric.sphere (0 : X) 1, (∃ i, e i = (x : X)) → f x = x) →
      ∀ x : Metric.sphere (0 : X) 1, f x = x

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      ∃ e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X, IsMazurUlamBasis e := by
  sorry

end OMA.S_mo_388955
