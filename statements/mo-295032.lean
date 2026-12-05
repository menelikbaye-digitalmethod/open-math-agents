import Mathlib

/-!
# Closures of orbits of holomorphic actions of complex algebraic groups

Source: https://mathoverflow.net/questions/295032 (MathOverflow question 295032, CC BY-SA).

The question: let G be a complex algebraic group (reductive if necessary) acting holomorphically
on a complex manifold X. Does the closure of every G-orbit contain a closed orbit? (For algebraic
actions on algebraic varieties this is a standard result, Borel, Linear Algebraic Groups, 1.8.)

This file states the claim in the special case where G is the additive group (ℂ, +) (the
complex algebraic group G_a) and X is an open subset U of ℂ × ℂ. The special case is implied
by the claim of the question, so a counterexample to `main` is a counterexample to the claim.

Reading choices:
- A holomorphic action of (ℂ, +) on U is a map `φ : ℂ → ℂ × ℂ → ℂ × ℂ` with `φ 0 x = x` and
  `φ (s + t) x = φ s (φ t x)` for `x ∈ U`, which maps U into U, and such that the map
  `(t, x) ↦ φ t x` is complex differentiable (that is, holomorphic) on `ℂ × U`.
- The orbit of x is the set of all `φ t x`, `t ∈ ℂ`. Closures are taken in X = U, that is, the
  closure in ℂ × ℂ intersected with U; an orbit O ⊆ U is closed in U iff `closure O ∩ U ⊆ O`.
- The closure of the orbit of x contains a closed orbit iff some `y ∈ U` in the closure of the
  orbit of x has an orbit that is closed in U (the orbit of such a y lies in that closure).

Status: the answer (score 2) says no: take a translation flow on a complex torus whose orbits are
dense, with G = ℂ. We refute `main` with our own example of the same kind: on
U = {(z, w) : z ≠ 0, w ≠ 0} let t act by `(z, w) ↦ (exp t * z, exp (√2 * t) * w)`. No orbit is
closed in U: `(z, -w)` lies in the closure of the orbit of `(z, w)` (irrationality of √2) but not
on it. The April 2024 Stack Exchange data dump was used; later answers were not seen.

Not stated: the variant in which G is assumed reductive (the post allows this extra assumption
if necessary; the counterexample above uses the non-reductive group G_a), and actions of other
groups or on manifolds that are not open subsets of ℂ × ℂ.
-/

namespace OMA.S_mo_295032

/-- The orbit of `x` under the action `φ` of the additive group `ℂ`. -/
def orbit (φ : ℂ → ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ) : Set (ℂ × ℂ) :=
  Set.range fun t => φ t x

/-- `φ` is a holomorphic action of the additive group `ℂ` on the set `U`. -/
def IsHolAction (U : Set (ℂ × ℂ)) (φ : ℂ → ℂ × ℂ → ℂ × ℂ) : Prop :=
  (∀ x ∈ U, φ 0 x = x) ∧ (∀ s t : ℂ, ∀ x ∈ U, φ (s + t) x = φ s (φ t x)) ∧
    (∀ t : ℂ, ∀ x ∈ U, φ t x ∈ U) ∧
    DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => φ p.1 p.2) (Set.univ ×ˢ U)

/-- For every holomorphic action of `(ℂ, +)` on an open subset `U` of `ℂ × ℂ`, the closure of
every orbit contains an orbit that is closed in `U`. -/
theorem main : ∀ U : Set (ℂ × ℂ), IsOpen U → ∀ φ : ℂ → ℂ × ℂ → ℂ × ℂ, IsHolAction U φ →
    ∀ x ∈ U, ∃ y ∈ U, y ∈ closure (orbit φ x) ∧ closure (orbit φ y) ∩ U ⊆ orbit φ y := by
  sorry

end OMA.S_mo_295032
