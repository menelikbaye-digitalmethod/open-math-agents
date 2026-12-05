import Mathlib

/-!
# Contraction semigroup on Hilbert space

Source: https://mathoverflow.net/questions/273725 (André Henriques, CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `A` be an unbounded skew-adjoint operator on `H`, and let `P` be an unbounded
positive self-adjoint operator on `H`. Suppose that `D := D(A) ∩ D(P)` is a common dense core
for `A` and `P`, and let `A - P` be the strong sum of `A` and `-P` (the closure of
`(A - P)|_D`). Is `A - P` the generator of a strongly continuous contraction semigroup on `H`
(i.e., is `A - P` a maximally dissipative operator)?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `H` is a complex Hilbert space, and unbounded operators are linear maps defined on a
  subspace of `H` (Mathlib's `LinearPMap`). Skew-adjoint means `A* = -A`, self-adjoint means
  `P* = P`, both as equalities of operators with their domains; positive means
  `⟨x, P x⟩ ≥ 0` for `x` in the domain of `P`.
* `D` is a core for `A` when the closure of the restriction of `A` to `D` is `A`.
* The conclusion is stated in the form given by the source in parentheses, with "maximally
  dissipative" spelled out: the operator `T`, the closure of `(A - P)|_D`, satisfies
  `Re ⟨x, T x⟩ ≤ 0` on its domain, and `1 - T` maps the domain of `T` onto `H`. For a densely
  defined operator this is equivalent to generating a strongly continuous contraction
  semigroup (Lumer-Phillips theorem). Mathlib's difference `A - P` of partially defined
  operators has domain `D(A) ∩ D(P)`.

Status (not part of the statement): no answer was posted under the source; a comment notes
that dissipativity is immediate, so the content is the range condition.

Not stated here: the second question of the source (which extra assumptions would suffice).
-/

namespace OMA.S_mo_273725

universe u

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A P : H →ₗ.[ℂ] H),
      Dense (A.domain : Set H) → Dense (P.domain : Set H) →
      A.adjoint = -A → P.adjoint = P →
      (∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x))) →
      Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) →
      (A.domRestrict (A.domain ⊓ P.domain)).closure = A →
      (P.domRestrict (A.domain ⊓ P.domain)).closure = P →
      (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
        ∀ y : H, ∃ x : (A - P).closure.domain, (x : H) - (A - P).closure x = y := by
  sorry

end OMA.S_mo_273725
