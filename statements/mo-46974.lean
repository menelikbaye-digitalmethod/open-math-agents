import Mathlib

/-!
# affineness vs geometric affineness

Source: https://mathoverflow.net/questions/46974
Credit: @xor2k

The question (MathOverflow 46974) reads, in full:
  Let $X$ be $k$-scheme of finite type, $k$ being a (perfect) field, and assume
  $X\otimes\overline{k}$ is affine. Is $X$ necessarily an affine scheme? What about if $X$ is a
  $k$-group scheme?

What is stated: the answer YES to the first question. For every field `k`, every scheme `X` with
a structure morphism `f : X ⟶ Spec k` of finite type and every algebraic closure `K` of `k`: if
the base change `X ×_{Spec k} Spec K` is an affine scheme, then `X` is an affine scheme.

Reading choices:
* A `k`-scheme is a scheme `X` together with a morphism `f : X ⟶ Spec k`.
* Of finite type means locally of finite type and quasi-compact (the usual definition; Mathlib
  has no single class for it): `LocallyOfFiniteType f` and `QuasiCompact f`.
* The algebraic closure of `k` is any field `K` with a `k`-algebra structure that is an algebraic
  closure of `k` (`IsAlgClosure k K`), in the same universe as `k`; Mathlib's own
  `AlgebraicClosure k` is one such `K`.
* `X ⊗ k-bar` is the fibre product of `f` and of `Spec K ⟶ Spec k`, the morphism induced by
  `algebraMap k K`; it is Mathlib's chosen pullback `Limits.pullback` in the category of schemes
  (being affine does not depend on the choice of the fibre product).
* Affine is `AlgebraicGeometry.IsAffine`: the canonical morphism to the spectrum of the ring of
  global sections is an isomorphism.
* The word (perfect) stands in parentheses in the question. The field is NOT assumed perfect
  here: the statement is made for every field, which contains the case of a perfect field.
* The second question (a `k`-group scheme) is not stated separately: a `k`-group scheme of
  finite type is in particular a `k`-scheme of finite type, so the statement answers it as well
  (the group structure is not needed).
* Nothing is assumed about separatedness; `X` may be empty (then both sides are affine).

The page had no answer in the data dump of April 2024 (later answers and edits were not seen).
The statement is a classical fact: being affine descends along faithfully flat quasi-compact
base change (EGA IV 2.7.1).
-/

universe u

namespace OMA.S_mo_46974

open AlgebraicGeometry CategoryTheory Limits

/-- A scheme of finite type over a field `k` whose base change to an algebraic closure of `k`
is affine is itself affine. -/
theorem main : ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) → IsAffine X := by
  sorry

end OMA.S_mo_46974
