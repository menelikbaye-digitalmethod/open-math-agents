import Mathlib

/-!
# When is a maximal Cohen-Macaulay module of finite homological dimension?

Source: https://mathoverflow.net/questions/393697
Credit: @lucataco

The question: let `R` be a local Cohen-Macaulay Noetherian ring. A maximal Cohen-Macaulay
(mCM) module is an `R`-module `M` of finite type with `dim M = depth M = d` (where `d` is the
dimension of `R`), and `M` has finite projective dimension if it has a finite resolution by
projectives. The asker asks when an mCM module has finite projective dimension, and writes
explicitly: 'I suppose that the answer is not always, so a counter-example, or an indirect
proof of existence of such a counter-example, would be welcome.' This file states the claim
behind that request, namely that the answer is always: over every local Cohen-Macaulay
Noetherian ring, every maximal Cohen-Macaulay module has finite projective dimension.

Status on the page: no answer. In a comment, Hailong Dao points out that the
Auslander-Buchsbaum formula forces an mCM module of finite projective dimension to be
projective; the asker agrees in a comment.

Conventions.
* `depth R M` is the depth of `M` with respect to the maximal ideal: the supremum, in `ℕ∞`,
  of the lengths of `M`-regular sequences (in the sense of Mathlib's
  `RingTheory.Sequence.IsRegular`, which includes the condition `M ≠ (r₁,…,rₙ)M`) all of whose
  entries lie in the maximal ideal.
* `dim M` is Mathlib's `Module.supportDim R M` (the Krull dimension of the support of `M`) and
  `d` is `ringKrullDim R`. The ring `R` is Cohen-Macaulay when `depth R R = ringKrullDim R`.
* `M` is maximal Cohen-Macaulay when it is finitely generated and
  `depth R M = Module.supportDim R M = ringKrullDim R`. (This forces `M ≠ 0`.)
* Finite projective dimension is Mathlib's notion: `HasProjectiveDimensionLT M n` for some
  natural number `n` in the category of `R`-modules, which for modules is the existence of a
  projective resolution of finite length.
* Rings and modules are taken in `Type` (universe 0); this is not a restriction of substance.

The rest of the question (a criterion, or a description of the rings for which the answer is
always) is not stated here.
-/

namespace OMA.S_mo_393697

open CategoryTheory

/-- The depth of `M` over the local ring `R`: the supremum of the lengths of `M`-regular
sequences contained in the maximal ideal. -/
noncomputable def depth (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M]
    [Module R M] : ℕ∞ :=
  ⨆ (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs)
    (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R), (rs.length : ℕ∞)

/-- A local ring is Cohen-Macaulay when its depth equals its Krull dimension. -/
def IsCohenMacaulayLocalRing (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ((depth R R : ℕ∞) : WithBot ℕ∞) = ringKrullDim R

/-- A maximal Cohen-Macaulay module: finitely generated, with
`depth M = dim M = dim R`. -/
def IsMaximalCohenMacaulay (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M]
    [Module R M] : Prop :=
  Module.Finite R M ∧ ((depth R M : ℕ∞) : WithBot ℕ∞) = Module.supportDim R M ∧
    Module.supportDim R M = ringKrullDim R

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsCohenMacaulayLocalRing R →
      ∀ (M : Type) [AddCommGroup M] [Module R M], IsMaximalCohenMacaulay R M →
        ∃ n : ℕ, HasProjectiveDimensionLT (ModuleCat.of R M) n := by
  sorry

end OMA.S_mo_393697
