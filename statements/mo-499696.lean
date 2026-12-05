import Mathlib

/-!
# Constructible versus globally constructible subsets of a quasi-compact space

Source: https://mathoverflow.net/questions/499696
Credit: @thomasfredrickson

The question (Exercise 10.28(a) of Görtz and Wedhorn, Algebraic Geometry I): let `X` be a
topological space and `C ⊆ X`. `C` is retro-compact if `C ∩ U` is quasi-compact for every
quasi-compact open `U ⊆ X`; globally constructible if it is a finite union of sets `U ∩ (X \ V)`
with `U`, `V` retro-compact open subsets of `X`; constructible if every point `x ∈ X` has an open
neighbourhood `U` such that `C ∩ U` is globally constructible in `U`. Claim: if `X` is
quasi-compact, then constructible and globally constructible coincide.

Formalization notes.
* `X` is an arbitrary topological space (`Type`), as in the source; quasi-compact is `CompactSpace X`
  and `IsCompact` (Mathlib's compactness does not include Hausdorff).
* `RetroCompact` is the source definition (it agrees with Mathlib's `IsRetrocompact`).
* A finite union is indexed by `Fin n`; `X \ V` is `Set.univ \ V`.
* `C ∩ U`, as a subset of the subspace `U`, is the preimage `Subtype.val ⁻¹' C`, and
  `GloballyConstructible` is then taken in the subspace topology of `U`.
* `main` is the claim for every quasi-compact `X` and every `C ⊆ X`.
-/

namespace OMA.S_mo_499696

/-- `C` is retro-compact in `X`: for every quasi-compact open `U ⊆ X`, `C ∩ U` is quasi-compact. -/
def RetroCompact {X : Type} [TopologicalSpace X] (C : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → IsCompact U → IsCompact (C ∩ U)

/-- `C` is a finite union of sets `U ∩ (X \ V)` with `U`, `V` retro-compact open subsets of `X`. -/
def GloballyConstructible {X : Type} [TopologicalSpace X] (C : Set X) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Set X),
    (∀ i, IsOpen (U i) ∧ RetroCompact (U i)) ∧ (∀ i, IsOpen (V i) ∧ RetroCompact (V i)) ∧
    C = ⋃ i, U i ∩ (Set.univ \ V i)

/-- Every point `x` has an open neighbourhood `U` such that `C ∩ U` is globally constructible
in the subspace `U`. -/
def Constructible {X : Type} [TopologicalSpace X] (C : Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    GloballyConstructible ((Subtype.val : U → X) ⁻¹' C)

theorem main :
    ∀ (X : Type) [TopologicalSpace X], CompactSpace X →
      ∀ C : Set X, Constructible C ↔ GloballyConstructible C := by
  sorry

end OMA.S_mo_499696
