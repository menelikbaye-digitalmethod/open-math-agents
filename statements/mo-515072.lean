import Mathlib

/-!
# Is βω product-decomposable?

Source: https://mathoverflow.net/questions/515072 (Dominic van der Zypen, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `(βω, +)` be the ultrafilter monoid on the collection of all ultrafilters on
`ω`. Are there monoids `M₀`, `M₁`, each consisting of more than one element, such that the
monoid `βω` is isomorphic to the product monoid `M₀ × M₁`? In the comments the author
confirms that the isomorphism is purely algebraic; no topology is involved.

`main` states that such monoids exist, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The sum of two ultrafilters `U`, `V` on `ℕ` is the ultrafilter of all sets `A` such that
  `{n | {m | n + m ∈ A} ∈ V} ∈ U`. This is Mathlib's addition of ultrafilters. The other
  common convention exchanges the roles of `U` and `V` and gives the opposite monoid, which is
  product-decomposable exactly when this one is.
* An isomorphism of monoids is a bijection which preserves the operation. A bijection between
  monoids which preserves the operation also preserves the identity.
* The monoids `M₀`, `M₁` are taken in `Type`, which is large enough: they have at most as
  many elements as `βω`.
-/

namespace OMA.S_mo_515072

/-- The sum of two ultrafilters on `ℕ`: `A ∈ U + V` if and only if
`{n | {m | n + m ∈ A} ∈ V} ∈ U`. -/
def usum (U V : Ultrafilter ℕ) : Ultrafilter ℕ :=
  (Ultrafilter.add (M := ℕ)).add U V

theorem main :
    ∃ (M₀ M₁ : Type) (_ : Monoid M₀) (_ : Monoid M₁) (e : Ultrafilter ℕ ≃ M₀ × M₁),
      Nontrivial M₀ ∧ Nontrivial M₁ ∧ ∀ U V : Ultrafilter ℕ, e (usum U V) = e U * e V := by
  sorry

end OMA.S_mo_515072
