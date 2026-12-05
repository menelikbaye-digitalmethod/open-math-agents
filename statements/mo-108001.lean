import Mathlib

/-!
# A basic question on Stone-Čech compactification of ℤ

Source: https://mathoverflow.net/questions/108001
Credit: @huddster2000

The Stone-Čech compactification `βℤ` is the space of ultrafilters on `ℤ`, with `ℤ`
embedded as the principal ultrafilters, and the addition of `ℤ` extends to the usual
semigroup operation on `βℤ` (Mathlib's `Ultrafilter.add`, as used in Hindman's theorem).
The question asks whether the identity isomorphism of the additive group `ℤ` can be
extended to a semigroup isomorphism of `βℤ` which is not the identity and which still
preserves `βℤ \ ℤ` (no continuity is required).

The two usual conventions for the operation on `βℤ` are opposite to each other, so they
have the same semigroup isomorphisms.
-/

namespace OMA.S_mo_108001

/-- The semigroup operation on `βℤ` extending addition on `ℤ`. -/
noncomputable def bAdd (U V : Ultrafilter ℤ) : Ultrafilter ℤ :=
  Ultrafilter.add.add U V

/-- The image of `ℤ` in `βℤ`: the principal ultrafilters. -/
def principal : Set (Ultrafilter ℤ) := Set.range (pure : ℤ → Ultrafilter ℤ)

theorem main : ∃ φ : Ultrafilter ℤ ≃ Ultrafilter ℤ,
    (∀ U V, φ (bAdd U V) = bAdd (φ U) (φ V)) ∧
    (∀ n : ℤ, φ (pure n) = pure n) ∧
    φ '' principalᶜ = principalᶜ ∧
    φ ≠ Equiv.refl _ := by
  sorry

end OMA.S_mo_108001
