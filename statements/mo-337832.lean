import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Data.Finite.Defs

/-!
# Invertibility modulo the intersection of ideals in `C*`-algebras

Source: https://mathoverflow.net/questions/337832 (asked in August 2019).
Credit: @yhay81

An element `A` of a `C*`-algebra `𝒜` is invertible modulo a (two-sided, closed) ideal `𝒥` if
there is `B ∈ 𝒜` with `AB = I + K` and `BA = I + L` for some `K, L ∈ 𝒥`. For a family of ideals
`𝒥_k` (`k ∈ S`) the question states that `A` should be invertible modulo `⋂_k 𝒥_k` if and only
if `A` is invertible modulo every `𝒥_k` and the set of generalized inverses is bounded, and says:
"For finite sets `S` this is easy to see."

Stated here: that finite case, where boundedness of finitely many inverses is automatic: for a
finite index set `S`, `A` is invertible modulo `⋂_{k ∈ S} 𝒥_k` if and only if it is invertible
modulo each `𝒥_k`. It is stated for an arbitrary ring and two-sided ideals, which includes every
unital `C*`-algebra with closed two-sided ideals (no norm or closedness is used).

Not stated here: the case of infinite (possibly uncountable) `S`, which is the question.
-/

namespace OMA.S_mo_337832

/-- `a` is invertible modulo the intersection of the ideals `J k`, `k ∈ S`. -/
def InvModInter {R : Type} [Ring R] {S : Type} (J : S → TwoSidedIdeal R) (a : R) : Prop :=
  ∃ b : R, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k

/-- For finitely many ideals, invertibility modulo the intersection is invertibility modulo
each ideal. -/
theorem main :
    ∀ (R : Type) [Ring R] (S : Type) [Finite S] (J : S → TwoSidedIdeal R) (a : R),
      InvModInter J a ↔ ∀ k, ∃ b : R, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
  sorry

end OMA.S_mo_337832
