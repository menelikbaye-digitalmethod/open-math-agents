import Mathlib

/-!
# On the eventually regular monoids and generally regular monoids

Source: https://mathoverflow.net/questions/260612
Credit: @faddat

The question defines: a monoid `S` is *eventually regular* if for every `s ∈ S` there exist a
natural number `n` and `x ∈ S` such that `s^n = s^n x s^n`; a monoid `S` is *generally regular*
if for every `s ∈ S` there exist a natural number `n` and `x ∈ S` such that `s^n = s^n x s`.
It then asks: We know that every eventually regular monoid is generally regular monoid. What can
we say about the converse? Is it true to say that a generally regular monoid is an eventually
regular monoid?

Interpretation choices.
* The exponent `n` is a positive natural number (`1 ≤ n`). This is the standard convention for
  eventually regular (pi-regular) semigroups, and it is forced here: with `n = 0` every monoid
  would trivially be eventually regular (`1 = 1 * 1 * 1`), and the remark that eventually regular
  implies generally regular (`s^n = s^n (x s^(n-1)) s`) uses `n ≥ 1`.
* Both properties are stated inline, with the monoid's own multiplication and powers.
* The statement below is the asked claim (generally regular implies eventually regular) for every
  monoid whose carrier is a type in `Type`.
-/

namespace OMA.S_mo_260612

/-- Every generally regular monoid is eventually regular (the claim asked about). -/
theorem main : ∀ (M : Type) [Monoid M],
    (∀ s : M, ∃ n : ℕ, 1 ≤ n ∧ ∃ x : M, s ^ n = s ^ n * x * s) →
    (∀ s : M, ∃ n : ℕ, 1 ≤ n ∧ ∃ x : M, s ^ n = s ^ n * x * s ^ n) := by
  sorry

end OMA.S_mo_260612
