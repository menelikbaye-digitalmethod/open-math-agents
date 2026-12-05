import Mathlib

/-!
# A locally finite perfect `p`-group of infinite exponent whose proper subgroups have finite exponent

Source: https://mathoverflow.net/questions/440101
Credit: @petepp2

Is there a locally finite perfect `p`-group (for some prime `p`) of infinite exponent whose every
proper subgroup has finite exponent?

We state the positive answer. Locally finite means that every finitely generated subgroup is
finite; perfect means `[G, G] = G`; Mathlib's `Monoid.exponent` is `0` exactly when there is no
finite exponent.
-/

namespace OMA.S_mo_440101

/-- MathOverflow 440101. -/
theorem main : ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
    (∀ H : Subgroup G, H.FG → Finite H) ∧ commutator G = ⊤ ∧ Monoid.exponent G = 0 ∧
    ∀ H : Subgroup G, H ≠ ⊤ → Monoid.exponent H ≠ 0 := by
  sorry

end OMA.S_mo_440101
