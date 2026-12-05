import Mathlib

/-!
Source: https://mathoverflow.net/questions/434376

An action of the formal additive group on `Spf(Â)` in characteristic zero is the same as a
`k`-derivation `δ` of `Â` (via `exp(tδ)`), and `h` is invariant exactly when `δ h = 0`.
As the title says, the pair `(g, h)` is asked to be a local slice, so `h = δ g` must be
nonzero (`g = h = 0` would always do), and the action must be nontrivial (`δ ≠ 0`), as in the
algebraic case the question compares with. The formal scheme is the formal plane
`Spf(k[[x₁, x₂]])` studied in the answer, over any field `k` of characteristic zero.
-/

namespace OMA.S_mo_434376

theorem main : ∀ (k : Type) [Field k] [CharZero k]
    (δ : Derivation k (MvPowerSeries (Fin 2) k) (MvPowerSeries (Fin 2) k)), δ ≠ 0 →
      ∃ g h : MvPowerSeries (Fin 2) k, δ g = h ∧ δ h = 0 ∧ h ≠ 0 := by sorry

end OMA.S_mo_434376
