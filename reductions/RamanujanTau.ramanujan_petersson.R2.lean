import FormalConjectures.Wikipedia.RamanujanTau

/-!
# Ramanujan–Petersson: an integer core `τ(p)² ≤ 4 p¹¹`

The target asks that `|τ(p)| ≤ 2 p^(11/2)` for every prime `p`, over the reals. `H2` is the integer core:
`τ(p)² ≤ 4 p¹¹` in `ℤ`. `H1` is the bridge: taking square roots, `|τ(p)| ≤ √(4 p¹¹) = 2 p^(11/2)`.
-/

-- Credit: @dogaozden

namespace OMA.R_RamanujanTau_ramanujan_petersson_R2

open Filter Asymptotics

/-- Bridge: the integer bound `τ(p)² ≤ 4 p¹¹` gives `|τ(p)| ≤ 2 p^(11/2)`. -/
def H1 : Prop :=
  (∀ p : ℕ, Prime p → RamanujanTau.τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11) →
    ∀ p : ℕ, Prime p → abs (RamanujanTau.τ p) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)

/-- Integer core: `τ(p)² ≤ 4 p¹¹` for every prime `p`. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → RamanujanTau.τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11

theorem main : H1 → H2 → type_of% @RamanujanTau.ramanujan_petersson := fun h1 h2 => h1 h2

end OMA.R_RamanujanTau_ramanujan_petersson_R2
