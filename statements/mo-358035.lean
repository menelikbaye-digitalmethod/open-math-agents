import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Alternating binomial sum asymptotics

Source: https://mathoverflow.net/questions/358035 (David Bevan, 20 April 2020).

For `0 < α < 1 / 2` and even `k = 2 * m`, consider the alternating binomial sum
`S(α, m) = ∑_{j=0}^{⌊α * k⌋} (-1)^j * choose m j * choose (⌊α * k^2⌋ - j * k) k`.
Then `S(α, m) > 0` for all sufficiently large `m`, and
`lim_{m → ∞} ((log S(α, m)) / (2 * m) - log (2 * m)) = c(α)`,
where `c(α) = inf_{t > 0} (α * t + (1 / 2) * log (1 - exp (-t)) - log t) < 1 + log α`
is the exact saddle-point value (of the form `1 + log α - h(α)` with `h(α) > 0`).
-/

namespace OMA.S_mo_358035

/-- The alternating binomial sum `S_k` for even `k = 2 * m`. -/
noncomputable def S (α : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.floor (α * (2 * m : ℝ)) + 1),
    (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
      (Nat.choose (Nat.floor (α * (2 * m : ℝ) ^ 2) - j * (2 * m)) (2 * m) : ℝ)

/-- The saddle-point objective `α * t + (1 / 2) * log (1 - exp (-t)) - log t` for `t > 0`. -/
noncomputable def saddleObj (α t : ℝ) : ℝ :=
  α * t + (1 / 2 : ℝ) * Real.log (1 - Real.exp (-t)) - Real.log t

/-- The limiting constant `c_α = inf_{t > 0} saddleObj α t`. -/
noncomputable def c (α : ℝ) : ℝ :=
  sInf (saddleObj α '' Set.Ioi 0)

/-- For `0 < α < 1 / 2`, the alternating binomial sum `S(α, m)` is eventually positive and
`(log S(α, m)) / (2 * m) - log (2 * m)` converges to `c(α) < 1 + log α`. -/
theorem main :
    ∀ α : ℝ, 0 < α → α < 1 / 2 →
      c α < 1 + Real.log α ∧
      (∀ᶠ m : ℕ in Filter.atTop, 0 < S α m) ∧
      Filter.Tendsto
        (fun m : ℕ => Real.log (S α m) / (2 * (m : ℝ)) - Real.log (2 * (m : ℝ)))
        Filter.atTop (nhds (c α)) := by
  sorry

end OMA.S_mo_358035
