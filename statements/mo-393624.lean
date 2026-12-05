import Mathlib

/-!
# Anti-Fermat numbers: `aⁿ + bⁿ = cⁿ + k`

Source: https://mathoverflow.net/questions/393624
Credit: @petepp2

Call an integer `k` anti-Fermat if `aⁿ + bⁿ = cⁿ + k` for some positive integers `a, b, c` and
`n > 2` (e.g. `1`, since `9³ + 10³ = 12³ + 1`), and pro-Fermat otherwise (e.g. `0`, by Fermat's
Last Theorem). The poser strongly suspects, by a heuristic probability argument, that the density
of anti-Fermat numbers near `M` tends to `1` as `M → ∞`.

We state this for positive `k`: the proportion of anti-Fermat numbers among `1, …, M` tends to `1`.
-/

namespace OMA.S_mo_393624

/-- `k` is an anti-Fermat number. -/
def AntiFermat (k : ℤ) : Prop :=
  ∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 < n ∧ (a : ℤ) ^ n + (b : ℤ) ^ n = (c : ℤ) ^ n + k

/-- MathOverflow 393624: the anti-Fermat numbers have natural density `1` among positive
integers. -/
theorem main : Filter.Tendsto
    (fun M : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ M ∧ AntiFermat k}.ncard : ℝ) / M)
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_393624
