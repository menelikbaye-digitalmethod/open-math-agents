import Mathlib

/-!
# The primeness-measuring function delta(n): small values and the mod 4 observation

For `n ∈ ℕ` let `δ(n)` be the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n` and
`n ∣ a b`. The question states that iterating `δ` gives `D(6) = [6, 4, 1, 0, 0, ...]` and
`D(12) = [12, 17, 0, 0, ...]`, and observes that `δ(n) ≡ 1 (mod 4)` exactly when `4 ∣ n`, and
`δ(n) ≡ 0 (mod 4)` otherwise. This file formalizes the explicit values `δ(6) = 4`, `δ(4) = 1`,
`δ(1) = 0`, `δ(12) = 17`, `δ(17) = 0` and the mod 4 observation for `1 ≤ n ≤ 60`. The two
open questions about the asymptotics of `D(n)` and the mod 4 observation for all `n` are not
formalized.

Source: https://mathoverflow.net/questions/357963

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_357963

/-- `δ(n)`: the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n`, `n ∣ a * b`. -/
def delta (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card

theorem main : delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0) := by
  sorry

end OMA.S_mo_357963
