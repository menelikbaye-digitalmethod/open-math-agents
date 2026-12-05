import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.PrimeCounting

/-!
OEIS A375522, conjecture of Rémy Sigrist and N. J. A. Sloane.
Formalization by Riccardo Trezzi with OpenAI Codex.
The multiplier is the nth prime, as in the OEIS programs and A375781.
The A375522 title currently writes k instead; this discrepancy is explicit
so that semantic review can check the intended prime version.
For deficit d, the least positive admissible denominator is floor(1/(p*d))+1.
The companion proof proves this minimality and refutes the claim at n = 42.
-/
namespace OMA.S_oeis_a375522

noncomputable def greedyStep (p : ℕ) (d : ℚ) : ℚ :=
  d - 1 / ((p : ℚ) * ((Nat.floor (1 / ((p : ℚ) * d)) : ℚ) + 1))
noncomputable def deficit : ℕ → ℚ
  | 0 => 1
  | n+1 => greedyStep (Nat.nth Nat.Prime n) (deficit n)

noncomputable def partialSum (n : ℕ) : ℚ := 1 - deficit n

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 4 → n ≠ 6 →
    ((partialSum n).den : ℤ) - (partialSum n).num = 1 := by
  sorry

end OMA.S_oeis_a375522
