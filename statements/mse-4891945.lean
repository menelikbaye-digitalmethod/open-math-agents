import Mathlib

/-!
# Modular ratios for gaps six, thirty, and two hundred ten

Source: https://math.stackexchange.com/questions/4891945
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For modulus m, count residues whose two translates are both coprime
to m. At each of the three primorial moduli, compare the count for a
gap equal to the modulus with the count for gap two.
-/

namespace OMA.S_mse_4891945

def eligible (m g : ℕ) : ℕ :=
  ((List.range m).filter fun a => decide (a.Coprime m ∧ (a+g).Coprime m)).length

theorem main :
    (eligible 6 6 : ℚ) / eligible 6 2 = 2 ∧
    (eligible 30 30 : ℚ) / eligible 30 2 = 8/3 ∧
    (eligible 210 210 : ℚ) / eligible 210 2 = 16/5 := by
  sorry

end OMA.S_mse_4891945