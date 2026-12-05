import OMAStatements.S_mo_511049
import Mathlib

/-! Split by the parity of m. Write x = 2m - 1, so q = 8m^2 - 8m + 1 = 2x^2 - 1.
For even m the claim follows from quadratic reciprocity: if q divides 2^m - 1 then
x^(2m) = 1 mod q, and (q - 1)/2 = 2m(2m - 2), so x is a quadratic residue mod q by
Euler's criterion; but (x/q) = (q/x) = (-1/x) = -1 because q = 1 mod 4, q = -1 mod x
and x = 3 mod 4. Odd m is the remaining case: there x is a residue and no such
obstruction is available.
Credit: @noaholland (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_511049_R1

def H1 : Prop := ∀ m : ℕ, 1 < m → Even m → (8 * m ^ 2 - 8 * m + 1).Prime →
    ¬ (8 * m ^ 2 - 8 * m + 1) ∣ 2 ^ m - 1

def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → (8 * m ^ 2 - 8 * m + 1).Prime →
    ¬ (8 * m ^ 2 - 8 * m + 1) ∣ 2 ^ m - 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_511049.main := by
  intro h1 h2 m hm hq
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m hm he hq
  · exact h2 m hm ho hq

end OMA.R_mo_511049_R1
