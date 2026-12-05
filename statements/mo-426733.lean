import Mathlib

/-!
# Numbers with three Pythagorean partners in geometric progression
Two positive integers m, n are Pythagorean partners if m^2 + n^2 is a perfect square.
The question reports that 1365 has the partners 196, 728, 2704 and that 1456 has the
partners 735, 2730, 10140, each time with the three partners in geometric progression
and the gcd of the four numbers equal to 1. This file formalizes exactly these two
explicit examples stated in the question (not the question about which numbers have
this property).

Source: https://mathoverflow.net/questions/426733
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_426733

/-- `m` and `n` are Pythagorean partners. -/
def IsPartner (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ IsSquare (m ^ 2 + n ^ 2)

theorem main : ∀ p : ℕ × List ℕ, p ∈ [(1365, [196, 728, 2704]), (1456, [735, 2730, 10140])] →
    ∃ a b c : ℕ, p.2 = [a, b, c] ∧
      IsPartner p.1 a ∧ IsPartner p.1 b ∧ IsPartner p.1 c ∧
      a * c = b ^ 2 ∧ a < b ∧ b < c ∧
      Nat.gcd p.1 (Nat.gcd a (Nat.gcd b c)) = 1 := by sorry

end OMA.S_mo_426733
