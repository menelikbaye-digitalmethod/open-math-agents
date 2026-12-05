import Mathlib

/-!
# The recursion a_i(n) = a_i(pi(n)) + a_i(n - pi(n)), case i = 1

The question defines, for a fixed i, a_i(n) = a_i(pi(n)) + a_i(n - pi(n)) with
a_i(n) = 1 for n <= i, where pi is the prime-counting function. The definition is
formalized for every i >= 1 (the guard `n <= max i 1` equals `n <= i` for i >= 1 and
makes the recursion well-founded). The question remarks that "by definition it is
obvious that a_1(n) = n"; this theorem formalizes exactly that remark: for i = 1,
a_1(n) = n for all n >= 1. (The limit question for i >= 2 is not formalized.)

Source: https://mathoverflow.net/questions/367997
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_367997

/-- `a i n`: a_i(n) = 1 for n <= i, otherwise a_i(pi(n)) + a_i(n - pi(n)). -/
def a (i : ℕ) (n : ℕ) : ℕ :=
  if _h : n ≤ max i 1 then 1 else a i (Nat.primeCounting n) + a i (n - Nat.primeCounting n)
termination_by n
decreasing_by
  all_goals
    have hlt : Nat.primeCounting n < n := by
      have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
        intro p hp
        rw [Nat.mem_primesLE] at hp
        simp only [Finset.mem_Icc]
        exact ⟨hp.2.two_le, hp.1⟩
      have := Finset.card_le_card hs
      rw [Nat.primesLE_card_eq_primeCounting] at this
      simp at this
      omega
    have hpos : 0 < Nat.primeCounting n := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]; omega
  · omega
  · omega

theorem main : ∀ n : ℕ, 1 ≤ n → a 1 n = n := by sorry

end OMA.S_mo_367997
