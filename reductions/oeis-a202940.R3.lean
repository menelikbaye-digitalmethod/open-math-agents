import OMAStatements.S_oeis_a202940
import Mathlib

/-!
# Two-digit squares in the three-digit cube conjecture

H1 isolates and classifies the twelve roots for which the square also uses
at most two digits. A fourteen-place suffix calculation, the cubic expansion
at the first nonconstant digit, and incompatible leading digits give a proof
of H1. H2 asks for the remaining roots, whose square has at least three digits.

Related classification of A247047: https://github.com/lefttosolve2/open-math-agents/pull/154775
-/

namespace OMA.R_oeis_a202940_R3

/-- The full classification when the square has at most two distinct digits. -/
def H1 : Prop := ∀ n : ℕ, ¬ 10 ∣ n →
    (((Nat.digits 10 (n^2)).toFinset.card ≤ 2 ∧ (Nat.digits 10 (n^3)).toFinset.card ≤ 3) ↔
      n ∈ ([1,2,3,4,5,6,7,8,9,11,15,173] : List ℕ))

/-- The residual case in which the square has at least three distinct digits. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 10 ∣ n → 3 ≤ (Nat.digits 10 (n^2)).toFinset.card →
    (Nat.digits 10 (n^3)).toFinset.card ≤ 3 →
      n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543, 110011, 146796} : Finset ℕ) ∨
      ∃ k : ℕ, n = 10 ^ k + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202940.main := by
  intro h₁ h₂ n hn h10 hcube
  by_cases hs : (Nat.digits 10 (n^2)).toFinset.card ≤ 2
  · have hm := (h₁ n h10).mp ⟨hs,hcube⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | left; decide | right; exact ⟨0,by decide⟩ | right; exact ⟨1,by decide⟩
  · exact h₂ n hn h10 (by omega) hcube

end OMA.R_oeis_a202940_R3
