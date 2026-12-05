import Mathlib

/-!
# A representation function that is not multiplicative
For the question about the functions rₛ,ₖ and Song's hypotheses, this
shows r₂,₁ is not multiplicative: it takes values 1, 2, and 5 at the
coprime arguments 2, 3, and their product 6. We count ordered pairs of
positive integers, as in the question.
Source: https://mathoverflow.net/questions/291080
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_291080

def r (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1+p.2=n)).card

theorem main : r 2 = 1 ∧ r 3 = 2 ∧ r 6 = 5 ∧ Nat.Coprime 2 3 ∧
    r (2*3) ≠ r 2 * r 3 := by sorry
end OMA.S_mo_291080