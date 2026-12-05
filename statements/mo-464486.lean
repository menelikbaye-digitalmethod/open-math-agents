import Mathlib

/-!
# A two-round hunting strategy

For the two-round case in the question, consider strategies that guess 0 in
the first round and then choose a second guess from {-2,-1,0,1,2} depending
on whether the first guess was correct. The sum of correct guesses over the
nine equally likely pairs of steps is at most 6, and guessing 0 in both rounds
attains 6. The corresponding expected number is 6/9 = 2/3. This treats the
specified class of strategies, not all first guesses.

Source: https://mathoverflow.net/questions/464486
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_464486

def step (i : Fin 3) : ℤ := (i.val : ℤ) - 1
def guess (i : Fin 5) : ℤ := (i.val : ℤ) - 2

def score (yes no : Fin 5) : ℕ := ∑ i : Fin 3, ∑ j : Fin 3,
    ((if step i = 0 then 1 else 0) +
    (if step i + step j = (if step i = 0 then guess yes else guess no) then 1 else 0))

theorem main : (∀ yes no : Fin 5, score yes no ≤ 6) ∧ score 2 2 = 6 := by sorry

end OMA.S_mo_464486