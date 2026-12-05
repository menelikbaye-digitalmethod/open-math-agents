import Mathlib

/-!
# OEIS A116909: Curling Number Conjecture

Source: https://oeis.org/A116909
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

The curling number of a nonempty finite sequence `L` is the largest integer `k ≥ 1`
such that `L` can be written as `X ++ Y ++ ... ++ Y` with `k` consecutive copies of
some nonempty suffix block `Y`.

Conjecture (Curling Number Conjecture): Starting from any nonempty finite sequence
of natural numbers and repeatedly appending its curling number eventually produces 1.
-/

namespace OMA.S_oeis_a116909

def HasTailRepeat (L : List ℕ) (k : ℕ) : Prop :=
  ∃ X Y : List ℕ, Y ≠ [] ∧ L = X ++ (List.replicate k Y).flatten

noncomputable def curlingNumber (L : List ℕ) : ℕ :=
  sSup { k : ℕ | HasTailRepeat L k }

noncomputable def curlingStep (L : List ℕ) : List ℕ :=
  L ++ [curlingNumber L]

theorem main :
    ∀ L : List ℕ, L ≠ [] →
      ∃ n : ℕ, curlingNumber (curlingStep^[n] L) = 1 := by
  sorry

end OMA.S_oeis_a116909
