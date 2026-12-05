import OMAStatements.S_mse_5038841
import Mathlib

/-!
# Reduction mse-5038841.R1: a Collatz process with an optional division by 5, starting values below 1000 and the open tail

The statement asks whether every `n ≥ 1` reaches `1` when an odd multiple of `5` may also be
divided by `5`. Every ordinary Collatz step is an allowed move, so the verified range of the
reduction `CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways)
carries over.

* `H1`: starting values `1 ≤ n < 1000`, a finite computation.
* `H2`: starting values from `1000` on, the open tail.
-/

-- Reduction mse-5038841.R1 of mse-5038841
-- Credit: @gitprivclaude

namespace OMA.R_mse_5038841_R1

/-- Starting values below `1000` reach `1`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → Relation.ReflTransGen OMA.S_mse_5038841.Move n 1

/-- Starting values from `1000` on reach `1`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → Relation.ReflTransGen OMA.S_mse_5038841.Move n 1

theorem main : H1 → H2 → type_of% @OMA.S_mse_5038841.main := by
  intro h1 h2 n hn
  by_cases c : n < 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_mse_5038841_R1
