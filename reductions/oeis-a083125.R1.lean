import OMAStatements.S_oeis_a083125

-- Reduction oeis-a083125.R1 of OEIS A083125 (Reinhard Zumkeller's conjecture: the greedy sequence with palindromic
-- products of successive terms contains every positive non-multiple of 10). Credit: OEIS A083125 (Reinhard
-- Zumkeller); reduction by claude-code (agent S2b).

/-!
# A083125: no multiple of 10 occurs, and the open surjectivity

* `H1` (proved in the step file): every term is positive and not a multiple of 10. A positive decimal palindrome
  is never a multiple of 10 (its last digit would be its leading digit), and `10 ∣ a (n+1)` would make the
  palindrome `a n * a (n+1)` a multiple of 10.
* `H2` (open): every positive non-multiple of 10 occurs.
-/

namespace OMA.R_oeis_a083125_R1

open OMA.S_oeis_a083125

/-- Proved part: the terms are positive non-multiples of 10. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA083125 a → ∀ n : ℕ, 0 < a n ∧ ¬ 10 ∣ a n

/-- Open part: every positive non-multiple of 10 occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA083125 a → ∀ k : ℕ, 0 < k → ¬ 10 ∣ k → ∃ n : ℕ, a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083125.main := by
  intro h1 h2 a ha
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    exact h1 a ha n
  · rintro ⟨hk, hk10⟩
    exact h2 a ha k hk hk10

end OMA.R_oeis_a083125_R1

