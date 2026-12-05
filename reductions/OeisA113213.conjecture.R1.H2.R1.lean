import OMAReductions.R_OeisA113213_conjecture_R1

-- Reduction OeisA113213.conjecture.R1.H2.R1 of step OeisA113213.conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reduction of the Cubic Big-O Bound in OEIS A113213 (`OeisA113213`)

Eliminates `Asymptotics.IsBigO`, `Filter.atTop`, and `ℝ` from `OMA.R_OeisA113213_conjecture_R1.H2`,
reducing `(fun n => (a n : ℝ)) =O[Filter.atTop] (fun n => (n ^ 3 : ℝ))` to the pure natural-number
eventual bound `∃ C N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤ C * n ^ 3`.
-/

namespace OMA.R_OeisA113213_conjecture_R1_H2_R1

open OeisA113213

def H1 : Prop :=
  (∃ C N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤ C * n ^ 3) →
  ((fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n ^ 3 : ℝ)))

def H2 : Prop :=
  ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤ C * n ^ 3

theorem main : H1 → H2 → OMA.R_OeisA113213_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA113213_conjecture_R1_H2_R1
