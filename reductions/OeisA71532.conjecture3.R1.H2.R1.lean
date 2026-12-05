import OMAReductions.R_OeisA71532_conjecture3_R1

-- Reduction OeisA71532.conjecture3.R1.H2.R1 of step OeisA71532.conjecture3.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Logarithm Lower-Bound Reduction for OEIS A071532 (`OeisA71532`)

Eliminates `ℝ`, `c > 0`, `∀ᶠ`, `Filter.atTop`, `Real.log`, and division from
`OMA.R_OeisA71532_conjecture3_R1.H2`, reducing `c ≤ (a n : ℝ) / Real.log n ^ 2` equivalently to
the pure integer inequality `(((Nat.log 2 n + 1) ^ 2 : ℕ) : ℤ) ≤ (k : ℤ) * a n`.
-/

namespace OMA.R_OeisA71532_conjecture3_R1_H2_R1

open Filter OeisA71532

def H1 : Prop :=
  (∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℤ) ≤ (k : ℤ) * a n) →
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ((a n : ℝ)) / (Real.log (n : ℝ) ^ 2))

def H2 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℤ) ≤ (k : ℤ) * a n

theorem main : H1 → H2 → OMA.R_OeisA71532_conjecture3_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA71532_conjecture3_R1_H2_R1
