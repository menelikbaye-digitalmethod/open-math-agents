import OMAReductions.R_oeis_a331784_R1_H2_R1

/-!
# Reduction oeis-a331784.R1.H2.R1.H2.R1: ratio scale k = 2 vs k ≥ 3

The parent asks for two-sided integer-ratio bounds on
`Nat.count P2 (x+1) * log(log x)` for every scale `k ≥ 2`. That family
splits into the seed scale `k = 2` (H1) and the tighter scales `k ≥ 3` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a331784_R1_H2_R1_H2_R1

open OMA.S_oeis_a331784
open scoped Classical

/-- Two-sided integer-ratio bounds at the seed scale `k = 2`. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((2 - 1 : ℕ) : ℝ) * (x : ℝ) ≤
      (2 : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ∧
    (2 : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ≤
      ((2 + 1 : ℕ) : ℝ) * (x : ℝ)

/-- Two-sided integer-ratio bounds at every scale `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((k - 1 : ℕ) : ℝ) * (x : ℝ) ≤
      (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ∧
    (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (x : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a331784_R1_H2_R1.H2 := by
  intro h2 hrest k hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact h2
  · have : 3 ≤ k := by omega
    exact hrest k this

end OMA.R_oeis_a331784_R1_H2_R1_H2_R1
