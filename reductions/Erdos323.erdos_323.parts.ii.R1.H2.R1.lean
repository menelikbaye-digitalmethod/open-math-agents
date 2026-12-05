import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1

-- Reduction Erdos323.erdos_323.parts.ii.R1.H2.R1 of step Erdos323.erdos_323.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 323 part (ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos323_erdos_323_parts_ii_R1.H2` completely out of `=O[atTop]`, `ℝ`, rational
`Real.rpow` `x ^ (m / k)`, and `Filter.atTop` into the pure-`ℕ` polynomial-power bound
`x ^ m ≤ C * (Erdos323.f k m x) ^ k` for `3 ≤ m < k`, lifting back via `k`-th roots.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  (∀ k m : ℕ, 3 ≤ m → m < k → ∃ C X : ℕ, 1 ≤ C ∧ ∀ x : ℕ, X ≤ x →
    x ^ m ≤ C * (Erdos323.f k m x) ^ k) →
  (
    ∀ k m : ℕ, 3 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
        (fun (x : ℕ) ↦ (Erdos323.f k m x : ℝ))
  )

def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k → ∃ C X : ℕ, 1 ≤ C ∧ ∀ x : ℕ, X ≤ x →
    x ^ m ≤ C * (Erdos323.f k m x) ^ k

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1
