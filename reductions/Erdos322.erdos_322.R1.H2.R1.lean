import OMAReductions.R_Erdos322_erdos_322_R1

-- Reduction Erdos322.erdos_322.R1.H2.R1 of step Erdos322.erdos_322.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power & Cofinality Reduction of Erdős Problem 322 (`R1.H2.R1`)

Reduces `OMA.R_Erdos322_erdos_322_R1.H2` completely out of `ℝ`, `Real.rpow`, the real exponent
`c > 0`, and `Set.Infinite`: for every `k ≥ 4`, it suffices that there exists `m ≥ 1` such that
cofinally many `n` satisfy `n < (representationCount k n) ^ m`, lifting back with `c = 1 / m`
via `Set.infinite_of_forall_exists_gt`.
-/

namespace OMA.R_Erdos322_erdos_322_R1_H2_R1

open Erdos322

def H1 : Prop :=
  (∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    n < (representationCount k n) ^ m) →
  (
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite
  )

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    n < (representationCount k n) ^ m

theorem main : H1 → H2 → OMA.R_Erdos322_erdos_322_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos322_erdos_322_R1_H2_R1
