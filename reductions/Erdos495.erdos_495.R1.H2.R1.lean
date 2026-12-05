import OMAReductions.R_Erdos495_erdos_495_R1

-- Reduction Erdos495.erdos_495.R1.H2.R1 of step Erdos495.erdos_495.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Quantitative Diophantine Reduction of Erdős Problem 495 (`R1.H2.R1`)

Reduces the transcendental Littlewood conjecture subgoal `OMA.R_Erdos495_erdos_495_R1.H2`
completely out of `Filter.liminf` and `Filter.atTop` into the explicit quantitative
approximation bound: for every `m ≥ 1` and `M : ℕ`, there exists `n ≥ M` with
`(m : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1`.
In `H1`, we establish `liminf u atTop = 0` directly from `Filter.liminf_eq` via `csSup_le`
and `le_csSup`.
-/

namespace OMA.R_Erdos495_erdos_495_R1_H2_R1

open Filter

def H1 : Prop :=
  (∀ α β : ℝ,
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →
    (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
    (Transcendental ℚ α ∨ Transcendental ℚ β) →
    ∀ m M : ℕ, 1 ≤ m → ∃ n : ℕ, M ≤ n ∧
      (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1) →
  (
    ∀ α β : ℝ,
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →
      (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
      (Transcendental ℚ α ∨ Transcendental ℚ β) →
      liminf (fun n : ℕ ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) atTop = 0
  )

def H2 : Prop :=
  ∀ α β : ℝ,
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →
    (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
    (Transcendental ℚ α ∨ Transcendental ℚ β) →
    ∀ m M : ℕ, 1 ≤ m → ∃ n : ℕ, M ≤ n ∧
      (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos495_erdos_495_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos495_erdos_495_R1_H2_R1
