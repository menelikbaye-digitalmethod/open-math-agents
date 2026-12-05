import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H1.R1.H2

/-!
Split the compulsory-prime alternative: exactly one of 607 or 991 lies in the pool.
The simultaneous case is ruled out using the global lower bound 607 on every pool element.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R2
open Finset

private theorem not_choice_both {R : Finset ℕ} (h607 : 607 ∈ R) (h991 : 991 ∈ R)
    (alt : 607 ∈ R ∧ 991 ∉ R ∨ 607 ∉ R ∧ 991 ∈ R) : False := by
  rcases alt with ⟨_, n991⟩ | ⟨n607, _⟩
  · exact n991 h991
  · exact n607 h607

private theorem not_choice_neither {R : Finset ℕ} (h607 : 607 ∉ R) (h991 : 991 ∉ R)
    (alt : 607 ∈ R ∧ 991 ∉ R ∨ 607 ∉ R ∧ 991 ∈ R) : False := by
  rcases alt with ⟨hin, _⟩ | ⟨_, hin⟩
  · exact h607 hin
  · exact h991 hin

/-- Count dyadic 257-supply slots when 607 is the compulsory root in the pool. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (a e i j : ℕ) (R U : Finset ℕ),
    a % 16 = 8 → U ⊆ R → 488 ≤ a → ¬257 ∣ a → (∀ s : ℕ, s.Prime → s ∣ a / 8 → 61 ≤ s) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → e = 1 + ∑ r ∈ R, (r + 1).factorization 257 → 178 ≤ j →
    607 ∈ R → 991 ∉ R →
    (∀ r ∈ R, 607 ≤ r ∧ r.Prime ∧ ¬3 ∣ r + 1 ∧ ¬5 ∣ r + 1 ∧ ¬7 ∣ r + 1) →
    j = 1 + ∑ r ∈ U, (r + 1).factorization 257 →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 18 * (∏ r ∈ R, (r + 1)) = 2 ^ (a + 1) * 257 ^ e * 131347 * (∏ r ∈ R, r) →
    (∃ u v : ℕ, (u, v) ∈ ([(0, 1), (5, 19), (8, 223), (5, 31), (13, 19 * 223),
      (10, 19 * 31), (13, 223 * 31), (18, 131347)] : List (ℕ × ℕ)) ∧
      (2 ^ a + 1) * 2 ^ u * (∏ r ∈ U, (r + 1)) = 2 ^ i * 257 ^ j * v * (∏ r ∈ U, r)) →
    (U.filter (fun r => 257 ∣ r + 1)).card ≤ C

/-- Count dyadic 257-supply slots when 991 is the compulsory root in the pool. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (a e i j : ℕ) (R U : Finset ℕ),
    a % 16 = 8 → U ⊆ R → 488 ≤ a → ¬257 ∣ a → (∀ s : ℕ, s.Prime → s ∣ a / 8 → 61 ≤ s) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → e = 1 + ∑ r ∈ R, (r + 1).factorization 257 → 178 ≤ j →
    607 ∉ R → 991 ∈ R →
    (∀ r ∈ R, 607 ≤ r ∧ r.Prime ∧ ¬3 ∣ r + 1 ∧ ¬5 ∣ r + 1 ∧ ¬7 ∣ r + 1) →
    j = 1 + ∑ r ∈ U, (r + 1).factorization 257 →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 18 * (∏ r ∈ R, (r + 1)) = 2 ^ (a + 1) * 257 ^ e * 131347 * (∏ r ∈ R, r) →
    (∃ u v : ℕ, (u, v) ∈ ([(0, 1), (5, 19), (8, 223), (5, 31), (13, 19 * 223),
      (10, 19 * 31), (13, 223 * 31), (18, 131347)] : List (ℕ × ℕ)) ∧
      (2 ^ a + 1) * 2 ^ u * (∏ r ∈ U, (r + 1)) = 2 ^ i * 257 ^ j * v * (∏ r ∈ U, r)) →
    (U.filter (fun r => 257 ∣ r + 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  refine ⟨Nat.max C1 C2, ?_⟩
  intro a e i j R U ha sub big no257 factors pos div jle esum jbig choice pool jsum eqn alloc
  by_cases h607 : 607 ∈ R
  · by_cases h991 : 991 ∈ R
    · exact (not_choice_both h607 h991 choice).elim
    · rcases choice with _ | ⟨n607, _⟩
      · exact (h1 a e i j R U ha sub big no257 factors pos div jle esum jbig h607 h991 pool jsum eqn alloc).trans
          (Nat.le_max_left _ _)
      · exfalso
        exact absurd h607 n607
  · by_cases h991 : 991 ∈ R
    · rcases choice with ⟨n607, _⟩ | _
      · exfalso
        exact absurd n607 h607
      · exact (h2 a e i j R U ha sub big no257 factors pos div jle esum jbig h607 h991 pool jsum eqn alloc).trans
          (Nat.le_max_right _ _)
    · exact (not_choice_neither h607 h991 choice).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R2