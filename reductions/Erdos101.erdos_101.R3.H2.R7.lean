import OMAReductions.R_Erdos101_erdos_101_R3

-- Reduction Erdos101.erdos_101.R3.H2.R7 of step Erdos101.erdos_101.R3.H2
-- Credit: @RickyDash
-- uses note #189753

/-! @ubuwaits supplied the merged parent. @barislabs gave finite saturation
examples in #189753. @RickyDash supplied the uniform padding argument in
#193592 and the checked source in #195742. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7

open EuclideanGeometry
open scoped Classical

/-- Pad the cardinalities of a nonempty one-round set while preserving the
no-five condition and at least as many exact four-point lines. -/
def H1 : Prop :=
  ∀ T B : Finset ℝ², 0 < T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    ∃ S A : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ∧ A ⊆ S ∧
      (∀ p ∈ S, p ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
      A.card = 6 * B.card ∧ S.card = T.card + (5 * B.card + 1).choose 2 ∧
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard

/-- Uniform four-point sparsity for the single anchor budget three. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ 3 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2

lemma padding_bounds {b n C : ℕ} (cheap : b^2 ≤ C*n) :
    (6*b)^2 ≤ 3*(n+(5*b+1).choose 2) ∧ n+(5*b+1).choose 2 ≤ (1+15*C)*n := by
  have twice : (5*b+1)*(5*b) = (5*b+1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq (5*b) 1
  have self : b ≤ b^2 := Nat.le_self_pow (by decide) _
  constructor <;> nlinarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro pad few s C hs
  let D := 1 + 15*C
  obtain ⟨N, bound⟩ := few (D^2*s) (by dsimp [D]; positivity)
  refine ⟨max 1 N, ?_⟩
  intro T B hN cap sub cheap gen
  obtain ⟨S, A, cap', sub', gen', hA, hS, keep⟩ := pad T B (by omega) cap sub gen
  have size := padding_bounds cheap
  have large : N ≤ S.card := by rw [hS]; omega
  have small : A.card^2 ≤ 3*S.card := by rw [hA, hS]; exact size.1
  have upper : S.card ≤ D*T.card := by rw [hS]; exact size.2
  have strict := bound S A large cap' sub' small gen'
  by_contra! bad
  have le := Nat.mul_le_mul_left (D^2*s) keep
  have sq : S.card^2 ≤ D^2*T.card^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left upper 2
  have scaled : D^2*T.card^2 ≤ (D^2*s)*(linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D^2) bad
  exact strict.not_ge (sq.trans (scaled.trans le))

end OMA.R_Erdos101_erdos_101_R3_H2_R7
