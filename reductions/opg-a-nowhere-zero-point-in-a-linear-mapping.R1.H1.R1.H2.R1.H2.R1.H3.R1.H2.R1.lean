import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @menelikbaye-digitalmethod

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- A graph direction of total weight seven can be rebalanced in every dimension
by exchanging complementary bases. A witness in the new bases lifts back. -/
def H1 : Prop := ∀ n : ℕ, ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det → ∀ v : Fin n → ZMod 5,
    (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7 → ∃ B : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit B.det ∧ ∃ u : Fin n → ZMod 5,
    (Finset.univ.filter (fun i => u i ≠ 0)).card=3 ∧ (Finset.univ.filter (fun i => B.mulVec u i ≠ 0)).card=4 ∧ ((∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y) → (∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y))

/-- In order thirteen, an invertible four-row matrix on the moving coordinates
allows the ten-dimensional theorem to lift. The first three rows use the inverse
matrix and the fourth is the sum of the moving output parameters. -/
def H2 : Prop := ∀ (B : Matrix (Fin 13) (Fin 13) (ZMod 5)), IsUnit B.det → ∀ u : Fin 13 → ZMod 5, (Finset.univ.filter (fun i => u i ≠ 0)).card=3 → (Finset.univ.filter (fun i => B.mulVec u i ≠ 0)).card=4 →
    Function.Surjective (fun h : {j : Fin 13 // B.mulVec u j ≠ 0} → ZMod 5 => Sum.elim
      (fun i : {i : Fin 13 // u i ≠ 0} =>
        ∑ j : {j : Fin 13 // B.mulVec u j ≠ 0}, B⁻¹ i.val j.val * (B.mulVec u j.val * h j))
      (fun _ : Unit => ∑ j, h j)) → (∃ x y : Fin 13 → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y)

/-- Only balanced directions with singular four-row tests remain. -/
def H3 : Prop := ∀ (B : Matrix (Fin 13) (Fin 13) (ZMod 5)), IsUnit B.det → ∀ u : Fin 13 → ZMod 5, (Finset.univ.filter (fun i => u i ≠ 0)).card=3 → (Finset.univ.filter (fun i => B.mulVec u i ≠ 0)).card=4 →
    (¬ Function.Surjective (fun h : {j : Fin 13 // B.mulVec u j ≠ 0} → ZMod 5 => Sum.elim
      (fun i : {i : Fin 13 // u i ≠ 0} =>
        ∑ j : {j : Fin 13 // B.mulVec u j ≠ 0}, B⁻¹ i.val j.val * (B.mulVec u j.val * h j))
      (fun _ : Unit => ∑ j, h j))) → (∃ x y : Fin 13 → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y)

theorem main : H1 → H2 → H3 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro rebalance nonsingular singular A ha _ many _
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 85) many)
  obtain ⟨B,hB,u,three,four,back⟩ := rebalance 13 A ha v (Finset.mem_filter.mp hv).2
  apply back
  by_cases h : Function.Surjective (fun h : {j : Fin 13 // B.mulVec u j ≠ 0} → ZMod 5 => Sum.elim
      (fun i : {i : Fin 13 // u i ≠ 0} =>
        ∑ j : {j : Fin 13 // B.mulVec u j ≠ 0}, B⁻¹ i.val j.val * (B.mulVec u j.val * h j))
      (fun _ : Unit => ∑ j, h j))
  · exact nonsingular B hB u three four h
  · exact singular B hB u three four h

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
