import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1

-- Credit: @menelikbaye-digitalmethod

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-- In order thirteen, either obstruction to having enough independent minimum
words guarantees a nowhere-zero input with nowhere-zero output. -/
def H1 : Prop := ∀ (A : Matrix (Fin 13) (Fin 13) (ZMod 5)), IsUnit A.det →
    (¬ ((85 ≤ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)).card) ∧ (∀ U : Submodule (ZMod 5) (Fin 13 → ZMod 5), (∀ v ∈ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)), v ∈ U) → 4 ≤ Module.finrank (ZMod 5) U))) → ∃ x y : Fin 13 → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- The remaining order-thirteen matrices have at least 85 graph words of
weight seven, and those words span a space of dimension at least four. -/
def H2 : Prop := ∀ (A : Matrix (Fin 13) (Fin 13) (ZMod 5)), IsUnit A.det → (∀ v : Fin 13 → ZMod 5, v ≠ 0 → 7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    (85 ≤ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)).card) → (∀ U : Submodule (ZMod 5) (Fin 13 → ZMod 5), (∀ v ∈ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)), v ∈ U) → 4 ≤ Module.finrank (ZMod 5) U) → ∃ x y : Fin 13 → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- The higher-dimensional minimum-distance-seven case. -/
def H3 : Prop := ∀ n : ℕ, 13 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
  (∀ v : Fin n → ZMod 5, v ≠ 0 → 7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card) → ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → H3 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro first remaining higher n hn A ha dist
  by_cases h : n = 13
  · subst n
    by_cases enough : (85 ≤ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)).card) ∧ (∀ U : Submodule (ZMod 5) (Fin 13 → ZMod 5), (∀ v ∈ (Finset.univ.filter (fun v : Fin 13 → ZMod 5 => (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card = 7)), v ∈ U) → 4 ≤ Module.finrank (ZMod 5) U)
    · exact remaining A ha dist enough.1 enough.2
    · exact first A ha enough
  · exact higher n (by omega) A ha dist

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1
