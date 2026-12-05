-- Credit: @zhibuzhibu
import OMAStatements.S_mo_372427

namespace OMA.Work

open OMA.S_mo_372427
open scoped BigOperators

def samples : Fin 8 → Fin 4 → ℚ :=
  ![![1, 1, 1, 1], ![2, 1, 1, 2], ![3, 1, 1, 3], ![4, 1, 1, 4],
    ![5, 1, 1, 5], ![6, 1, 1, 6], ![7, 1, 1, 7], ![8, 1, 1, 8]]

def weights : Fin 8 → ℚ :=
  ![-9, 2800, -102900, 1134000, -5187875, 11129664, -11113200, 4161600]

def score (S : Fin 4 → Finset (Fin 4)) : ℚ :=
  ∑ j, weights j * ∏ i, (∑ k ∈ S i, samples j k)⁻¹

theorem samples_avoid_hyperplanes :
    ∀ j : Fin 8, ∀ I : Finset (Fin 4), I.Nonempty →
      ∑ i ∈ I, samples j i ≠ 0 := by
  decide +kernel

noncomputable def point (j : Fin 8) : Complement 4 :=
  ⟨fun k => (samples j k : ℂ), by
    intro I hI
    have h : (∑ i ∈ I, samples j i) ≠ 0 := samples_avoid_hyperplanes j I hI
    have hc : (∑ i ∈ I, (samples j i : ℂ)) =
        ((∑ i ∈ I, samples j i : ℚ) : ℂ) := by
      push_cast
      rfl
    rw [hc]
    exact_mod_cast h⟩

theorem coefficient_factorization (S : Fin 4 → Finset (Fin 4))
    (x : Complement 4) :
    wedgeCoefficient S x =
      (Matrix.of fun i j => if j ∈ S i then (1 : ℂ) else 0).det *
        ∏ i, (∑ k ∈ S i, x.val k)⁻¹ := by
  classical
  unfold wedgeCoefficient
  rw [mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

theorem evaluation_formula (S : Fin 4 → Finset (Fin 4)) :
    ∑ j, (weights j : ℂ) * wedgeCoefficient S (point j) =
      (Matrix.of fun i j => if j ∈ S i then (1 : ℂ) else 0).det * (score S : ℂ) := by
  simp only [coefficient_factorization, score]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [point]
  ring

def witness : Fin 4 → Finset (Fin 4) := ![{0}, {0, 1}, {0, 2}, {1, 3}]

theorem witness_supports_nonempty : ∀ i, (witness i).Nonempty := by
  decide

theorem witness_score_nonzero : score witness ≠ 0 := by
  decide +kernel

theorem witness_determinant :
    (Matrix.of fun i j => if j ∈ witness i then (1 : ℂ) else 0).det = 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, witness, Fin.succAbove]

noncomputable def evaluation : (Complement 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ j, (weights j : ℂ) * f (point j)
  map_add' f g := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [Finset.mul_sum, mul_left_comm]

theorem evaluation_apply (f : Complement 4 → ℂ) :
    evaluation f = ∑ j, (weights j : ℂ) * f (point j) := rfl

theorem evaluation_witness :
    evaluation (wedgeCoefficient witness) = (score witness : ℂ) := by
  rw [evaluation_apply, evaluation_formula, witness_determinant, one_mul]

theorem every_tree_score_zero :
    ∀ p : Fin 4 → Option (Fin 4), OMA.S_mo_372427.RootedTree p →
      score (pathLabels p) = 0 := by
  unfold OMA.S_mo_372427.RootedTree
  decide +kernel

theorem evaluation_tree_zero (p : Fin 4 → Option (Fin 4))
    (hp : OMA.S_mo_372427.RootedTree p) :
    evaluation (wedgeCoefficient (pathLabels p)) = 0 := by
  rw [evaluation_apply, evaluation_formula, every_tree_score_zero p hp]
  simp

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372427.main) := by
  intro h
  have hw : OMA.S_mo_372427.wedgeCoefficient OMA.Work.witness ∈
      Submodule.span ℂ
        {f : OMA.S_mo_372427.Complement 4 → ℂ |
          ∃ supports : Fin 4 → Finset (Fin 4),
            (∀ i, (supports i).Nonempty) ∧
              f = OMA.S_mo_372427.wedgeCoefficient supports} := by
    apply Submodule.subset_span
    exact ⟨OMA.Work.witness, OMA.Work.witness_supports_nonempty, rfl⟩
  rw [h 4] at hw
  have hkill :
      Submodule.span ℂ
        {f : OMA.S_mo_372427.Complement 4 → ℂ |
          ∃ parent : Fin 4 → Option (Fin 4),
            OMA.S_mo_372427.RootedTree parent ∧
              f = OMA.S_mo_372427.wedgeCoefficient
                (OMA.S_mo_372427.pathLabels parent)} ≤
        LinearMap.ker OMA.Work.evaluation := by
    rw [Submodule.span_le]
    rintro f ⟨p, hp, rfl⟩
    exact OMA.Work.evaluation_tree_zero p hp
  have hz : OMA.Work.evaluation (OMA.S_mo_372427.wedgeCoefficient OMA.Work.witness) = 0 :=
    hkill hw
  exact OMA.Work.witness_score_nonzero (by
    rw [OMA.Work.evaluation_witness] at hz
    exact_mod_cast hz)
