import OMAStatements.S_mo_374567

namespace OMA.X_mo_374567

open OMA.S_mo_374567 CliffordAlgebra
open scoped BigOperators

theorem cliffWord_zero (d : ℕ) (v : Fin 0 → Coordinates d) : cliffWord d v = 1 := by
  simp [cliffWord]

theorem cliffWord_succ {d n : ℕ} (v : Fin (n + 1) → Coordinates d) :
    cliffWord d v = ι (cliffForm d) (v 0) * cliffWord d (fun i => v i.succ) := by
  simp [cliffWord, List.ofFn_succ]

theorem exteriorAugment_ι (d : ℕ) (v : Coordinates d) :
    exteriorAugment d (ι (0 : QuadraticForm ℝ (Coordinates d)) v) = 0 := by
  simp [exteriorAugment, CliffordAlgebra.lift_ι_apply]

theorem scalarPart_one (d : ℕ) : scalarPart d 1 = 1 := by
  simp [scalarPart]

theorem scalarPart_ι_mul (d : ℕ) (v : Coordinates d) (x : CliffordAlgebra (cliffForm d)) :
    scalarPart d (ι (cliffForm d) v * x) =
      -scalarPart d (contractLeft (euclidDot d v) x) := by
  simp only [scalarPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, changeForm_ι_mul,
    map_sub, map_mul, exteriorAugment_ι, zero_mul, zero_sub, changeForm_contractLeft]

theorem removed_word_succ {d n : ℕ} (v : Fin (n + 2) → Coordinates d) (j : Fin (n + 1)) :
    cliffWord d (fun i => v (j.succ.succAbove i)) =
      ι (cliffForm d) (v 0) * cliffWord d (fun i => v (j.succAbove i).succ) := by
  rw [cliffWord_succ]
  simp

theorem contract_word (d : ℕ) (D : Module.Dual ℝ (Coordinates d)) (n : ℕ)
    (v : Fin (n + 1) → Coordinates d) :
    contractLeft D (cliffWord d v) =
      ∑ j : Fin (n + 1), ((-1 : ℝ) ^ j.val * D (v j)) • cliffWord d (fun i => v (j.succAbove i)) := by
  induction n with
  | zero =>
    rw [cliffWord_succ, contractLeft_ι_mul]
    simp [cliffWord_zero]
  | succ n ih =>
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [cliffWord_succ, contractLeft_ι_mul, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero_apply]
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [removed_word_succ, mul_smul_comm, ← neg_smul, Fin.val_succ, pow_succ]
    congr 1
    ring

theorem skewGram_submatrix {d n : ℕ} (v : Fin (n + 2) → Coordinates d) (j : Fin (n + 1)) :
    (skewGram d v).submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) =
      skewGram d (fun i => v (j.succAbove i).succ) := by
  ext i k
  simp [Matrix.submatrix_apply, skewGram, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]

theorem scalar_eq_pfaffian (d k : ℕ) (v : Fin k → Coordinates d) :
    scalarPart d (cliffWord d v) = signedPfaffian k (skewGram d v) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cliffWord_zero, scalarPart_one, signedPfaffian]
  | one =>
    simp only [cliffWord_succ, cliffWord_zero, scalarPart_ι_mul, contractLeft_one, map_zero, neg_zero,
      signedPfaffian]
  | more n ih _ =>
    rw [cliffWord_succ, scalarPart_ι_mul, contract_word, map_sum, ← Finset.sum_neg_distrib,
      signedPfaffian]
    apply Finset.sum_congr rfl
    intro j _
    rw [skewGram_submatrix, ← ih]
    have hj : (0 : Fin (n + 2)) < j.succ := Nat.succ_pos _
    simp only [map_smul, smul_eq_mul, skewGram, hj, if_true]
    ring

end OMA.X_mo_374567

open OMA.S_mo_374567 OMA.X_mo_374567

theorem OMA.solution : type_of% @OMA.S_mo_374567.main := scalar_eq_pfaffian
