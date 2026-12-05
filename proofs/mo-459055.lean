import OMAStatements.S_mo_459055
import Mathlib

namespace OMA.S_mo_459055
open Polynomial

private lemma edit_total (k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (a : Fin k) :
    (∑ b : Fin k, edit μ a b) = 1 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_congr rfl (g := fun _ => μ / (k - 1 : ℝ)) (fun b hb =>
    by simp [edit, (Finset.ne_of_mem_erase hb).symm])]
  simp only [edit, if_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  field_simp [show (k - 1 : ℝ) ≠ 0 by linarith]
  ring

private lemma factor (k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (a r : Fin k) :
    (∑ b : Fin k, C (edit μ a b) * (if r ≠ b then (X : ℝ[X]) else 1)) =
      C (edit μ a r) + C (1 - edit μ a r) * X := by
  have total := edit_total k hk μ a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at total ⊢
  have remainder : ∑ b ∈ Finset.univ.erase r, edit μ a b = 1 - edit μ a r := by linarith
  rw [if_neg (not_not_intro rfl), mul_one, ← remainder, map_sum, Finset.sum_mul]
  exact congrArg (C (edit μ a r) + ·) <|
    Finset.sum_congr rfl fun b hb => by simp [(Finset.ne_of_mem_erase hb).symm]

lemma G_eq (L k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (ref old : Fin L → Fin k) :
    ∑ y : Fin L → Fin k, C (editMass μ old y) * (X : ℝ[X]) ^ (hammingDist ref y) =
      distanceLaw L k (hammingDist ref old) μ := by
  have h1 : ∀ y : Fin L → Fin k, C (editMass μ old y) * (X : ℝ[X]) ^ (hammingDist ref y) =
      ∏ i, (C (edit μ (old i) (y i)) * (if ref i ≠ y i then (X : ℝ[X]) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, editMass, map_prod]
    congr 1
    rw [Finset.prod_ite, hammingDist]
    simp
  rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Fintype.prod_sum (fun i b => C (edit μ (old i) b) * (if ref i ≠ b then (X : ℝ[X]) else 1))]
  have h2 : ∀ i, ∑ b : Fin k, C (edit μ (old i) b) * (if ref i ≠ b then (X : ℝ[X]) else 1) =
      if old i = ref i then C (1-μ) + C μ * X else C (μ/(k-1:ℝ)) + C (1 - μ/(k-1:ℝ)) * X := by
    intro i
    rw [factor k hk μ]
    by_cases h : old i = ref i <;> simp [h, edit]
  rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_ite]
  simp only [Finset.prod_const]
  have c1 : (Finset.univ.filter fun i => ¬ old i = ref i).card = hammingDist ref old := by
    rw [hammingDist]; congr 1; ext i; simp [eq_comm]
  have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L))) (fun i => old i = ref i)
  rw [c1] at c2 ⊢
  have c3 : (Finset.univ.filter fun i => old i = ref i).card = L - hammingDist ref old := by
    simp at c2; omega
  rw [c3, distanceLaw]

theorem sum_form (L k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (ref old : Fin L → Fin k) (z : ℤ) :
    (∑ y : Fin L → Fin k, if (hammingDist ref old : ℤ) - hammingDist ref y = z
      then editMass μ old y else 0) =
    if z ≤ (hammingDist ref old : ℤ) then
      (distanceLaw L k (hammingDist ref old) μ).coeff (((hammingDist ref old : ℤ)-z).toNat)
    else 0 := by
  split_ifs with hz
  · rw [← G_eq L k hk μ ref old, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro y _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : (hammingDist ref old : ℤ) - hammingDist ref y = z
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  · apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    omega

end OMA.S_mo_459055

theorem OMA.solution : type_of% @OMA.S_mo_459055.main := by
  intro L k hk μ _ _ ref old z
  exact OMA.S_mo_459055.sum_form L k hk μ ref old z
