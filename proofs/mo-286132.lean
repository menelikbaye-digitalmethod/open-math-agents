import OMAStatements.S_mo_286132
import Mathlib

-- Problem: MathOverflow 286132 (intriguing Polytope)
-- Credit: @scott-cmd11

namespace OMA.P_mo_286132

open OMA.S_mo_286132

/-- Explicit counterexample for `n = 2`: the affine combination
`2 • permPoint 2 1 + (-1) • permPoint 2 (Equiv.swap 0 1)`.
It satisfies all six `ListedEquations` (which are affine equations satisfied by every
permutation point), yet has entry `-1` at `((0, 1), (0, 1))`, whereas every point in
`convexHull ℝ (Set.range (permPoint 2))` is entrywise nonnegative. -/
noncomputable def counterM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (2 : ℝ) • permPoint 2 (1 : Equiv.Perm (Fin 2)) +
    (-1 : ℝ) • permPoint 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2))

private lemma counterM_satisfies : ListedEquations 2 counterM := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [counterM, permPoint, Fin.sum_univ_two] <;> norm_num
  · intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp_all [counterM, permPoint]
  · intro i j hij k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [counterM, permPoint]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [counterM, permPoint, Fin.sum_univ_two] <;> norm_num
  · intro i j hij p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp_all [counterM, permPoint] <;> decide
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [counterM, permPoint]

private lemma entry_nonneg_of_mem_convexHull
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hM : M ∈ convexHull ℝ (Set.range (permPoint 2))) :
    0 ≤ M (0, 1) (0, 1) := by
  let S : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :=
    {N | 0 ≤ N (0, 1) (0, 1)}
  have hS_conv : Convex ℝ S := by
    intro N₁ hN₁ N₂ hN₂ a b ha hb _
    show 0 ≤ (a • N₁ + b • N₂) (0, 1) (0, 1)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hN₁) (mul_nonneg hb hN₂)
  have hS_sub : Set.range (permPoint 2) ⊆ S := by
    rintro _ ⟨σ, rfl⟩
    show 0 ≤ permPoint 2 σ (0, 1) (0, 1)
    simp only [permPoint, Matrix.of_apply]
    split_ifs <;> norm_num
  exact convexHull_min hS_sub hS_conv hM

end OMA.P_mo_286132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286132.main) := by
  intro hmain
  have hmem := hmain 2 OMA.P_mo_286132.counterM OMA.P_mo_286132.counterM_satisfies
  have hnonneg := OMA.P_mo_286132.entry_nonneg_of_mem_convexHull hmem
  have hneg : OMA.P_mo_286132.counterM (0, 1) (0, 1) = -1 := by
    simp [OMA.P_mo_286132.counterM, OMA.S_mo_286132.permPoint]
  linarith
