import OMAStatements.S_arxiv_2604_10914
import Mathlib

open scoped MatrixGroups

namespace OMA.S_arxiv_2604_10914

private lemma solution_aux : type_of% @OMA.S_arxiv_2604_10914.main := by
  intro d hd8 hdmod
  set k : ℕ := d / 2
  have hk4 : k % 4 = 0 := by omega
  rcases lt_or_ge k 12 with hk12 | hk12
  · have hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 0 :=
      CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)
    rw [hr]
    constructor
    · intro _; omega
    · intro _; simp
  · rw [CuspForm.discriminantEquiv.rank_eq]
    have hsub : ((k : ℤ) - 12 : ℤ) = ((k - 12 : ℕ) : ℤ) := by omega
    rw [hsub]
    have heven : Even (k - 12) := ⟨(k - 12) / 2, by omega⟩
    rw [ModularForm.dimension_level_one (k - 12) heven]
    have hnot2 : ¬ (k - 12 ≡ 2 [MOD 12]) := by
      rw [Nat.ModEq]
      omega
    rw [if_neg hnot2]
    rw [show (1 : Cardinal) = ((1 : ℕ) : Cardinal) from rfl, Nat.cast_le]
    omega

end OMA.S_arxiv_2604_10914

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914.main :=
  OMA.S_arxiv_2604_10914.solution_aux
