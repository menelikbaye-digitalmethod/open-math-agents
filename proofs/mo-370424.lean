import OMAStatements.S_mo_370424
import Mathlib

namespace OMA.P370424

open OMA.S_mo_370424

theorem per {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool)
    (D : Matrix (Ideals le) (Ideals le) ℤ) (hD : D * C le = 1) (t : ℕ)
    (h : IsPeriod (-D * (C le).transpose) t) : IsPeriod (Cox le) t := by
  unfold Cox
  rw [Matrix.inv_eq_left_inv hD]
  exact h

def DA1 : Matrix (Ideals (leA 1)) (Ideals (leA 1)) ℤ :=
  ∑ k ∈ Finset.range 2, (1 - C (leA 1)) ^ k
def DA2 : Matrix (Ideals (leA 2)) (Ideals (leA 2)) ℤ :=
  ∑ k ∈ Finset.range 5, (1 - C (leA 2)) ^ k
def DB2 : Matrix (Ideals leB2) (Ideals leB2) ℤ :=
  ∑ k ∈ Finset.range 6, (1 - C leB2) ^ k

theorem hA1 : DA1 * C (leA 1) = 1 := by decide +kernel
theorem hA2 : DA2 * C (leA 2) = 1 := by decide +kernel
theorem hB2 : DB2 * C leB2 = 1 := by decide +kernel

def DG2 : Matrix (Ideals leG2) (Ideals leG2) ℤ :=
  ∑ k ∈ Finset.range 8, (1 - C leG2) ^ k

theorem hG2 : DG2 * C leG2 = 1 := by decide +kernel

theorem pG2 : IsPeriod (-DG2 * (C leG2).transpose) 14 := by
  refine ⟨by norm_num, by decide +kernel, ?_⟩
  intro s h1 h2
  interval_cases s <;> decide +kernel

theorem pA1 : IsPeriod (-DA1 * (C (leA 1)).transpose) 3 := by
  refine ⟨by norm_num, by decide +kernel, ?_⟩
  intro s h1 h2
  interval_cases s <;> decide +kernel

theorem pA2 : IsPeriod (-DA2 * (C (leA 2)).transpose) 8 := by
  refine ⟨by norm_num, by decide +kernel, ?_⟩
  intro s h1 h2
  interval_cases s <;> decide +kernel

theorem pB2 : IsPeriod (-DB2 * (C leB2).transpose) 10 := by
  refine ⟨by norm_num, by decide +kernel, ?_⟩
  intro s h1 h2
  interval_cases s <;> decide +kernel

end OMA.P370424

theorem OMA.solution : type_of% @OMA.S_mo_370424.main := by
  exact ⟨OMA.P370424.per _ _ OMA.P370424.hA1 3 OMA.P370424.pA1,
    OMA.P370424.per _ _ OMA.P370424.hA2 8 OMA.P370424.pA2,
    OMA.P370424.per _ _ OMA.P370424.hB2 10 OMA.P370424.pB2,
    OMA.P370424.per _ _ OMA.P370424.hG2 14 OMA.P370424.pG2⟩
