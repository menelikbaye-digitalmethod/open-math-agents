import OMAStatements.S_mo_27245
import Mathlib

namespace OMA.P27245

open OMA.S_mo_27245

/-- The counterexample matrix over `ℚ`. -/
def Pq : Matrix (Fin 3) (Fin 3) ℚ := !![1/2, 3/5, 3/5; 2/5, 1/2, 3/5; 2/5, 2/5, 1/2]

/-- The counterexample matrix over `ℝ`. -/
noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (Pq i j : ℝ)

def weightq (σ : Equiv.Perm (Fin 3)) : ℚ := ∏ i, ∏ j, if σ i < σ j then Pq i j else 1

def Rq (i j : Fin 3) : ℚ :=
  (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ i < σ j), weightq σ) /
    ∑ σ : Equiv.Perm (Fin 3), weightq σ

theorem weight_eq (σ : Equiv.Perm (Fin 3)) : weight P σ = (weightq σ : ℝ) := by
  unfold weight weightq P
  push_cast [apply_ite]
  rfl

theorem R_eq (i j : Fin 3) : R P i j = (Rq i j : ℝ) := by
  unfold R Rq
  simp only [weight_eq]
  push_cast
  rfl

theorem Rq02 : Rq 0 2 = 63 / 95 := by decide +kernel

end OMA.P27245

open OMA.P27245 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27245.main) := by
  intro h
  have hP : ∀ i j : Fin 3, P i j = (Pq i j : ℝ) := fun _ _ => rfl
  have key := h 3 P
    (by intro i j; rw [hP]; fin_cases i <;> fin_cases j <;> norm_num [Pq])
    (by intro i j; rw [hP, hP]; fin_cases i <;> fin_cases j <;> norm_num [Pq])
    (by intro i j k; rw [hP, hP, hP]; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [Pq])
    0 2 (by decide)
  have h02 : Pq 0 2 = 3 / 5 := by decide +kernel
  rw [R_eq, Rq02, hP, h02] at key
  norm_num at key
