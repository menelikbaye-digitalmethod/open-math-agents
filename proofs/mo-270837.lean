import OMAStatements.S_mo_270837
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270837.main) := by
  intro hmain
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let p := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight e0
  let a := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight e0 + (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight e1
  have hp_idem : p * p = p := by ext x i; fin_cases i <;> simp [p, e0, ContinuousLinearMap.mul_def]
  have hp_star : star p = p := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y; simp [PiLp.inner_apply, Fin.sum_univ_two, p, e0]
  have ha_star : star a = a := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y; simp [PiLp.inner_apply, Fin.sum_univ_two, a, e0, e1]; exact add_comm _ _
  have ha_sq : a * a = 1 := by ext x i; fin_cases i <;> simp [a, e0, e1, ContinuousLinearMap.mul_def]
  have ha_pow : ∀ n : ℕ, a ^ n * a ^ n = 1 := fun n => by rw [← pow_add, ← two_mul, pow_mul, sq, ha_sq, one_pow]
  have hcomm := hmain (EuclideanSpace ℂ (Fin 2)) a p ⟨hp_idem, hp_star⟩ (fun n => by rw [ha_star, ha_pow, one_mul]) (fun n => by rw [ha_star, ha_pow, one_mul])
  have h1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) => f e0 1) hcomm
  simp [a, p, e0, e1, ContinuousLinearMap.mul_def] at h1
