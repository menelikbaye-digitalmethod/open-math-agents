import OMAStatements.S_mo_469328
import Mathlib

open OMA.S_mo_469328

private def gamma : E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun u := {
    toFun := fun v => (u.1 * v.2 - u.2 * v.1, 0)
    map_add' := fun v w => by ext <;> simp <;> ring
    map_smul' := fun a v => by ext <;> simp <;> ring }
  map_add' := fun u w => by apply LinearMap.ext; intro v; ext <;> simp <;> ring
  map_smul' := fun a u => by apply LinearMap.ext; intro v; ext <;> simp <;> ring

private lemma gamma_diag (u : E) : gamma u u = 0 := by
  change (u.1 * u.2 - u.2 * u.1, (0 : ℝ)) = (0, 0)
  rw [mul_comm u.2 u.1, sub_self]

private lemma straight_deriv (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p + s • v) v t := by
  simpa using (HasDerivAt.const_add p ((hasDerivAt_id t).smul_const v))

private lemma unique_line (p v : E) (c : ℝ → E) (hc : Geodesic gamma c)
    (hp : c 0 = p) (hv : deriv c 0 = v) : c = fun t => p + t • v := by
  have hd (t : ℝ) : HasDerivAt (deriv c) 0 t := by
    simpa [gamma_diag] using (hc t).2
  have he (t : ℝ) : deriv c t = v := by
    rw [← hv]
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  have hf (t : ℝ) : HasDerivAt (fun s => c s - (p + s • v)) 0 t := by
    simpa [he t] using ((hc t).1.hasDerivAt.fun_sub (straight_deriv p v t))
  funext t
  apply sub_eq_zero.mp
  calc
    c t - (p + t • v) = c 0 - (p + (0 : ℝ) • v) :=
      is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
        (fun s => (hf s).deriv) t 0
    _ = 0 := by simp [hp]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469328.main) := by
  intro h
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  let exp : E → E → E := fun p v => p + v
  have h1 (p v : E) : ∃! c : ℝ → E, Geodesic gamma c ∧ c 0 = p ∧
      deriv c 0 = v := by
    refine ⟨fun t => p + t • v, ⟨?_, by simp, (straight_deriv p v 0).deriv⟩, ?_⟩
    · intro t
      refine ⟨(straight_deriv p v t).differentiableAt, ?_⟩
      simp only [gamma_diag, neg_zero]
      rw [show deriv (fun s : ℝ => p + s • v) = fun _ => v from
        funext fun s => (straight_deriv p v s).deriv]
      exact hasDerivAt_const t v
    · rintro c ⟨hc, hp, hv⟩
      exact unique_line p v c hc hp hv
  have h2 (p v : E) (c : ℝ → E) (hc : Geodesic gamma c)
      (hp : c 0 = p) (hv : deriv c 0 = v) : c 1 = exp p v := by
    rw [unique_line p v c hc hp hv]
    simp [exp]
  have h3 (p v : E) : A (exp p v) = exp (A p) (A v) := map_add A p v
  have hh := h gamma A exp h1 h2 h3 (fun _ => ((1, 0) : E))
    (fun _ => ((0, 1) : E)) contDiff_const contDiff_const 0
  have cov_const (u v p : E) : Cov gamma (fun _ => u) (fun _ => v) p = gamma u v := by
    simp [Cov, fderiv_const_apply]
  have push_const (u : E) : Push A (fun _ => u) = fun _ => A u := rfl
  rw [push_const, push_const, cov_const, cov_const] at hh
  have hh' := congrArg Prod.fst hh
  change -(1 * 1 - 0 * 0 : ℝ) = (-1) * (-1) - (-0) * (-0) at hh'
  norm_num at hh'
