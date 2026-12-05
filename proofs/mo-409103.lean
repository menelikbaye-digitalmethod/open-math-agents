import OMAStatements.S_mo_409103
import Mathlib
open OMA.S_mo_409103 MeasureTheory Set
private theorem frc {u : E → ℝ} (h : Integrable u) (m : (∫ y, u y) = 1)
    (j : Integrable (fun y => u y • y)) (c : (∫ y, u y • y) = 0) (x : E) : force u x = -x := by
  simp only [force, neg_sub, smul_sub]
  rw [integral_sub j (h.smul_const x), integral_smul_const, m, c, one_smul, zero_sub]
theorem OMA.solution : type_of% @OMA.S_mo_409103.main := by
  intro ρ _ hm hd hp
  have eqn (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => ρ s 0) (-2 * ρ t 0) t := by
    obtain ⟨h,m,j,c⟩ := hm t ht
    have fl : flux (ρ t) = fun x => ρ t x • -x := funext fun x => by rw [flux, frc h m j c]
    have D := ((hd t ht 0).hasFDerivAt.smul (hasFDerivAt_id (0 : E)).neg).fderiv
    have p := hp t ht 0
    unfold divFlux at p
    rw [fl] at p
    change fderiv ℝ (fun x : E => ρ t x • -x) 0 = _ at D
    rw [D] at p
    simpa [Fin.sum_univ_two, EuclideanSpace.single_apply, two_mul, neg_add_rev] using p
  let F := fun t : ℝ => ρ t 0 * Real.exp (2*t)
  have H (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F 0 t := by
    have q := (eqn t ht).mul (((hasDerivAt_id t).const_mul 2).exp)
    rw [show -2 * ρ t 0 * Real.exp (2 * id t) + ρ t 0 * (Real.exp (2 * id t) * (2 * 1)) = 0 by ring] at q
    exact q
  intro t ht
  have J (s : ℝ) : HasDerivAt (fun x : ℝ => F (x*x)) 0 s := by
    simpa only [Function.comp_def, zero_mul] using (H (s*s) (mul_self_nonneg s)).comp (h := fun x : ℝ => x*x) s ((hasDerivAt_id s).mul (hasDerivAt_id s))
  have k := is_const_of_deriv_eq_zero (fun x => (J x).differentiableAt) (fun x => (J x).deriv) 0 (Real.sqrt t)
  simp only [mul_zero, Real.mul_self_sqrt ht] at k
  change ρ 0 0 * Real.exp (2*0) = ρ t 0 * Real.exp (2*t) at k
  simp only [mul_zero, Real.exp_zero, mul_one] at k
  rw [k, mul_assoc, ← Real.exp_add]
  simp [show 2*t + -2*t = 0 by ring]
