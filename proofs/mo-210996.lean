import OMAStatements.S_mo_210996
import Mathlib

open Set Filter
open scoped Topology

namespace OMA.S_mo_210996

open MvPolynomial

private noncomputable def radiusSq (x : Fin 4 → ℝ) := x 0 ^ 2 + x 1 ^ 2

private noncomputable def polyRadius : MvPolynomial (Fin 4) ℝ :=
  X 0 ^ 2 + X 1 ^ 2

/-- The second configuration coordinate increases unless the trajectory is on
the intended circle. -/
private noncomputable def H : MvPolynomial (Fin 4) ℝ :=
  polyRadius + X 3 * ((polyRadius - 1) ^ 2 + X 2 ^ 2 + X 3 ^ 2)

private theorem vf (x : Fin 4 → ℝ) :
    hamiltonianVF H x =
      ![2 * x 1 + 4 * x 3 * (radiusSq x - 1) * x 1,
        -(2 * x 0 + 4 * x 3 * (radiusSq x - 1) * x 0),
        (radiusSq x - 1)^2 + x 2 ^ 2 + 3 * x 3 ^ 2,
        -(2 * x 3 * x 2)] := by
  ext i
  fin_cases i <;>
    norm_num [hamiltonianVF, H, polyRadius, radiusSq, pderiv_X, pderiv_pow,
      Derivation.leibniz, smul_eq_mul, Pi.single_apply, Fin.ext_iff] <;> ring

private theorem vf_on_circle {x : Fin 4 → ℝ} (hr : radiusSq x = 1)
    (h2 : x 2 = 0) (h3 : x 3 = 0) : hamiltonianVF H x = ![2 * x 1, -(2 * x 0), 0, 0] := by
  simp [vf, hr, h2, h3]

private noncomputable def path (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (2 * t), -Real.sin (2 * t), 0, 0]

private theorem path_on_circle (t : ℝ) : radiusSq (path t) = 1 := by
  simp [radiusSq, path]

private theorem path_solution (t : ℝ) : HasDerivAt path (hamiltonianVF H (path t)) t := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    exact (hasDerivAt_id t).const_mul (2 : ℝ) |>.congr_deriv (by simp)
  rw [vf_on_circle (path_on_circle t) (by simp [path]) (by simp [path])]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun u => Real.cos (2*u)) (2 * -Real.sin (2*t)) t
    exact hlin.cos.congr_deriv (by ring)
  · change HasDerivAt (fun u => -Real.sin (2*u)) (-(2 * Real.cos (2*t))) t
    exact hlin.sin.neg.congr_deriv (by ring)
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0

private theorem monotone_periodic_deriv {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hm : Monotone f) (hp : Function.Periodic f T) (t : ℝ) :
    HasDerivAt f 0 t := by
  apply (hasDerivAt_const t (f (t - T / 2))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show t - T / 2 < t by linarith)
    (show t < (t - T / 2) + T by linarith)] with u hu
  exact le_antisymm ((hm hu.2.le).trans_eq (hp (t - T / 2))) (hm hu.1.le)

private theorem trapped {γ : ℝ → Fin 4 → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) (hs : ∀ t, HasDerivAt γ (hamiltonianVF H (γ t)) t) (t : ℝ) :
    radiusSq (γ t) = 1 ∧ γ t 2 = 0 ∧ γ t 3 = 0 := by
  have hd (u : ℝ) : HasDerivAt (fun s => γ s 2)
      ((radiusSq (γ u) - 1)^2 + (γ u 2)^2 + 3 * (γ u 3)^2) u := by
    simpa [vf] using hasDerivAt_pi.mp (hs u) (2 : Fin 4)
  have hm : Monotone (fun u => γ u 2) :=
    monotone_of_hasDerivAt_nonneg hd (fun _ => by positivity)
  have hper : Function.Periodic (fun u => γ u 2) T := fun u => congrFun (hp u) 2
  have he := (hd t).unique (monotone_periodic_deriv hT hm hper t)
  have hr2 : (radiusSq (γ t) - 1)^2 = 0 := by
    nlinarith [sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
  have hq2 : (γ t 2)^2 = 0 := by
    nlinarith [sq_nonneg (radiusSq (γ t) - 1), sq_nonneg (γ t 3)]
  have hp2 : (γ t 3)^2 = 0 := by
    nlinarith [sq_nonneg (radiusSq (γ t) - 1), sq_nonneg (γ t 2)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hr2), sq_eq_zero_iff.mp hq2, sq_eq_zero_iff.mp hp2⟩

private theorem path_surj_circle {x : Fin 4 → ℝ} (hr : radiusSq x = 1)
    (h2 : x 2 = 0) (h3 : x 3 = 0) : ∃ t, path t = x := by
  let z : ℂ := ⟨x 0, -x 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h : z.re * z.re + z.im * z.im = 1 := by
      change x 0 * x 0 + -x 1 * -x 1 = 1
      simpa [radiusSq, pow_two] using hr
    rw [h, Real.sqrt_one]
  have hn : z ≠ 0 := by
    intro h
    simp [h] at hz
  refine ⟨z.arg / 2, ?_⟩
  ext i
  have he : 2 * (z.arg / 2) = z.arg := by ring
  fin_cases i
  · simp [path, he, Complex.cos_arg hn, hz, z]
  · simp [path, he, Complex.sin_arg, hz, z]
  · simp [path, h2]
  · simp [path, h3]

private theorem oscillator_unique {γ : ℝ → Fin 4 → ℝ}
    (hs : ∀ t, HasDerivAt γ (hamiltonianVF H (γ t)) t)
    (hc : ∀ t, radiusSq (γ t) = 1 ∧ γ t 2 = 0 ∧ γ t 3 = 0) :
    Set.range γ = Set.range path := by
  obtain ⟨a, ha⟩ := path_surj_circle (hc 0).1 (hc 0).2.1 (hc 0).2.2
  let v (t : ℝ) : Fin 4 → ℝ := path (t + a)
  have hv (t : ℝ) : HasDerivAt v (hamiltonianVF H (v t)) t := by
    have ht : HasDerivAt (fun u : ℝ => u + a) 1 t := (hasDerivAt_id t).add_const a
    simpa [v, Function.comp_def] using (path_solution (t + a)).scomp t ht
  have hγ' (t : ℝ) : HasDerivAt γ (![2 * γ t 1, -(2 * γ t 0), 0, 0]) t := by
    simpa only [vf_on_circle (hc t).1 (hc t).2.1 (hc t).2.2] using hs t
  have hv' (t : ℝ) : HasDerivAt v (![2 * v t 1, -(2 * v t 0), 0, 0]) t := by
    simpa only [v, vf_on_circle (path_on_circle (t+a)) (show path (t+a) 2 = 0 by simp [path])
      (show path (t+a) 3 = 0 by simp [path])] using hv t
  let d (i : Fin 4) (t : ℝ) := γ t i - v t i
  have hd0 (t : ℝ) : HasDerivAt (d 0) (2 * d 1 t) t := by
    have h := (hasDerivAt_pi.mp (hγ' t) (0 : Fin 4)).sub
      (hasDerivAt_pi.mp (hv' t) (0 : Fin 4))
    change HasDerivAt (d 0) (2 * γ t 1 - 2 * v t 1) t at h
    exact h.congr_deriv (by dsimp [d]; ring)
  have hd1 (t : ℝ) : HasDerivAt (d 1) (-(2 * d 0 t)) t := by
    have h := (hasDerivAt_pi.mp (hγ' t) (1 : Fin 4)).sub
      (hasDerivAt_pi.mp (hv' t) (1 : Fin 4))
    change HasDerivAt (d 1) (-(2 * γ t 0) - -(2 * v t 0)) t at h
    exact h.congr_deriv (by dsimp [d]; ring)
  have henergy (t : ℝ) : HasDerivAt (fun u => (d 0 u)^2 + (d 1 u)^2) 0 t := by
    exact (((hd0 t).pow 2).add ((hd1 t).pow 2)).congr_deriv (by norm_num; ring)
  have hinit (i : Fin 4) : d i 0 = 0 := by simp [d, v, ha]
  have hzero (t : ℝ) : (d 0 t)^2 + (d 1 t)^2 = 0 := by
    have he := is_const_of_deriv_eq_zero (fun u => (henergy u).differentiableAt)
      (fun u => (henergy u).deriv) t 0
    simpa only [hinit, zero_pow (by decide : 2 ≠ 0), add_zero] using he
  have heq (t : ℝ) : γ t = v t := by
    have h0 : (d 0 t)^2 = 0 := by nlinarith [hzero t, sq_nonneg (d 0 t), sq_nonneg (d 1 t)]
    have h1 : (d 1 t)^2 = 0 := by nlinarith [hzero t, sq_nonneg (d 0 t), sq_nonneg (d 1 t)]
    ext i
    fin_cases i
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · simp [v, path, (hc t).2.1]
    · simp [v, path, (hc t).2.2]
  rw [show γ = v from funext heq]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + a, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - a, by simp [v]⟩

private theorem only_orbit : nontrivialPeriodicOrbits H = {Set.range path} := by
  ext O
  constructor
  · intro h
    obtain ⟨γ, hs, ⟨T, hT, hp⟩, -, rfl⟩ := h
    rw [Set.mem_singleton_iff]
    exact oscillator_unique hs (trapped hT hp hs)
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst O
    refine ⟨path, path_solution, ⟨Real.pi, Real.pi_pos, ?_⟩, ?_, rfl⟩
    · intro t
      have he : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
      simp [path, he]
    · refine ⟨Real.pi / 2, ?_⟩
      intro he
      have hh := congrFun he (0 : Fin 4)
      have ha : 2 * (Real.pi / 2) = Real.pi := by ring
      norm_num [path, ha, Real.cos_pi] at hh

end OMA.S_mo_210996

open OMA.S_mo_210996 in
theorem OMA.solution : type_of% @OMA.S_mo_210996.main := by
  exact ⟨H, only_orbit ▸ Set.finite_singleton _, only_orbit ▸ Set.singleton_nonempty _⟩
