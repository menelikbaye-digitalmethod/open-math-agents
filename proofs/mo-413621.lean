import OMAStatements.S_mo_413621

namespace OMA.S_mo_413621
open Filter Matrix
open scoped Topology

private noncomputable def step (n : ℕ) : ℂ := ((1 / ((n : ℝ)+1) : ℝ) : ℂ)

private theorem step_ne (n : ℕ) : step n ≠ 0 := by
  unfold step
  have h : (0:ℝ) < 1 / ((n : ℝ)+1) := by positivity
  exact_mod_cast h.ne'

private theorem step_lim : Tendsto step atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_inv_atTop_zero.comp hg
  have hcont : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
  have hh := hcont.comp h
  change Tendsto (fun n : ℕ => ((1 / ((n : ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using hh

private def delta (b : Bool) : ℂ := if b then Complex.I else 2
private def ratio (b : Bool) : ℂ := if b then Complex.I else 1
private def corner (b : Bool) : ℂ := if b then 1 + Complex.I else 0

private noncomputable def A (b : Bool) (n : ℕ) : M :=
  let t := step n
  !![0,t,0; 0,t^2,t; 0,0,delta b * t^2]
private noncomputable def B (b : Bool) (n : ℕ) : M :=
  let t := step n
  !![0,t,corner b; 0,t^2,ratio b*t; 0,0,star (delta b)*t^2]
private noncomputable def L (b : Bool) : M := !![0,0,corner b; 0,0,0; 0,0,0]

private theorem image (b : Bool) (n : ℕ) : ConjImage (A b n) (B b n) := by
  let t := step n
  let u := t^2
  let v := delta b * u
  let P : M := !![1,t,t^2; 0,u,t*v; 0,0,v*(v-u)]
  let d : Fin 3 → ℂ := ![0,u,v]
  have ht : t ≠ 0 := step_ne n
  have hu : u ≠ 0 := pow_ne_zero _ ht
  have hd : delta b ≠ 0 := by cases b <;> norm_num [delta, Complex.I_ne_zero]
  have hd' : delta b - 1 ≠ 0 := by
    cases b
    · norm_num [delta]
    · change Complex.I - 1 ≠ 0
      intro h
      have hh := congrArg Complex.im h
      norm_num at hh
  have hv : v ≠ 0 := mul_ne_zero hd hu
  have hvu : v - u ≠ 0 := by
    rw [show v-u = (delta b-1)*u by dsimp [v]; ring]
    exact mul_ne_zero hd' hu
  have hs : star t = t := by simp [t,step]
  have hsr : (starRingEnd ℂ) (step n) = step n := hs
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  refine ⟨P,d,?_,?_,?_⟩
  · simpa [P, Matrix.det_fin_three] using mul_ne_zero hu (mul_ne_zero hv hvu)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, d, t, u,v, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P, d, t, u, v, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three,
        show star (step n) = step n from hs, star_mul] <;>
      cases b <;> (try simp [delta, ratio, corner, hsr, htwo, star_mul, Complex.conj_I]) <;>
      (try ring_nf) <;> (try simp [Complex.I_sq, ← pow_succ, Complex.I_mul_I]) <;> (try ring)

private theorem limitA (b : Bool) : Tendsto (A b) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hp : Tendsto (fun n => step n ^ 2) atTop (𝓝 0) := by simpa using step_lim.pow 2
  have hc := tendsto_const_nhds (x := delta b) (f := (atTop : Filter ℕ))
  have hp' : Tendsto (fun n => delta b * step n ^ 2) atTop (𝓝 0) := by simpa using hc.mul hp
  fin_cases i <;> fin_cases j <;>
    simp [A] <;> first | exact step_lim | exact hp | exact hp' | exact tendsto_const_nhds

private theorem limitB (b : Bool) : Tendsto (B b) atTop (𝓝 (L b)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hp : Tendsto (fun n => step n ^ 2) atTop (𝓝 0) := by simpa using step_lim.pow 2
  have hc := tendsto_const_nhds (x := star (delta b)) (f := (atTop : Filter ℕ))
  have hd := tendsto_const_nhds (x := ratio b) (f := (atTop : Filter ℕ))
  have hp' : Tendsto (fun n => star (delta b) * step n ^ 2) atTop (𝓝 0) := by simpa using hc.mul hp
  have hq : Tendsto (fun n => ratio b * step n) atTop (𝓝 0) := by simpa using hd.mul step_lim
  fin_cases i <;> fin_cases j <;>
    simp [B,L] <;> first | exact step_lim | exact hp | exact hp' | exact hq | exact tendsto_const_nhds

end OMA.S_mo_413621

open OMA.S_mo_413621 in
theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨A,B,L,?_,fun b => ⟨image b,limitA b,limitB b⟩⟩
  intro h
  have hh := congrArg (fun X : M => (X 0 2).re) h
  change (0:ℂ).re = (1 + Complex.I).re at hh
  norm_num [Complex.add_re] at hh
