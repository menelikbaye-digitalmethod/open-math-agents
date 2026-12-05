import OMAStatements.S_mo_155841
import Mathlib

open OMA.S_mo_155841

private lemma hasDerivAt_sq_add_sq {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun w => f w ^ 2 + g w ^ 2) (2 * f z * deriv f z + 2 * g z * deriv g z) z := by
  have h1 : HasDerivAt (fun w => f w ^ 2) (2 * f z * deriv f z) z := by
    have hmul := hf.hasDerivAt.mul hf.hasDerivAt
    have hfn : f * f = (fun w => f w ^ 2) := funext fun w => (sq (f w)).symm
    have hval : deriv f z * f z + f z * deriv f z = 2 * f z * deriv f z := by ring
    rwa [hfn, hval] at hmul
  have h2 : HasDerivAt (fun w => g w ^ 2) (2 * g z * deriv g z) z := by
    have hmul := hg.hasDerivAt.mul hg.hasDerivAt
    have hfn : g * g = (fun w => g w ^ 2) := funext fun w => (sq (g w)).symm
    have hval : deriv g z * g z + g z * deriv g z = 2 * g z * deriv g z := by ring
    rwa [hfn, hval] at hmul
  exact h1.add h2

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let z₀ : ℂ := (p : ℂ)
  let f : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  have hP_eq : P = fun z => f z ^ 2 + g z ^ 2 := rfl
  have hp_ne : z₀ ≠ 0 := by dsimp [z₀]; exact_mod_cast hp.ne_zero
  -- 1. Analyticity of f, Gamma, g, and P at p
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)
  have hf_an : AnalyticAt ℂ f z₀ := hf_diff.analyticAt z₀
  have hΓ_an : AnalyticAt ℂ Complex.Gamma z₀ := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hz₀_mem : z₀ ∈ {z : ℂ | 0 < z.re} := by
      change 0 < (p : ℂ).re
      simpa using hp.pos
    have hΓ_diff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
      intro z hz
      refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
      intro m hm
      have hre : z.re = -(m : ℝ) := by
        simpa using congrArg Complex.re hm
      have hz' : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hΓ_diff.analyticAt (hU.mem_nhds hz₀_mem)
  have hg_an : AnalyticAt ℂ g z₀ := by
    have hinner : AnalyticAt ℂ (fun z => (Real.pi : ℂ) * (Complex.Gamma z + 1) / z) z₀ :=
      (analyticAt_const.mul (hΓ_an.add analyticAt_const)).div analyticAt_id hp_ne
    exact (Complex.differentiable_sin.analyticAt _).comp hinner
  have hP_an : AnalyticAt ℂ P z₀ := by
    rw [hP_eq]
    exact (hf_an.pow 2).add (hg_an.pow 2)
  -- 2. Values at p: f p = 0 and g p = 0 (via Wilson's theorem)
  have hf0 : f z₀ = 0 := by
    change Complex.sin ((Real.pi : ℂ) * (p : ℂ)) = 0
    rw [mul_comm, Complex.sin_nat_mul_pi]
  have hg0 : g z₀ = 0 := by
    have hwilson : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.wilsons_lemma p]
      ring
    obtain ⟨k, hk⟩ : p ∣ (p - 1).factorial + 1 :=
      (ZMod.natCast_eq_zero_iff ((p - 1).factorial + 1) p).mp hwilson
    have hΓp : Complex.Gamma z₀ = ((p - 1).factorial : ℂ) := by
      have hp1 : ((p - 1 : ℕ) : ℂ) + 1 = z₀ := by
        dsimp [z₀]
        exact_mod_cast Nat.sub_add_cancel hp.one_le
      rw [← hp1, Complex.Gamma_nat_eq_factorial]
    have hnum : Complex.Gamma z₀ + 1 = z₀ * (k : ℂ) := by
      rw [hΓp]
      dsimp [z₀]
      exact_mod_cast hk
    have harg : (Real.pi : ℂ) * (Complex.Gamma z₀ + 1) / z₀ = (k : ℂ) * Real.pi := by
      rw [hnum]
      field_simp [hp_ne]
    change Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z₀ + 1) / z₀) = 0
    rw [harg, Complex.sin_nat_mul_pi]
  -- 3. First derivatives of f and g at p
  have hdf_sq : (deriv f z₀) ^ 2 = (Real.pi : ℂ) ^ 2 := by
    have hdf : HasDerivAt f (Complex.cos ((Real.pi : ℂ) * z₀) * (Real.pi : ℂ)) z₀ := by
      have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) z₀ := by
        simpa using (hasDerivAt_id z₀).const_mul (Real.pi : ℂ)
      exact (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z₀)).comp z₀ hlin
    rw [hdf.deriv]
    have hcos_sq : Complex.cos ((Real.pi : ℂ) * z₀) ^ 2 = 1 := by
      have hsc := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * z₀)
      have hsin0 : Complex.sin ((Real.pi : ℂ) * z₀) = 0 := hf0
      rw [hsin0] at hsc
      simpa using hsc
    calc
      (Complex.cos ((Real.pi : ℂ) * z₀) * (Real.pi : ℂ)) ^ 2
          = Complex.cos ((Real.pi : ℂ) * z₀) ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
      _ = (Real.pi : ℂ) ^ 2 := by rw [hcos_sq, one_mul]
  have hdg_im : (deriv g z₀).im = 0 := by
    have hdg_real : HasDerivAt (fun x : ℝ => g (x : ℂ)) (deriv g z₀) (p : ℝ) := by
      have h := hg_an.differentiableAt.hasDerivAt
      have hz : ((p : ℝ) : ℂ) = z₀ := by simp [z₀]
      rw [← hz] at h
      exact h.comp_ofReal
    have him1 : HasDerivAt (fun x : ℝ => (g (x : ℂ)).im) (deriv g z₀).im (p : ℝ) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p : ℝ) hdg_real
    have hfun0 : (fun x : ℝ => (g (x : ℂ)).im) = fun _ => (0 : ℝ) := by
      funext x
      have hgx : g (x : ℂ) = ((Real.sin (Real.pi * (Real.Gamma x + 1) / x) : ℝ) : ℂ) := by
        dsimp [g]
        rw [Complex.Gamma_ofReal]
        push_cast
        rfl
      rw [hgx, Complex.ofReal_im]
    have him2 : HasDerivAt (fun x : ℝ => (g (x : ℂ)).im) 0 (p : ℝ) := by
      rw [hfun0]
      exact hasDerivAt_const (p : ℝ) (0 : ℝ)
    exact him1.unique him2
  have hdg_eq : deriv g z₀ = ((deriv g z₀).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hdg_im
  -- 4. First two iterated derivatives vanish, second iterated derivative is nonzero
  have hP0 : iteratedDeriv 0 P z₀ = 0 := by
    rw [iteratedDeriv_zero, hP_eq]
    simp [hf0, hg0]
  have hderivP_ev : deriv P =ᶠ[nhds z₀] fun z => 2 * f z * deriv f z + 2 * g z * deriv g z := by
    filter_upwards [hf_an.eventually_analyticAt, hg_an.eventually_analyticAt] with z hfz hgz
    rw [hP_eq]
    exact (hasDerivAt_sq_add_sq hfz.differentiableAt hgz.differentiableAt).deriv
  have hP1 : iteratedDeriv 1 P z₀ = 0 := by
    rw [iteratedDeriv_one, hderivP_ev.self_of_nhds]
    simp [hf0, hg0]
  have hP2_ne : iteratedDeriv 2 P z₀ ≠ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderivP_ev.deriv_eq]
    have hterm1 : HasDerivAt (fun z => 2 * f z * deriv f z)
        ((2 * deriv f z₀) * deriv f z₀ + (2 * f z₀) * deriv (deriv f) z₀) z₀ := by
      exact (hf_an.differentiableAt.hasDerivAt.const_mul 2).mul
        hf_an.deriv.differentiableAt.hasDerivAt
    have hterm2 : HasDerivAt (fun z => 2 * g z * deriv g z)
        ((2 * deriv g z₀) * deriv g z₀ + (2 * g z₀) * deriv (deriv g) z₀) z₀ := by
      exact (hg_an.differentiableAt.hasDerivAt.const_mul 2).mul
        hg_an.deriv.differentiableAt.hasDerivAt
    have hsum : HasDerivAt (fun z => 2 * f z * deriv f z + 2 * g z * deriv g z)
        ((2 * deriv f z₀) * deriv f z₀ + (2 * f z₀) * deriv (deriv f) z₀ +
          ((2 * deriv g z₀) * deriv g z₀ + (2 * g z₀) * deriv (deriv g) z₀)) z₀ :=
      hterm1.add hterm2
    rw [hsum.deriv]
    have hval :
        (2 * deriv f z₀) * deriv f z₀ + (2 * f z₀) * deriv (deriv f) z₀ +
          ((2 * deriv g z₀) * deriv g z₀ + (2 * g z₀) * deriv (deriv g) z₀) =
          ((2 * (Real.pi ^ 2 + (deriv g z₀).re ^ 2) : ℝ) : ℂ) := by
      rw [hf0, hg0]
      have hdg_sq : (deriv g z₀) ^ 2 = (((deriv g z₀).re ^ 2 : ℝ) : ℂ) := by
        rw [hdg_eq]
        push_cast
        rfl
      calc
        (2 * deriv f z₀) * deriv f z₀ + (2 * 0) * deriv (deriv f) z₀ +
            ((2 * deriv g z₀) * deriv g z₀ + (2 * 0) * deriv (deriv g) z₀)
            = 2 * ((deriv f z₀) ^ 2 + (deriv g z₀) ^ 2) := by ring
        _ = 2 * ((Real.pi : ℂ) ^ 2 + (((deriv g z₀).re ^ 2 : ℝ) : ℂ)) := by
            rw [hdf_sq, hdg_sq]
        _ = ((2 * (Real.pi ^ 2 + (deriv g z₀).re ^ 2) : ℝ) : ℂ) := by
            push_cast
            ring
    rw [hval]
    have hpos : (0 : ℝ) < 2 * (Real.pi ^ 2 + (deriv g z₀).re ^ 2) := by
      have hpi : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hsq : (0 : ℝ) ≤ (deriv g z₀).re ^ 2 := sq_nonneg _
      linarith
    exact_mod_cast hpos.ne'
  -- 5. Conclude analyticOrderAt P (p : ℂ) = 2
  have hord : analyticOrderAt P z₀ = ((2 : ℕ) : ℕ∞) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hP_an]
    refine ⟨fun k hk => ?_, hP2_ne⟩
    interval_cases k
    · exact hP0
    · exact hP1
  simpa [z₀] using hord
