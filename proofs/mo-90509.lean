import OMAStatements.S_mo_90509

-- φ(x, y) = x² + y²/2 + x y² has a nondegenerate minimum at 0 and grad φ = (2x + y², y + 2xy),
-- with eigenvalues 2 and 1 (a resonance 2 = 2·1) and the resonant term y². Restricting a
-- linearization identity Dh(p)(X p) = A (h p) to the two axes and differentiating twice at 0
-- gives A c = 2c, A b = b and 2c + 2d = A d for c = Dh(0)e₁, b = Dh(0)e₂, d = ψ''(0);
-- writing d = v₁c + v₂b forces 2c + v₂b = 0, contradicting injectivity of Dh(0).

namespace OMA.P_mo_90509

open OMA.S_mo_90509

noncomputable def φ (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2 * (1 / 2 : ℝ) + p.1 * p.2 ^ 2

noncomputable def X (p : Plane) : Plane := (2 * p.1 + p.2 ^ 2, p.2 + 2 * p.1 * p.2)

theorem grad_eq : grad φ = X := by
  funext p
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).mul_const (1 / 2 : ℝ))).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2))
  have hf : fderiv ℝ φ p = _ := h.fderiv
  unfold grad
  rw [hf]
  simp [X]
  ring

noncomputable def L0 : Plane →L[ℝ] Plane :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem X_hasFDerivAt0 : HasFDerivAt X L0 0 := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Plane))).const_mul (2 : ℝ)).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))).pow 2)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))).add
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Plane))).const_mul (2 : ℝ)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))))
  have h := h1.prodMk h2
  exact h.congr_fderiv (by ext v <;> simp [L0])

theorem L0_apply (v : Plane) : L0 v = (2 * v.1, v.2) := by
  simp [L0]

theorem L0_bij : Function.Bijective L0 := by
  constructor
  · intro a b hab
    rw [L0_apply, L0_apply, Prod.mk.injEq] at hab
    exact Prod.ext (by linarith [hab.1]) hab.2
  · intro b
    refine ⟨(b.1 / 2, b.2), ?_⟩
    rw [L0_apply]
    exact Prod.ext (by simp; ring) rfl

noncomputable def e (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)

theorem decomp (z : Plane) : z = z.1 • e 0 + z.2 • e 1 := by
  simp [e]

theorem X_axis1 (s : ℝ) : X (s • e 0) = (2 * s) • e 0 := by
  simp [X, e]

theorem X_axis2 (s : ℝ) : X (s • e 1) = s ^ 2 • e 0 + s • e 1 := by
  simp [X, e]

end OMA.P_mo_90509

open OMA.P_mo_90509 OMA.S_mo_90509 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_90509.main := by
  refine ⟨φ, by unfold φ; fun_prop, ?_, ?_, ?_⟩
  · have hn : ∀ᶠ p in 𝓝 (0 : Plane), p.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_fst.tendsto (0 : Plane)) (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hn] with p hp
    simp only [φ, Prod.fst_zero, Prod.snd_zero]
    obtain ⟨h1, h2⟩ := hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_nonneg (sq_nonneg p.2) (by linarith : (0 : ℝ) ≤ p.1 + 1 / 2)]
  · rw [grad_eq, X_hasFDerivAt0.fderiv]; exact L0_bij
  rw [grad_eq]
  rintro ⟨U, hh, hU, h0U, hφ, -, hbij, hid⟩
  set A := fderiv ℝ X 0 with hA
  have hφat : ∀ z ∈ U, ContDiffAt ℝ 3 hh z := fun z hz =>
    (hφ.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hev : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), s • e i ∈ U := by
    intro i
    have ht : Tendsto (fun s : ℝ => s • e i) (𝓝 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const :
        Continuous fun s : ℝ => s • e i)).tendsto' 0 0 (by simp)
    exact ht (hU.mem_nhds h0U)
  have hcurve : ∀ i (s : ℝ), HasDerivAt (fun s : ℝ => s • e i) (e i) s := by
    intro i s
    simpa using (hasDerivAt_id s).smul_const (e i)
  have hsm : ∀ i (s : ℝ), s • e i ∈ U → ContDiffAt ℝ 3 (fun s : ℝ => hh (s • e i)) s := by
    intro i s hs
    exact (hφat _ hs).comp s (contDiffAt_id.smul contDiffAt_const)
  have hder : ∀ i (s : ℝ), s • e i ∈ U →
      HasDerivAt (fun s : ℝ => hh (s • e i)) (fderiv ℝ hh (s • e i) (e i)) s := by
    intro i s hs
    have hd := ((hφat _ hs).differentiableAt (by norm_num)).hasFDerivAt
    exact hd.comp_hasDerivAt s (hcurve i s)
  set χ : ℝ → Plane := fun s => hh (s • e 0) with hχdef
  set ψ : ℝ → Plane := fun s => hh (s • e 1) with hψdef
  set w : ℝ → Plane := fun s => fderiv ℝ hh (s • e 1) (e 0) with hwdef
  have h00 : (0 : ℝ) • e 0 ∈ U := by simpa using h0U
  have h01 : (0 : ℝ) • e 1 ∈ U := by simpa using h0U
  have Eχ : (fun s => (2 * s) • deriv χ s) =ᶠ[𝓝 0] fun s => A (χ s) := by
    filter_upwards [hev 0] with s hs
    rw [(hder 0 s hs).deriv]
    have := hid _ hs
    rw [X_axis1, map_smul] at this
    exact this
  have hχ2 : ContDiffAt ℝ 2 (deriv χ) 0 := (hsm 0 0 h00).derivWithin (by norm_num)
  have hFχ : HasDerivAt (fun s => (2 * s) • deriv χ s)
      ((2 * (0 : ℝ)) • deriv (deriv χ) 0 + (2 : ℝ) • deriv χ 0) 0 := by
    have hc : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact hc.smul (hχ2.differentiableAt (by norm_num)).hasDerivAt
  have hGχ : HasDerivAt (fun s => A (χ s)) (A (deriv χ 0)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0
      ((hsm 0 0 h00).differentiableAt (by norm_num)).hasDerivAt
  have hAc : A (deriv χ 0) = (2 : ℝ) • deriv χ 0 := by
    have := Eχ.deriv_eq
    rw [hFχ.deriv, hGχ.deriv] at this
    simpa using this.symm
  have Eψ : (fun s => s ^ 2 • w s + s • deriv ψ s) =ᶠ[𝓝 0] fun s => A (ψ s) := by
    filter_upwards [hev 1] with s hs
    rw [(hder 1 s hs).deriv]
    have := hid _ hs
    rw [X_axis2, map_add, map_smul, map_smul] at this
    exact this
  have hwsm : ∀ s : ℝ, s • e 1 ∈ U → ContDiffAt ℝ 2 w s := by
    intro s hs
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ hh) (s • e 1) := (hφat _ hs).fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 2 (fun s : ℝ => fderiv ℝ hh (s • e 1)) s :=
      h1.comp s (contDiffAt_id.smul contDiffAt_const)
    exact h2.clm_apply contDiffAt_const
  have E2 : (fun s => (s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s))
      =ᶠ[𝓝 0] fun s => A (deriv ψ s) := by
    filter_upwards [Eψ.deriv, hev 1] with s hs hs1
    have hψ3 := hsm 1 s hs1
    have hψd : HasDerivAt (deriv ψ) (deriv (deriv ψ) s) s :=
      ((hψ3.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hwd : HasDerivAt w (deriv w s) s :=
      ((hwsm s hs1).differentiableAt (by norm_num)).hasDerivAt
    have hl : HasDerivAt (fun s => s ^ 2 • w s + s • deriv ψ s)
        ((s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s)) s := by
      have h1 := ((hasDerivAt_pow 2 s).smul hwd).add ((hasDerivAt_id s).smul hψd)
      exact h1.congr_deriv (by simp)
    have hr : HasDerivAt (fun s => A (ψ s)) (A (deriv ψ s)) s :=
      A.hasFDerivAt.comp_hasDerivAt s (hψ3.differentiableAt (by norm_num)).hasDerivAt
    rw [hl.deriv, hr.deriv] at hs
    exact hs
  have hAb : A (deriv ψ 0) = deriv ψ 0 := by
    have := E2.eq_of_nhds
    simpa using this.symm
  have hψ3 := hsm 1 0 h01
  have hψ2 : ContDiffAt ℝ 2 (deriv ψ) 0 := hψ3.derivWithin (by norm_num)
  have hψ1 : ContDiffAt ℝ 1 (deriv (deriv ψ)) 0 := hψ2.derivWithin (by norm_num)
  have hw2 := hwsm 0 h01
  have hw1 : ContDiffAt ℝ 1 (deriv w) 0 := hw2.derivWithin (by norm_num)
  have hL2 : HasDerivAt
      (fun s => (s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s))
      ((2 : ℝ) • w 0 + (deriv (deriv ψ) 0 + deriv (deriv ψ) 0)) 0 := by
    have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).smul
        (hw1.differentiableAt (by norm_num)).hasDerivAt).add
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2)).smul
        (hw2.differentiableAt (by norm_num)).hasDerivAt)).add
      (((hasDerivAt_id (0 : ℝ)).smul (hψ1.differentiableAt (by norm_num)).hasDerivAt).add
        (hψ2.differentiableAt (by norm_num)).hasDerivAt)
    exact h1.congr_deriv (by simp)
  have hR2 : HasDerivAt (fun s => A (deriv ψ s)) (A (deriv (deriv ψ) 0)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (hψ2.differentiableAt (by norm_num)).hasDerivAt
  have heq : (2 : ℝ) • w 0 + (deriv (deriv ψ) 0 + deriv (deriv ψ) 0) = A (deriv (deriv ψ) 0) := by
    have := E2.deriv_eq
    rw [hL2.deriv, hR2.deriv] at this
    exact this
  set P := fderiv ℝ hh 0 with hP
  have hc : deriv χ 0 = P (e 0) := by
    rw [(hder 0 0 h00).deriv]; simp [hP]
  have hw0 : w 0 = P (e 0) := by simp [hwdef, hP]
  have hb : deriv ψ 0 = P (e 1) := by
    rw [(hder 1 0 h01).deriv]; simp [hP]
  rw [hc] at hAc
  rw [hb] at hAb
  rw [hw0] at heq
  obtain ⟨v, hv⟩ := hbij.2 (deriv (deriv ψ) 0)
  have hd : deriv (deriv ψ) 0 = v.1 • P (e 0) + v.2 • P (e 1) := by
    rw [← hv]; conv_lhs => rw [decomp v]
    rw [map_add, map_smul, map_smul]
  rw [hd, map_add, map_smul, map_smul, hAc, hAb] at heq
  have key : P ((2 : ℝ) • e 0 + v.2 • e 1) = 0 := by
    rw [map_add, map_smul, map_smul]
    linear_combination (norm := module) heq
  have hz := hbij.1 (key.trans (map_zero P).symm)
  have := congrArg Prod.fst hz
  simp [e] at this
