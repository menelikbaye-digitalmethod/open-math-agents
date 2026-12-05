import OMAStatements.S_mo_382577

open Filter Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382577.main) := by
  intro hmain
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := (-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨A, B, C, hsmooth, hmetric, hdiv⟩ :=
    hmain P Q (fun _ => ⟨P.contDiff, Q.contDiff⟩) (fun z => by
      rw [P.fderiv, Q.fderiv]
      simp [P, Q])
  let U : Set (ℝ × ℝ) := {z | P z ≠ 0 ∨ Q z ≠ 0}
  let ρ : ℝ × ℝ → ℝ := fun z => Real.sqrt (A z * C z - B z ^ 2)
  have hU : IsOpen U := by
    change IsOpen (P ⁻¹' {y : ℝ | y ≠ 0} ∪ Q ⁻¹' {y : ℝ | y ≠ 0})
    exact (isOpen_ne.preimage P.continuous).union (isOpen_ne.preimage Q.continuous)
  have hρ (z) (hz : z ∈ U) : DifferentiableAt ℝ ρ z := by
    obtain ⟨hA, hB, hC⟩ := hsmooth 1
    have h := ((hA.mul hC).sub (hB.pow 2)).differentiableOn (by norm_num) z hz
    exact (h.differentiableAt (hU.mem_nhds hz)).sqrt (hmetric z hz).2.ne'
  have hflow (z) (hz : z ∈ U) : fderiv ℝ ρ z (P z, Q z) = ρ z := by
    have h := hdiv z hz
    change fderiv ℝ (ρ * ⇑P) z (1, 0) + fderiv ℝ (ρ * ⇑Q) z (0, 1) = 0 at h
    rw [((hρ z hz).hasFDerivAt.mul P.hasFDerivAt).fderiv,
      ((hρ z hz).hasFDerivAt.mul Q.hasFDerivAt).fderiv] at h
    have hv : (P z, Q z) = P z • ((1, 0) : ℝ × ℝ) + Q z • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp [P, Q, smul_eq_mul] at h ⊢
    linarith
  -- Each curve (a / s, s²) is tangent to a rescaling of the vector field for s > 0.
  have htransport (a : ℝ) (ha : 0 < a) : ρ (a, 1) = a * ρ (1, a ^ 2) := by
    let γ : ℝ → ℝ × ℝ := fun s => (a / s, s ^ 2)
    have hconst (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun r => r * ρ (γ r)) 0 s := by
      have hs' : 0 < s := hs
      have hγU : γ s ∈ U := Or.inl (div_ne_zero ha.ne' hs'.ne')
      have hγ : HasDerivAt γ (-(a / s ^ 2), 2 * s) s := by
        have h₁ := (hasDerivAt_const s a).div (hasDerivAt_id s) hs'.ne'
        have h₂ := hasDerivAt_pow 2 s
        simpa [γ, neg_div] using h₁.prodMk h₂
      have hv : s • ((-(a / s ^ 2), 2 * s) : ℝ × ℝ) = -(P (γ s), Q (γ s)) := by
        ext <;> simp [P, Q, γ, smul_eq_mul] <;> field_simp [hs'.ne']
      have hd : s * fderiv ℝ ρ (γ s) (-(a / s ^ 2), 2 * s) = -ρ (γ s) := by
        rw [← smul_eq_mul, ← map_smul, hv, map_neg, hflow (γ s) hγU]
      have h := (hasDerivAt_id s).mul ((hρ (γ s) hγU).hasFDerivAt.comp_hasDerivAt s hγ)
      change HasDerivAt (fun r => r * ρ (γ r))
        (1 * ρ (γ s) + s * fderiv ℝ ρ (γ s) (-(a / s ^ 2), 2 * s)) s at h
      convert h using 1
      linarith
    have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    have h := hopen.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs => (hconst s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hconst s hs).deriv) (show a ∈ Ioi (0 : ℝ) from ha)
      (show (1 : ℝ) ∈ Ioi 0 by simp)
    simpa [γ, div_self ha.ne'] using h.symm
  -- Take limits at the regular points on the two axes.
  have hy : ((0, 1) : ℝ × ℝ) ∈ U := by norm_num [U, P, Q]
  have hx : ((1, (0 : ℝ) ^ 2) : ℝ × ℝ) ∈ U := by norm_num [U, P, Q]
  let f : ℝ → ℝ := fun a => ρ (a, 1)
  let g : ℝ → ℝ := fun a => a * ρ (1, a ^ 2)
  have hf : ContinuousAt f 0 :=
    (hρ _ hy).continuousAt.comp (f := fun a : ℝ => (a, 1)) (x := 0)
      (continuous_id.prodMk continuous_const).continuousAt
  have hg : ContinuousAt g 0 :=
    continuousAt_id.mul ((hρ _ hx).continuousAt.comp
      (f := fun a : ℝ => (1, a ^ 2)) (x := 0)
      (continuous_const.prodMk (continuous_id.pow 2)).continuousAt)
  let _ : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hmem : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := self_mem_nhdsWithin
  have heq : f =ᶠ[𝓝[Ioi (0 : ℝ)] 0] g :=
    Filter.mem_of_superset hmem fun a ha => htransport a ha
  have hzero := tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  have hpos : 0 < ρ (0, 1) := Real.sqrt_pos.2 (hmetric _ hy).2
  simp [f, g] at hzero
  exact hpos.ne' hzero

