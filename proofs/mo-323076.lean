import OMAStatements.S_mo_323076

open OMA.S_mo_323076 Set Filter
open scoped Topology

namespace BolzaSwitching

private theorem cost_pos {c₀ c₁ u : ℝ} (hc₀ : 0<c₀) (hc₁ : 0<c₁) (hu : u ∈ Icc 0 1) :
    0 < cost c₀ c₁ u := by
  rcases eq_or_lt_of_le hu.2 with h | h
  · subst u
    simpa [cost] using hc₁
  · unfold cost
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hc₀) (mul_nonneg hu.1 hc₁.le)

private theorem recontrol_range {c₀ c₁ u : ℝ} (hc₀ : 0<c₀) (hc₁ : 0<c₁) (hu : u ∈ Icc 0 1) :
    recontrol c₀ c₁ u ∈ Icc 0 1 := by
  have hC := cost_pos hc₀ hc₁ hu
  unfold recontrol
  refine ⟨div_nonneg (mul_nonneg hu.1 hc₁.le) hC.le, (div_le_iff₀ hC).2 ?_⟩
  have h := mul_nonneg (sub_nonneg.mpr hu.2) hc₀.le
  unfold cost
  linarith

private theorem fractional_control (c₀ c₁ : ℝ) (hc₀ : 0<c₀) (hc₁ : 0<c₁) :
    StrictMonoOn (recontrol c₀ c₁) (Icc 0 1) ∧
    recontrol c₀ c₁ 0 = 0 ∧ recontrol c₀ c₁ 1 = 1 ∧
    ∀ u ∈ Icc 0 1, 0 < cost c₀ c₁ u ∧ recontrol c₀ c₁ u ∈ Icc 0 1 ∧
      recontrol c₁ c₀ (recontrol c₀ c₁ u) = u := by
  refine ⟨?_, by simp [recontrol], by simp [recontrol,cost,hc₁.ne'], ?_⟩
  · intro u hu v hv huv
    have hU := cost_pos hc₀ hc₁ hu
    have hV := cost_pos hc₀ hc₁ hv
    unfold recontrol
    apply (div_lt_div_iff₀ hU hV).2
    have h : 0 < (v-u)*c₀*c₁ := mul_pos (mul_pos (sub_pos.mpr huv) hc₀) hc₁
    unfold cost
    nlinarith only [h]
  · intro u hu
    have hC := cost_pos hc₀ hc₁ hu
    have hw := recontrol_range hc₀ hc₁ hu
    refine ⟨hC,hw,?_⟩
    have hwcost := cost_pos hc₁ hc₀ hw
    apply (div_eq_iff hwcost.ne').2
    change recontrol c₀ c₁ u*c₀=u*cost c₁ c₀ (recontrol c₀ c₁ u)
    let C := cost c₀ c₁ u
    change u*c₁/C*c₀=u*((1-u*c₁/C)*c₁+(u*c₁/C)*c₀)
    have hCn : C ≠ 0 := hC.ne'
    field_simp [hCn]
    dsimp [C,cost]
    ring

private theorem vector_normalization {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ : E) (c₀ c₁ u : ℝ) (hc₀ : 0<c₀) (hc₁ : 0<c₁) (hu : u ∈ Icc 0 1) :
    (cost c₀ c₁ u)⁻¹ • blend F₀ F₁ u =
      blend (c₀⁻¹ • F₀) (c₁⁻¹ • F₁) (recontrol c₀ c₁ u) := by
  let C := cost c₀ c₁ u
  have hC : 0<C := cost_pos hc₀ hc₁ hu
  simp only [blend, smul_add, smul_smul]
  apply congrArg₂ (· + ·)
  · have h : C⁻¹*(1-u)=(1-u*c₁/C)*c₀⁻¹ := by
      field_simp [hC.ne',hc₀.ne']
      dsimp [C,cost]
      ring
    exact congrArg (· • F₀) h
  · have h : C⁻¹*u=(u*c₁/C)*c₁⁻¹ := by field_simp [hC.ne',hc₁.ne']
    exact congrArg (· • F₁) h

private theorem time_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (τ t : ℝ → ℝ) (s d c₀ c₁ u : ℝ) (F₀ F₁ : E)
    (hc₀ : 0<c₀) (hc₁ : 0<c₁) (hu : u ∈ Icc 0 1)
    (hinv : Function.LeftInverse τ t) (ht : HasDerivAt t d s)
    (hτ : HasDerivAt τ (cost c₀ c₁ u) (t s))
    (hx : HasDerivAt x (blend F₀ F₁ u) (t s)) :
    HasDerivAt (x ∘ t) (blend (c₀⁻¹ • F₀) (c₁⁻¹ • F₁) (recontrol c₀ c₁ u)) s := by
  have hid : τ ∘ t = id := funext hinv
  have hchain := hτ.scomp s ht
  rw [hid] at hchain
  have hmul : d*cost c₀ c₁ u=1 := hchain.unique (hasDerivAt_id s)
  have hd := (eq_div_iff (cost_pos hc₀ hc₁ hu).ne').2 hmul
  rw [one_div] at hd
  rw [← vector_normalization F₀ F₁ c₀ c₁ u hc₀ hc₁ hu, ← hd]
  exact hx.scomp s ht

private theorem lift_bracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₀ F₁ : E → E) (L₀ L₁ : E → ℝ) (z : E × ℝ)
    (D₀ D₁ : E →L[ℝ] E) (dL₀ dL₁ : E →L[ℝ] ℝ)
    (hF₀ : HasFDerivAt F₀ D₀ z.1) (hF₁ : HasFDerivAt F₁ D₁ z.1)
    (hL₀ : HasFDerivAt L₀ dL₀ z.1) (hL₁ : HasFDerivAt L₁ dL₁ z.1) :
    HasFDerivAt (lifted F₀ L₀) (liftDerivative D₀ dL₀) z ∧
    HasFDerivAt (lifted F₁ L₁) (liftDerivative D₁ dL₁) z ∧
    bracket (liftDerivative D₀ dL₀) (liftDerivative D₁ dL₁)
      (lifted F₀ L₀ z) (lifted F₁ L₁ z) =
      (bracket D₀ D₁ (F₀ z.1) (F₁ z.1), dL₁ (F₀ z.1)-dL₀ (F₁ z.1)) := by
  have hfst := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt (x := z)
  exact ⟨(hF₀.prodMk hL₀).comp z hfst, (hF₁.prodMk hL₁).comp z hfst, rfl⟩

private theorem costate_bracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (F₀ F₁ G : E → E)
    (D₀ D₁ DG : E →L[ℝ] E) (p' : E →L[ℝ] ℝ) (u t : ℝ)
    (hx : HasDerivAt x (F₀ (x t)+u • F₁ (x t)) t)
    (hp : HasDerivAt p p' t) (hG : HasFDerivAt G DG (x t))
    (hadj : ∀ h, p' h = -(p t (D₀ h+u • D₁ h))) :
    HasDerivAt (fun s => p s (G (x s)))
      (p t (bracket D₀ DG (F₀ (x t)) (G (x t)) +
        u • bracket D₁ DG (F₁ (x t)) (G (x t)))) t := by
  have he : p' (G (x t)) + p t (DG (F₀ (x t)+u • F₁ (x t))) =
      p t (bracket D₀ DG (F₀ (x t)) (G (x t)) +
        u • bracket D₁ DG (F₁ (x t)) (G (x t))) := by
    simp only [bracket, hadj, map_add, map_sub, map_smul, smul_eq_mul]
    ring
  rw [← he]
  exact hp.clm_apply (hG.comp_hasDerivAt t hx)

private theorem flat_second {f : ℝ → ℝ} {x : ℝ} (hmin : IsLocalMin f x) (hmax : IsLocalMax f x) :
    deriv (deriv f) x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => f x :=
    (hmax.and hmin).mono (fun _ hz => le_antisymm hz.1 hz.2)
  rw [he.deriv.deriv_eq]
  simp

private theorem one_root (a b : ℝ) (Φ A B : ℝ → ℝ) (hcont : ContinuousOn Φ (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ Φ t)
    (hode : ∀ t ∈ Ioo a b, 0 < A t ∧
      deriv (deriv Φ) t = A t*Φ t+B t*deriv Φ t)
    (hsimple : ∀ t ∈ Ioo a b, Φ t = 0 → deriv Φ t ≠ 0) :
    ∀ s t, s ∈ Icc a b → t ∈ Icc a b → Φ s = 0 → Φ t = 0 → s = t := by
  have impossible {s t : ℝ} (hst : s<t) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (hzeroS : Φ s=0) (hzeroT : Φ t=0) : False := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hinside : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
    have hne : (Icc s t).Nonempty := ⟨s,left_mem_Icc.mpr hst.le⟩
    have extremesInterior {y : ℝ} (hy : y ∈ Icc s t) (hv : Φ y ≠ 0) : y ∈ Ioo s t := by
      exact ⟨lt_of_le_of_ne hy.1 (fun h => hv (h ▸ hzeroS)),
        lt_of_le_of_ne hy.2 (fun h => hv (h.symm ▸ hzeroT))⟩
    have hflat (z : ℝ) (hz : z ∈ Icc s t) : Φ z=0 := by
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hneg | hpos
      · obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn hne (hcont.mono hsub)
        have hn : Φ y<0 := (hmin hz).trans_lt hneg
        have hyi := extremesInterior hy hn.ne
        have hyab := hinside hyi
        have hloc := hmin.isLocalMin (Icc_mem_nhds hyi.1 hyi.2)
        have hd₀ := hloc.hasDerivAt_eq_zero (hdiff y hyab).hasDerivAt
        obtain ⟨ha,hd₂⟩ := hode y hyab
        rw [hd₀, mul_zero, add_zero] at hd₂
        have hdneg : deriv (deriv Φ) y < 0 := hd₂ ▸ mul_neg_of_pos_of_neg ha hn
        have hmax := isLocalMax_of_deriv_deriv_neg hdneg hd₀ (hdiff y hyab).continuousAt
        exact hdneg.ne (flat_second hloc hmax)
      · obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hcont.mono hsub)
        have hp : 0<Φ y := hpos.trans_le (hmax hz)
        have hyi := extremesInterior hy hp.ne'
        have hyab := hinside hyi
        have hloc := hmax.isLocalMax (Icc_mem_nhds hyi.1 hyi.2)
        have hd₀ := hloc.hasDerivAt_eq_zero (hdiff y hyab).hasDerivAt
        obtain ⟨ha,hd₂⟩ := hode y hyab
        rw [hd₀, mul_zero, add_zero] at hd₂
        have hdpos : 0 < deriv (deriv Φ) y := hd₂ ▸ mul_pos ha hp
        have hmin := isLocalMin_of_deriv_deriv_pos hdpos hd₀ (hdiff y hyab).continuousAt
        exact hdpos.ne' (flat_second hmin hloc)
    let c := (s+t)/2
    have hc : c ∈ Ioo s t := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have hroot := hflat c ⟨hc.1.le,hc.2.le⟩
    have hmem : ∀ᶠ z in 𝓝 c, z ∈ Icc s t := Icc_mem_nhds hc.1 hc.2
    have he : Φ =ᶠ[𝓝 c] fun _ => 0 := hmem.mono hflat
    have hd := he.deriv_eq
    exact hsimple c (hinside hc) hroot (by simpa using hd)
  intro s t hs ht hS hT
  rcases lt_trichotomy s t with hst | he | hts
  · exact (impossible hst hs ht hS hT).elim
  · exact he
  · exact (impossible hts ht hs hT hS).elim

private theorem geometric_one_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (F₀ F₁ G : E → E)
    (D₀ D₁ DG : ℝ → E →L[ℝ] E) (dp : ℝ → E →L[ℝ] ℝ) (u A B : ℝ → ℝ)
    (hcont : ContinuousOn (fun t => p t (F₁ (x t))) (Icc a b))
    (ht : ∀ t ∈ Ioo a b,
      HasDerivAt x (F₀ (x t)+u t • F₁ (x t)) t ∧ HasDerivAt p (dp t) t ∧
      HasFDerivAt F₁ (D₁ t) (x t) ∧ HasFDerivAt G (DG t) (x t) ∧
      ∀ h, dp t h = -(p t (D₀ t h+u t • D₁ t h)))
    (hG : ∀ t ∈ Ioo a b, G (x t) = bracket (D₀ t) (D₁ t) (F₀ (x t)) (F₁ (x t)))
    (hclose : ∀ t ∈ Ioo a b, 0 < A t ∧
      bracket (D₀ t) (DG t) (F₀ (x t)) (G (x t)) +
        u t • bracket (D₁ t) (DG t) (F₁ (x t)) (G (x t)) =
        A t • F₁ (x t) + B t • G (x t))
    (hsimple : ∀ t ∈ Ioo a b, p t (F₁ (x t))=0 → p t (G (x t))≠0) :
    ∀ s t, s ∈ Icc a b → t ∈ Icc a b → p s (F₁ (x s))=0 → p t (F₁ (x t))=0 → s=t := by
  let Φ t := p t (F₁ (x t))
  let Ψ t := p t (G (x t))
  have hfirst (t : ℝ) (ht' : t ∈ Ioo a b) : HasDerivAt Φ (Ψ t) t := by
    obtain ⟨hx,hp,hF₁,_,hadj⟩ := ht t ht'
    have h := costate_bracket x p F₀ F₁ F₁ (D₀ t) (D₁ t) (D₁ t) (dp t) (u t) t hx hp hF₁ hadj
    have hself : bracket (D₁ t) (D₁ t) (F₁ (x t)) (F₁ (x t)) = 0 := sub_self _
    simpa only [hself, smul_zero, add_zero, ← hG t ht'] using h
  have hsecond (t : ℝ) (ht' : t ∈ Ioo a b) : HasDerivAt Ψ (A t*Φ t+B t*Ψ t) t := by
    obtain ⟨hx,hp,_,hDG,hadj⟩ := ht t ht'
    have h := costate_bracket x p F₀ F₁ G (D₀ t) (D₁ t) (DG t) (dp t) (u t) t hx hp hDG hadj
    simpa only [(hclose t ht').2, map_add, map_smul, smul_eq_mul] using h
  apply one_root a b Φ A B hcont (fun t ht' => (hfirst t ht').differentiableAt)
  · intro t ht'
    have hmem : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht'.1 ht'.2
    have hloc : deriv Φ =ᶠ[𝓝 t] Ψ := hmem.mono fun s hs => (hfirst s hs).deriv
    exact ⟨(hclose t ht').1, hloc.deriv_eq.trans (by rw [(hsecond t ht').deriv, hloc.eq_of_nhds])⟩
  · intro t ht' hz
    rw [(hfirst t ht').deriv]
    exact hsimple t ht' hz

private theorem endpoints (H Φ u : ℝ) (hu : u ∈ Icc 0 1)
    (hmax : ∀ w ∈ Icc 0 1, H+Φ*w ≤ H+Φ*u) :
    (0 < Φ → u = 1) ∧ (Φ < 0 → u = 0) := by
  constructor
  · intro h
    by_contra hneq
    have hs := hmax 1 (by norm_num)
    have hl := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu.2 hneq) h
    linarith
  · intro h
    by_contra hneq
    have hs := hmax 0 (by norm_num)
    have hl := mul_neg_of_neg_of_pos h (lt_of_le_of_ne hu.1 (Ne.symm hneq))
    linarith

end BolzaSwitching

theorem OMA.solution : type_of% @OMA.S_mo_323076.main :=
  ⟨BolzaSwitching.fractional_control, BolzaSwitching.vector_normalization,
    BolzaSwitching.time_change, BolzaSwitching.lift_bracket, BolzaSwitching.costate_bracket,
    BolzaSwitching.one_root, BolzaSwitching.geometric_one_root, BolzaSwitching.endpoints⟩
