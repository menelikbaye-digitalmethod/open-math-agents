import OMAStatements.S_mo_395311

namespace OMA.S_mo_395311

open Set Metric Filter

private theorem annulus_eq (r : ℝ) :
    annulus r = ball (0 : ℂ) r ∩ (closedBall 0 1)ᶜ := by
  ext z
  simp [annulus, and_comm]

private theorem open_annulus (r : ℝ) : IsOpen (annulus r) := by
  rw [annulus_eq]
  exact isOpen_ball.inter isClosed_closedBall.isOpen_compl

private theorem closure_annulus {r : ℝ} (hr : 1 < r) :
    closure (annulus r) = closedBall (0 : ℂ) r ∩ (ball 0 1)ᶜ := by
  rw [annulus_eq, closure_inter_of_codisjoint_interior, closure_ball _ (by positivity),
    closure_compl, interior_closedBall _ one_ne_zero]
  rw [isOpen_ball.interior_eq, isClosed_closedBall.isOpen_compl.interior_eq]
  rw [codisjoint_iff]
  change ball (0 : ℂ) r ∪ (closedBall 0 1)ᶜ = univ
  ext z
  simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff, mem_univ,
    iff_true]
  by_cases hz : ‖z‖ ≤ 1
  · exact Or.inl (hz.trans_lt hr)
  · exact Or.inr hz

private theorem mem_closed {r : ℝ} (hr : 1 < r) {z : ℂ} :
    z ∈ closure (annulus r) ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r := by
  simp [closure_annulus hr, and_comm]

private theorem interior_closed {r : ℝ} (hr : 1 < r) :
    interior (closure (annulus r)) = annulus r := by
  rw [closure_annulus hr, interior_inter, interior_closedBall _ (by positivity),
    interior_compl, closure_ball _ one_ne_zero, annulus_eq]

private theorem rank_gt_one : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

private theorem preconnected_annulus (r : ℝ) : IsPreconnected (annulus r) := by
  have heq : (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo 1 r ×ˢ sphere (0 : ℂ) 1) =
      annulus r := by
    ext z
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have ht' : 0 ≤ t := by linarith [ht.1]
      simpa [annulus, norm_smul, abs_of_nonneg ht', mem_sphere_zero_iff_norm.mp hv] using ht
    · intro hz
      have hz' : ‖z‖ ≠ 0 := by have := hz.1; linarith
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hz']
      · exact (smul_smul _ _ _).trans (by rw [mul_inv_cancel₀ hz', one_smul])
  rw [← heq]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere rank_gt_one 0 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn

private theorem ambient_apply {r : ℝ} (f : C(closure (annulus r), ℂ)) {z : ℂ}
    (hz : z ∈ closure (annulus r)) : ambient r f z = f ⟨z, hz⟩ := by
  simp [ambient, hz]

private theorem ambient_continuous {r : ℝ} (f : C(closure (annulus r), ℂ)) :
    ContinuousOn (ambient r f) (closure (annulus r)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  exact ambient_apply f z.2

private theorem function_regular {r : ℝ} (hr : 1 < r) (f : AnnulusAlg r) :
    DiffContOnCl ℂ (ambient r f.1) (annulus r) := by
  refine ⟨?_, ambient_continuous f.1⟩
  have hf : DifferentiableOn ℂ (ambient r f.1) (interior (closure (annulus r))) := f.2
  exact hf.mono (interior_closed hr).ge

private noncomputable def pack (r : ℝ) (f : ℂ → ℂ)
    (hc : ContinuousOn f (closure (annulus r)))
    (hd : DifferentiableOn ℂ f (interior (closure (annulus r)))) : AnnulusAlg r :=
  ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩, hd.congr (fun z hz => by
    rw [ambient_apply _ (interior_subset hz)]
    rfl)⟩

private noncomputable def coordinate (r : ℝ) : AnnulusAlg r :=
  pack r id continuousOn_id differentiableOn_id

private noncomputable def evaluate {r : ℝ} (z : closure (annulus r)) : AnnulusAlg r →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ z).comp (AnnulusAlg r).val

private theorem evaluate_apply {r : ℝ} (z : closure (annulus r)) (f : AnnulusAlg r) :
    evaluate z f = f.1 z := rfl

private theorem eval_coordinate {r : ℝ} (z : closure (annulus r)) :
    evaluate z (coordinate r) = z := rfl

private theorem isUnit_iff_eval {r : ℝ} (f : AnnulusAlg r) :
    IsUnit f ↔ ∀ z : closure (annulus r), evaluate z f ≠ 0 := by
  constructor
  · intro hf z
    exact (hf.map (evaluate z)).ne_zero
  · intro hf
    have hne : ∀ z ∈ closure (annulus r), ambient r f.1 z ≠ 0 := by
      intro z hz
      rw [ambient_apply _ hz]
      exact hf ⟨z, hz⟩
    have hd : DifferentiableOn ℂ (ambient r f.1) (interior (closure (annulus r))) := f.2
    let g := pack r (fun z => (ambient r f.1 z)⁻¹)
      ((ambient_continuous f.1).inv₀ hne) (hd.inv (fun z hz => hne z (interior_subset hz)))
    refine isUnit_iff_exists_inv.mpr ⟨g, ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change f.1 z * (ambient r f.1 z)⁻¹ = 1
    rw [ambient_apply _ z.2]
    exact mul_inv_cancel₀ (hf z)

private noncomputable def induced {r R : ℝ} (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    ℂ → ℂ := ambient r (e (coordinate R)).1

private theorem induced_range {r R : ℝ} (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    induced e '' closure (annulus r) = closure (annulus R) := by
  ext w
  have hu : ∀ {s : ℝ} (f : AnnulusAlg s),
      (∃ z ∈ closure (annulus s), ambient s f.1 z = w) ↔
        ¬ IsUnit (f + algebraMap ℂ (AnnulusAlg s) (-w)) := by
    intro s f
    rw [isUnit_iff_eval]
    push Not
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      simpa only [map_add, AlgHom.commutes, Algebra.algebraMap_self_apply, add_neg_eq_zero, evaluate_apply] using
        (ambient_apply f.1 hz).symm.trans h
    · rintro ⟨z, hz⟩
      simp only [map_add, AlgHom.commutes, Algebra.algebraMap_self_apply, add_neg_eq_zero] at hz
      exact ⟨z, z.2, (ambient_apply f.1 z.2).trans hz⟩
  change (∃ z ∈ closure (annulus r), induced e z = w) ↔ w ∈ closure (annulus R)
  unfold induced
  rw [hu]
  have he : IsUnit (e (coordinate R) + algebraMap ℂ (AnnulusAlg r) (-w)) ↔
      IsUnit (coordinate R + algebraMap ℂ (AnnulusAlg R) (-w)) := by
    have hmap := map_add e (coordinate R) (algebraMap ℂ (AnnulusAlg R) (-w))
    rw [e.commutes] at hmap
    rw [← hmap]
    exact ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩
  rw [he, ← hu]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [ambient_apply (coordinate R).1 hz] at h
    change z = w at h
    exact h ▸ hz
  · intro hw
    exact ⟨w, hw, ambient_apply (coordinate R).1 hw⟩

private theorem induced_maps_closed {r R : ℝ} (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    MapsTo (induced e) (closure (annulus r)) (closure (annulus R)) := by
  intro z hz
  rw [← induced_range e]
  exact mem_image_of_mem _ hz


private theorem induced_regular {r R : ℝ} (hr : 1 < r)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    DiffContOnCl ℂ (induced e) (annulus r) :=
  function_regular hr (e (coordinate R))

private theorem induced_not_constant {r R : ℝ} (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) (c : ℂ) :
    ¬ EqOn (induced e) (fun _ => c) (closure (annulus r)) := by
  intro hc
  have hp : (1 : ℂ) ∈ induced e '' closure (annulus r) := by
    rw [induced_range e, mem_closed hR]
    simpa using hR.le
  have hm : (-1 : ℂ) ∈ induced e '' closure (annulus r) := by
    rw [induced_range e, mem_closed hR]
    simpa using hR.le
  obtain ⟨x, hx, heqx⟩ := hp
  obtain ⟨y, hy, heqy⟩ := hm
  have : (1 : ℂ) = -1 := heqx.symm.trans ((hc hx).trans ((hc hy).symm.trans heqy))
  norm_num at this

private theorem induced_maps_open {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    MapsTo (induced e) (annulus r) (annulus R) := by
  have hb : ∀ z ∈ closure (annulus r), 1 ≤ ‖induced e z‖ ∧ ‖induced e z‖ ≤ R :=
    fun z hz => (mem_closed hR).mp (induced_maps_closed e hz)
  have hn : ∀ z ∈ closure (annulus r), induced e z ≠ 0 := by
    intro z hz hzero
    have h := (hb z hz).1
    rw [hzero, norm_zero] at h
    norm_num at h
  have hreg := induced_regular hr e
  intro z hz
  have hz' := hb z (subset_closure hz)
  constructor
  · refine lt_of_le_of_ne hz'.1 fun heq => ?_
    apply induced_not_constant hR e (induced e z)
    have hmax : IsMaxOn (norm ∘ (induced e)⁻¹) (annulus r) z := by
      intro x hx
      change ‖(induced e x)⁻¹‖ ≤ ‖(induced e z)⁻¹‖
      rw [norm_inv, norm_inv, ← heq, inv_one]
      exact (inv_le_one₀ (zero_lt_one.trans_le (hb x (subset_closure hx)).1)).mpr
        (hb x (subset_closure hx)).1
    have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (preconnected_annulus r) (open_annulus r) (hreg.inv hn) hz hmax
    intro x hx
    simpa only [Pi.inv_apply, inv_inv, Function.const_apply] using
      congrArg Inv.inv (hconst hx)
  · refine lt_of_le_of_ne hz'.2 fun heq => ?_
    apply induced_not_constant hR e (induced e z)
    refine Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (preconnected_annulus r) (open_annulus r) hreg hz ?_
    intro x hx
    change ‖induced e x‖ ≤ ‖induced e z‖
    rw [heq]
    exact (hb x (subset_closure hx)).2

private theorem induced_composition {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) (f : AnnulusAlg R) :
    EqOn (ambient r (e f).1) (ambient R f.1 ∘ induced e) (closure (annulus r)) := by
  have hreg := function_regular hR f
  have hcont : ContinuousOn (ambient R f.1 ∘ induced e) (closure (annulus r)) :=
    hreg.continuousOn.comp (induced_regular hr e).continuousOn (induced_maps_closed e)
  refine EqOn.of_subset_closure ?_ (ambient_continuous (e f).1) hcont subset_closure Subset.rfl
  intro z hz
  let w := induced e z
  have hw : w ∈ annulus R := induced_maps_open hr hR e hz
  have hnhds := (open_annulus R).mem_nhds hw
  have hds := (Complex.differentiableOn_dslope hnhds).mpr hreg.differentiableOn
  have hcs := (continuousOn_dslope (mem_of_superset hnhds subset_closure)).mpr
    ⟨hreg.continuousOn, hreg.differentiableOn.differentiableAt hnhds⟩
  let q := pack R (dslope (ambient R f.1) w) hcs
    (hds.mono (interior_closed hR).le)
  let c := algebraMap ℂ (AnnulusAlg R) (ambient R f.1 w)
  let k := algebraMap ℂ (AnnulusAlg R) (-w)
  have hfactor : f = (coordinate R + k) * q + c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change evaluate x f = evaluate x ((coordinate R + k) * q + c)
    simp only [map_add, map_mul, eval_coordinate, k, c, AlgHom.commutes,
      Algebra.algebraMap_self_apply]
    change f.1 x = (↑x + -w) * dslope (ambient R f.1) w x + ambient R f.1 w
    rw [← ambient_apply f.1 x.2, ← sub_eq_add_neg]
    rw [← smul_eq_mul, sub_smul_dslope, sub_add_cancel]
  let ev := (evaluate ⟨z, subset_closure hz⟩).comp e.toAlgHom
  have heq := congrArg ev hfactor
  have hew : ev (coordinate R) = w := (ambient_apply (e (coordinate R)).1 (subset_closure hz)).symm
  simp only [map_add, map_mul, hew, k, c, AlgHom.commutes, Algebra.algebraMap_self_apply,
    add_neg_cancel, zero_mul, zero_add] at heq
  exact (ambient_apply (e f).1 (subset_closure hz)).trans heq

private theorem induced_inverse {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    EqOn (induced e.symm ∘ induced e) id (closure (annulus r)) := by
  intro z hz
  have h := (induced_composition hr hR e (e.symm (coordinate r))) hz
  rw [AlgEquiv.apply_symm_apply, ambient_apply _ hz] at h
  exact h.symm

private theorem induced_injective {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    InjOn (induced e) (closure (annulus r)) := by
  intro x hx y hy heq
  exact ((induced_inverse hr hR e) hx).symm.trans
    ((congrArg (induced e.symm) heq).trans ((induced_inverse hr hR e) hy))

private theorem norm_induced_boundary {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) {z : ℂ}
    (hz : z ∈ frontier (annulus r)) :
    ‖induced e z‖ = 1 ∨ ‖induced e z‖ = R := by
  rw [frontier, (open_annulus r).interior_eq] at hz
  have hb := (mem_closed hR).mp (induced_maps_closed e hz.1)
  by_contra! hn
  have hi : induced e z ∈ annulus R :=
    ⟨lt_of_le_of_ne hb.1 (Ne.symm hn.1), lt_of_le_of_ne hb.2 hn.2⟩
  have heq : induced e.symm (induced e z) = z := induced_inverse hr hR e hz.1
  exact hz.2 (heq ▸ induced_maps_open hR hr e.symm hi)


private theorem mem_frontier_annulus {r : ℝ} (hr : 1 < r) {z : ℂ} :
    z ∈ frontier (annulus r) ↔ ‖z‖ = 1 ∨ ‖z‖ = r := by
  rw [frontier, (open_annulus r).interior_eq, Set.mem_sdiff, mem_closed hr]
  change (1 ≤ ‖z‖ ∧ ‖z‖ ≤ r) ∧ ¬ (1 < ‖z‖ ∧ ‖z‖ < r) ↔ _
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hn⟩
    rcases h₁.eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr (h₂.antisymm (not_lt.mp fun h => hn ⟨hlt, h⟩))
  · rintro (heq | heq) <;> simp [heq, hr.le]

private theorem norm_constant_on_boundary_circle {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) {t : ℝ} (ht : t = 1 ∨ t = r) :
    (∀ z : ℂ, ‖z‖ = t → ‖induced e z‖ = 1) ∨
      (∀ z : ℂ, ‖z‖ = t → ‖induced e z‖ = R) := by
  let S := sphere (0 : ℂ) t
  have hf : S ⊆ frontier (annulus r) := by
    intro z hz
    exact (mem_frontier_annulus hr).mpr ((mem_sphere_zero_iff_norm.mp hz).symm ▸ ht)
  have hp := (isPreconnected_sphere rank_gt_one (0 : ℂ) t).image
    (norm ∘ induced e) ((induced_regular hr e).continuousOn.norm.mono (hf.trans frontier_subset_closure))
  have hval : ∀ z ∈ S, ‖induced e z‖ = 1 ∨ ‖induced e z‖ = R :=
    fun z hz => norm_induced_boundary hr hR e (hf hz)
  by_cases h : ∀ z ∈ S, ‖induced e z‖ = 1
  · exact Or.inl fun z hz => h z (mem_sphere_zero_iff_norm.mpr hz)
  · push Not at h
    obtain ⟨y, hy, hne⟩ := h
    have hRmem : R ∈ (norm ∘ induced e) '' S :=
      ⟨y, hy, (hval y hy).resolve_left hne⟩
    right
    intro z hz
    have hz' : z ∈ S := mem_sphere_zero_iff_norm.mpr hz
    rcases hval z hz' with heq | heq
    · have h1mem : 1 ∈ (norm ∘ induced e) '' S := ⟨z, hz', heq⟩
      have hmid : (1 + R) / 2 ∈ (norm ∘ induced e) '' S :=
        hp.ordConnected.out h1mem hRmem ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, heqw⟩ := hmid
      change ‖induced e w‖ = (1 + R) / 2 at heqw
      rcases hval w hw with hw' | hw' <;> linarith
    · exact heq

private theorem boundary_orientation {r R : ℝ} (hr : 1 < r) (hR : 1 < R)
    (e : AnnulusAlg R ≃ₐ[ℂ] AnnulusAlg r) :
    ((∀ z : ℂ, ‖z‖ = 1 → ‖induced e z‖ = 1) ∧
      (∀ z : ℂ, ‖z‖ = r → ‖induced e z‖ = R)) ∨
    ((∀ z : ℂ, ‖z‖ = 1 → ‖induced e z‖ = R) ∧
      (∀ z : ℂ, ‖z‖ = r → ‖induced e z‖ = 1)) := by
  have hhit {w : ℂ} (hw : w ∈ frontier (annulus R)) :
      ∃ z ∈ frontier (annulus r), induced e z = w := by
    have hw' : w ∈ induced e '' closure (annulus r) :=
      (induced_range e).symm ▸ frontier_subset_closure hw
    obtain ⟨z, hz, heq⟩ := hw'
    rw [frontier, (open_annulus r).interior_eq]
    refine ⟨z, ⟨hz, fun hi => ?_⟩, heq⟩
    exact (show w ∉ annulus R by
      rw [frontier, (open_annulus R).interior_eq] at hw
      exact hw.2) (heq ▸ induced_maps_open hr hR e hi)
  have h1 : (1 : ℂ) ∈ frontier (annulus R) :=
    (mem_frontier_annulus hR).mpr (Or.inl norm_one)
  have h2 : (R : ℂ) ∈ frontier (annulus R) := by
    apply (mem_frontier_annulus hR).mpr
    right
    simp [abs_of_pos (zero_lt_one.trans hR)]
  rcases norm_constant_on_boundary_circle hr hR e (t := 1) (Or.inl rfl) with hi | hi <;>
    rcases norm_constant_on_boundary_circle hr hR e (t := r) (Or.inr rfl) with ho | ho
  · obtain ⟨z, hz, heq⟩ := hhit h2
    have hnorm : ‖induced e z‖ = R :=
      (congrArg norm heq).trans (by simp [abs_of_pos (zero_lt_one.trans hR)])
    rcases (mem_frontier_annulus hr).mp hz with hz' | hz'
    · exact False.elim (hR.ne ((hi z hz').symm.trans hnorm))
    · exact False.elim (hR.ne ((ho z hz').symm.trans hnorm))
  · exact Or.inl ⟨hi, ho⟩
  · exact Or.inr ⟨hi, ho⟩
  · obtain ⟨z, hz, heq⟩ := hhit h1
    have hnorm : ‖induced e z‖ = 1 := (congrArg norm heq).trans norm_one
    rcases (mem_frontier_annulus hr).mp hz with hz' | hz'
    · exact False.elim (hR.ne (hnorm.symm.trans (hi z hz')))
    · exact False.elim (hR.ne (hnorm.symm.trans (ho z hz')))

open Complex.HadamardThreeLines in
private theorem closure_strip {L : ℝ} (hL : 0 < L) :
    closure (verticalStrip 0 L) = verticalClosedStrip 0 L := by
  change closure (Complex.re ⁻¹' Ioo 0 L) = Complex.re ⁻¹' Icc 0 L
  rw [← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
    closure_Ioo hL.ne]

open Complex.HadamardThreeLines in
private theorem unit_modulus_on_strip {L : ℝ} (hL : 0 < L) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (verticalStrip 0 L))
    (hF₀ : ∀ z ∈ closure (verticalStrip 0 L), F z ≠ 0)
    {M : ℝ}
    (hbound : ∀ z : ℂ, z.re ∈ Icc 0 L → ‖F z‖ ≤ M ∧ ‖(F z)⁻¹‖ ≤ M)
    (hedge : ∀ z : ℂ, z.re = 0 ∨ z.re = L → ‖F z‖ = 1) :
    ∀ z : ℂ, z.re ∈ Icc 0 L → ‖F z‖ = 1 := by
  intro z hz
  have hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 L) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hbound w hw).1
  have hBi : BddAbove ((norm ∘ F⁻¹) '' verticalClosedStrip 0 L) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hbound w hw).2
  have hupper : ‖F z‖ ≤ 1 := by
    simpa only [Real.one_rpow, one_mul] using
      norm_le_interp_of_mem_verticalClosedStrip' hL (show z ∈ verticalClosedStrip 0 L from hz)
        hF hB (a := 1) (b := 1)
        (fun w hw => (hedge w (Or.inl hw)).le) (fun w hw => (hedge w (Or.inr hw)).le)
  have hlower : ‖(F z)⁻¹‖ ≤ 1 := by
    simpa only [Pi.inv_apply, Real.one_rpow, one_mul] using
      norm_le_interp_of_mem_verticalClosedStrip' hL (show z ∈ verticalClosedStrip 0 L from hz)
        (hF.inv hF₀) hBi (a := 1) (b := 1)
        (fun w hw => by simp [norm_inv, hedge w (Or.inl hw)])
        (fun w hw => by simp [norm_inv, hedge w (Or.inr hw)])
  have hpos : 0 < ‖F z‖ :=
    norm_pos_iff.mpr (hF₀ z ((closure_strip hL).symm ▸ (show z ∈ verticalClosedStrip 0 L from hz)))
  rw [norm_inv] at hlower
  exact hupper.antisymm ((inv_le_one₀ hpos).mp hlower)

/-- Lift to a strip by exponentiation. The lifted function divided by the matching
exponential has unit modulus, hence is constant. A vertical shift then gives a collision. -/
private theorem not_injective_of_oriented_boundaries {r R : ℝ} (hr : 1 < r) (hrR : r < R)
    {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (annulus r))
    (hbound : ∀ z ∈ closure (annulus r), 1 ≤ ‖g z‖ ∧ ‖g z‖ ≤ R)
    (h₁ : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1)
    (h₂ : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ = R) :
    ¬ InjOn g (closure (annulus r)) := by
  let L := Real.log r
  let α := Real.log R / L
  let S := Complex.HadamardThreeLines.verticalStrip 0 L
  let T := Complex.HadamardThreeLines.verticalClosedStrip 0 L
  let F : ℂ → ℂ := fun z => g (Complex.exp z) / Complex.exp ((α : ℂ) * z)
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hR₀ : 0 < R := hr₀.trans hrR
  have hL : 0 < L := Real.log_pos hr
  have hα : 1 < α := (one_lt_div hL).mpr (Real.log_lt_log hr₀ hrR)
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hαL : α * L = Real.log R := div_mul_cancel₀ _ hL.ne'
  have hclosure : closure S = T := closure_strip hL
  have hE : MapsTo Complex.exp S (annulus r) := by
    intro z hz
    change 0 < z.re ∧ z.re < L at hz
    change 1 < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < r
    rw [Complex.norm_exp, ← Real.exp_zero, ← Real.exp_log hr₀, Real.exp_lt_exp, Real.exp_lt_exp]
    exact hz
  have hET : MapsTo Complex.exp T (closure (annulus r)) := by
    intro z hz
    change 0 ≤ z.re ∧ z.re ≤ L at hz
    rw [mem_closed hr, Complex.norm_exp, ← Real.exp_zero, ← Real.exp_log hr₀,
      Real.exp_le_exp, Real.exp_le_exp]
    exact hz
  have hg₀ {z : ℂ} (hz : z ∈ closure (annulus r)) : g z ≠ 0 := by
    intro heq
    have h := (hbound z hz).1
    rw [heq, norm_zero] at h
    norm_num at h
  have hden : Differentiable ℂ (fun z : ℂ => Complex.exp ((α : ℂ) * z)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul _)
  have hF : DiffContOnCl ℂ F S := by
    refine ⟨(hg.differentiableOn.comp Complex.differentiable_exp.differentiableOn hE).div
      hden.differentiableOn (fun _ _ => Complex.exp_ne_zero _), ?_⟩
    rw [hclosure]
    exact (hg.continuousOn.comp Complex.continuous_exp.continuousOn hET).div
      hden.continuous.continuousOn (fun _ _ => Complex.exp_ne_zero _)
  have hF₀ : ∀ z ∈ closure S, F z ≠ 0 := by
    rw [hclosure]
    exact fun z hz => div_ne_zero (hg₀ (hET hz)) (Complex.exp_ne_zero _)
  have hdenNorm (z : ℂ) : ‖Complex.exp ((α : ℂ) * z)‖ = Real.exp (α * z.re) := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp
  have hB : ∀ z : ℂ, z.re ∈ Icc 0 L → ‖F z‖ ≤ R ∧ ‖(F z)⁻¹‖ ≤ R := by
    intro z hz
    have h := hbound (Complex.exp z) (hET hz)
    have hlow : 1 ≤ Real.exp (α * z.re) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonneg hα₀.le hz.1
    have hupper : Real.exp (α * z.re) ≤ R := by
      rw [← Real.exp_log hR₀, Real.exp_le_exp, ← hαL]
      exact mul_le_mul_of_nonneg_left hz.2 hα₀.le
    constructor
    · change ‖g (Complex.exp z) / Complex.exp ((α : ℂ) * z)‖ ≤ R
      rw [norm_div, hdenNorm]
      exact (div_le_self (norm_nonneg _) hlow).trans h.2
    · change ‖(g (Complex.exp z) / Complex.exp ((α : ℂ) * z))⁻¹‖ ≤ R
      rw [inv_div, norm_div, hdenNorm]
      exact (div_le_self (Real.exp_pos _).le h.1).trans hupper
  have hboundary : ∀ z : ℂ, z.re = 0 ∨ z.re = L → ‖F z‖ = 1 := by
    intro z hz
    change ‖g (Complex.exp z) / Complex.exp ((α : ℂ) * z)‖ = 1
    rw [norm_div, hdenNorm]
    rcases hz with hz | hz
    · rw [h₁ _ (by rw [Complex.norm_exp, hz, Real.exp_zero]), hz, mul_zero, Real.exp_zero, div_self one_ne_zero]
    · rw [h₂ _ (by rw [Complex.norm_exp, hz, Real.exp_log hr₀]), hz, hαL, Real.exp_log hR₀,
        div_self hR₀.ne']
  have hnorm := unit_modulus_on_strip hL hF hF₀ hB hboundary
  let a : ℂ := ((L / 2 : ℝ) : ℂ)
  let t := 2 * Real.pi / α
  let d : ℂ := (t : ℂ) * Complex.I
  have ha : a ∈ S := by
    change 0 < a.re ∧ a.re < L
    simp only [a, Complex.ofReal_re]
    constructor <;> linarith
  have hdre : d.re = 0 := by simp [d, Complex.mul_re]
  have had : a + d ∈ S := by
    change 0 < (a + d).re ∧ (a + d).re < L
    have ha' : 0 < a.re ∧ a.re < L := ha
    simpa only [Complex.add_re, hdre, add_zero] using ha'
  have hpre : IsPreconnected S :=
    ((convex_Ioo (𝕜 := ℝ) 0 L).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hopen : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    hpre hopen hF.differentiableOn ha (show IsMaxOn (norm ∘ F) S a from fun z hz =>
      (hnorm z (Ioo_subset_Icc_self hz)).le.trans (hnorm a (Ioo_subset_Icc_self ha)).ge)
  have hαt : α * t = 2 * Real.pi := by
    dsimp [t]
    field_simp
  have hαd : (α : ℂ) * d = 2 * (Real.pi : ℂ) * Complex.I := by
    change (α : ℂ) * ((t : ℂ) * Complex.I) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, hαt, Complex.ofReal_mul]
    norm_num
  have hperiod : Complex.exp ((α : ℂ) * (a + d)) = Complex.exp ((α : ℂ) * a) := by
    rw [mul_add, Complex.exp_add, hαd, Complex.exp_two_pi_mul_I, mul_one]
  have heq : g (Complex.exp (a + d)) / Complex.exp ((α : ℂ) * (a + d)) =
      g (Complex.exp a) / Complex.exp ((α : ℂ) * a) := hconst had
  rw [hperiod] at heq
  have heq' := congrArg (fun u : ℂ => u * Complex.exp ((α : ℂ) * a)) heq
  simp only [div_mul_cancel₀ _ (Complex.exp_ne_zero _)] at heq'
  intro hinj
  have hexp := hinj (subset_closure (hE had)) (subset_closure (hE ha)) heq'
  have hmul : Complex.exp a * Complex.exp d = Complex.exp a * 1 := by
    rw [← Complex.exp_add, hexp, mul_one]
  have hexp1 := mul_left_cancel₀ (Complex.exp_ne_zero a) hmul
  have htim : d.im = t := by simp [d, Complex.mul_im]
  have ht₀ : 0 < t := div_pos (by positivity) hα₀
  have ht₂ : t < 2 * Real.pi := by
    dsimp [t]
    exact div_lt_self (by positivity) hα
  have hdim : 0 ≤ d.im := htim.symm ▸ ht₀.le
  obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg hdim).mp hexp1
  have hnt : t = (n : ℝ) * (2 * Real.pi) := by
    simpa [htim, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  cases n with
  | zero => simp at hnt; linarith
  | succ n =>
    have hn' : (1 : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hle := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 2 * Real.pi by positivity)
    linarith

private theorem no_isomorphism {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    ¬ Nonempty (AnnulusAlg r ≃ₐ[ℂ] AnnulusAlg R) := by
  rintro ⟨e⟩
  have hR : 1 < R := hr.trans hrR
  have hR₀ := zero_lt_one.trans hR
  let g := induced e.symm
  have hg := induced_regular hr e.symm
  have hinj := induced_injective hr hR e.symm
  have hnorm : ∀ z ∈ closure (annulus r), 1 ≤ ‖g z‖ ∧ ‖g z‖ ≤ R :=
    fun z hz => (mem_closed hR).mp (induced_maps_closed e.symm hz)
  have hne : ∀ z ∈ closure (annulus r), g z ≠ 0 := by
    intro z hz heq
    have h := (hnorm z hz).1
    rw [heq, norm_zero] at h
    norm_num at h
  rcases boundary_orientation hr hR e.symm with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact not_injective_of_oriented_boundaries hr hrR hg hnorm hi ho hinj
  · let k : ℂ → ℂ := fun z => (R : ℂ) / g z
    have hk : DiffContOnCl ℂ k (annulus r) :=
      ⟨(differentiableOn_const (c := (R : ℂ))).div hg.differentiableOn
        (fun z hz => hne z (subset_closure hz)),
        (continuousOn_const (c := (R : ℂ))).div hg.continuousOn hne⟩
    have hknorm (z : ℂ) : ‖k z‖ = R / ‖g z‖ := by
      simp [k, abs_of_pos hR₀]
    have hkb : ∀ z ∈ closure (annulus r), 1 ≤ ‖k z‖ ∧ ‖k z‖ ≤ R := by
      intro z hz
      have h := hnorm z hz
      rw [hknorm]
      exact ⟨(one_le_div (zero_lt_one.trans_le h.1)).mpr h.2, div_le_self hR₀.le h.1⟩
    have hk₁ : ∀ z : ℂ, ‖z‖ = 1 → ‖k z‖ = 1 := by
      intro z hz
      rw [hknorm, show ‖g z‖ = R from hi z hz, div_self hR₀.ne']
    have hk₂ : ∀ z : ℂ, ‖z‖ = r → ‖k z‖ = R := by
      intro z hz
      rw [hknorm, show ‖g z‖ = 1 from ho z hz, div_one]
    apply not_injective_of_oriented_boundaries hr hrR hk hkb hk₁ hk₂
    intro x hx y hy heq
    apply hinj hx hy
    change (R : ℂ) / g x = (R : ℂ) / g y at heq
    have hcross := (div_eq_div_iff (hne x hx) (hne y hy)).mp heq
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀.ne') hcross).symm

end OMA.S_mo_395311

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395311.main) := by
  intro h
  exact OMA.S_mo_395311.no_isomorphism (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 4) (h 2 4 (by norm_num) (by norm_num))
