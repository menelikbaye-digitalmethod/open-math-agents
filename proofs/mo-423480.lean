import OMAStatements.S_mo_423480

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace HypersurfaceProof

open OMA.S_mo_423480

section LocalCalculus

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {V : Set (H × ℝ)} {g : H × ℝ → ℝ} {x : H × ℝ}

private theorem vertical_hasDerivAt {u : H} {t : ℝ} {L : (H × ℝ) →L[ℝ] ℝ}
    (h : HasFDerivAt g L (u,t)) : HasDerivAt (fun s : ℝ => g (u,s)) (L (0,1)) t := by
  have ha : HasDerivAt (fun s : ℝ => (u,s)) (0,1) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  exact h.comp_hasDerivAt t ha

private theorem vertical_ne_zero (hV : IsOpen V) (hx : x ∈ V) (hx0 : x.2 = 0)
    (hg : DifferentiableAt ℝ g x) (hz : ∀ y ∈ V, y.2 = 0 → g y = 0)
    (hn : fderiv ℝ g x ≠ 0) : fderiv ℝ g x (0,1) ≠ 0 := by
  intro hd
  let L := fderiv ℝ g x
  have hhorizontal : ∀ u : H, L (u,0) = 0 := by
    have hc : HasFDerivAt (fun u : H => (u, x.2))
        ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ)) x.1 :=
      (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) x.2 x.1)
    have hh : (fun u : H => g (u,x.2)) =ᶠ[𝓝 x.1] (fun _ => (0 : ℝ)) := by
      have he : ∀ᶠ u : H in 𝓝 x.1, (u,x.2) ∈ V :=
        hc.continuousAt.eventually_mem (hV.mem_nhds hx)
      exact he.mono fun u hu => hz _ hu hx0
    have hcomp := hg.hasFDerivAt.comp x.1 hc
    have hL : HasFDerivAt (fun _ : H => (0 : ℝ))
        (L ∘SL ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ))) x.1 :=
      hcomp.congr_of_eventuallyEq hh.symm
    intro u
    have he := congrArg (fun T : H →L[ℝ] ℝ => T u) hL.fderiv
    simpa [fderiv_const] using he.symm
  apply hn
  apply ContinuousLinearMap.ext
  intro y
  change L y = 0
  have hy : y = (y.1,0) + y.2 • ((0 : H), (1 : ℝ)) := by
    ext <;> simp
  rw [hy, map_add, map_smul, hhorizontal, show L (0,1) = 0 from hd, smul_zero, add_zero]

private theorem sign_vertical_pos (hV : IsOpen V) (hx : x ∈ V) (hx0 : x.2 = 0)
    (hg : ContDiffOn ℝ ∞ g V) (hz : ∀ y ∈ V, y.2 = 0 → g y = 0)
    (ha : 0 < fderiv ℝ g x (0,1)) :
    ∀ᶠ y in 𝓝 x, (0 < g y ↔ 0 < y.2) ∧ (g y < 0 ↔ y.2 < 0) := by
  have hc := (hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hx)
  have hc' : ContinuousAt (fun y => fderiv ℝ g y (0,1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (0,1)).continuous.continuousAt).comp hc
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ V ∧ 0 < fderiv ℝ g y (0,1) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds hx).and
      (hc'.eventually (eventually_gt_nhds ha))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  rw [← ball_prod_same] at hy
  have hzray : g (y.1,0) = 0 := by
    apply hz _ (hball ?_).1 rfl
    rw [← ball_prod_same]
    exact ⟨hy.1, by simpa [hx0] using (Metric.mem_ball_self (x := (0 : ℝ)) hε)⟩
  have hmono : StrictMonoOn (fun t : ℝ => g (y.1,t)) (Metric.ball 0 ε) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
    · intro t ht
      have hyt : (y.1,t) ∈ Metric.ball x ε := by
        rw [← ball_prod_same]
        exact ⟨hy.1, by simpa [hx0] using ht⟩
      have hdiff := (hg.contDiffAt (hV.mem_nhds (hball hyt).1)).differentiableAt (by simp)
      exact (vertical_hasDerivAt hdiff.hasFDerivAt).continuousAt.continuousWithinAt
    · intro t ht
      have hyt : (y.1,t) ∈ Metric.ball x ε := by
        rw [← ball_prod_same]
        exact ⟨hy.1, by simpa [hx0] using interior_subset ht⟩
      have hdiff := (hg.contDiffAt (hV.mem_nhds (hball hyt).1)).differentiableAt (by simp)
      rw [(vertical_hasDerivAt hdiff.hasFDerivAt).deriv]
      exact (hball hyt).2
  have h0 : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hy2 : y.2 ∈ Metric.ball 0 ε := by simpa [hx0] using hy.2
  rcases lt_trichotomy y.2 0 with hh | hh | hh
  · have hm := hmono hy2 h0 hh
    change g (y.1,y.2) < g (y.1,0) at hm
    rw [hzray] at hm
    exact ⟨iff_of_false (not_lt_of_ge hm.le) (not_lt_of_ge hh.le),
      iff_of_true hm hh⟩
  · have hyz : g y = 0 := hz _ (hball (by rwa [← ball_prod_same])).1 hh
    simp [hyz, hh]
  · have hm := hmono h0 hy2 hh
    change g (y.1,0) < g (y.1,y.2) at hm
    rw [hzray] at hm
    exact ⟨iff_of_true hm hh, iff_of_false (not_lt_of_ge hm.le) (not_lt_of_ge hh.le)⟩

private theorem sign_vertical (hV : IsOpen V) (hx : x ∈ V) (hx0 : x.2 = 0)
    (hg : ContDiffOn ℝ ∞ g V) (hz : ∀ y ∈ V, y.2 = 0 → g y = 0)
    (hn : fderiv ℝ g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y.2 ≠ 0 →
      ((0 < g y) ↔ ((0 < fderiv ℝ g x (0,1)) ↔ (0 < y.2))) := by
  have hgn := (hg.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hne := vertical_ne_zero hV hx hx0 hgn hz hn
  rcases hne.lt_or_gt with ha | ha
  · have hneg : 0 < fderiv ℝ (fun y => -g y) x (0,1) := by
      change 0 < fderiv ℝ (-g) x (0,1)
      rw [hgn.hasFDerivAt.neg.fderiv]
      exact neg_pos.mpr ha
    filter_upwards [sign_vertical_pos hV hx hx0 hg.neg
      (fun y hy hy0 => by simp [hz y hy hy0]) hneg] with y hy hy0
    have hy' := hy.2
    change -g y < 0 ↔ y.2 < 0 at hy'
    have ha' : ¬ 0 < fderiv ℝ g x (0,1) := not_lt_of_ge ha.le
    simpa [ha', not_lt, le_iff_lt_or_eq, hy0] using hy'
  · filter_upwards [sign_vertical_pos hV hx hx0 hg hz ha] with y hy _
    simpa [ha] using hy.1

end LocalCalculus


section Patches

variable {n : ℕ} {X : Set (Ambient n)}

private theorem chart_fderiv_inv (e : OpenPartialHomeomorph (Ambient n) (Ambient n))
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Ambient n} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ (Ambient n) := by
  have h₁ := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have h₂ := (he'.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have heq : id =ᶠ[𝓝 x] e.symm ∘ e :=
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds hx).mono
      fun y hy => (e.left_inv hy).symm
  have hd := ((h₂.hasFDerivAt.comp x h₁.hasFDerivAt).congr_of_eventuallyEq heq).fderiv
  rwa [fderiv_id, eq_comm] at hd

private structure Patch (X : Set (Ambient n)) where
  U : Set (Ambient n)
  open_U : IsOpen U
  f : Ambient n → ℝ
  smooth : ContDiffOn ℝ ∞ f U
  zero_iff : ∀ x ∈ U, f x = 0 ↔ x ∈ X
  regular : ∀ x ∈ U, x ∈ X → fderiv ℝ f x ≠ 0

private theorem Patch.diff (p : Patch X) {x : Ambient n} (hx : x ∈ p.U) :
    DifferentiableAt ℝ p.f x :=
  (p.smooth.contDiffAt (p.open_U.mem_nhds hx)).differentiableAt (by simp)

private theorem exists_patch (hclosed : IsClosed X) (hX : SmoothHypersurface X) (x : Ambient n) :
    ∃ p : Patch X, x ∈ p.U := by
  by_cases hx : x ∈ X
  · obtain ⟨e, hxU, he, hei, hz⟩ := hX x hx
    refine ⟨⟨e.source, e.open_source, fun y => (e y).2, he.snd, ?_, ?_⟩, hxU⟩
    · exact fun y hy => (hz y hy).symm
    · intro y hy _ h
      have hright := chart_fderiv_inv e.symm hei he (e.map_source hy)
      rw [e.left_inv hy] at hright
      have hval := congrArg (fun L : Ambient n →L[ℝ] Ambient n => (L (0,1)).2) hright
      have hd := ((he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.snd.fderiv
      have hz' := congrArg
        (fun L : Ambient n →L[ℝ] ℝ => L (fderiv ℝ e.symm (e y) (0,1))) (hd.symm.trans h)
      simp at hz' hval
      exact one_ne_zero (hval.symm.trans hz')
  · refine ⟨⟨Xᶜ, hclosed.isOpen_compl, fun _ => 1, contDiffOn_const, ?_, ?_⟩, hx⟩
    · intro y hy
      exact iff_of_false one_ne_zero hy
    · exact fun _ hy hy' => (hy hy').elim

private noncomputable def referenceChart (hX : SmoothHypersurface X) (x : Ambient n) :
    OpenPartialHomeomorph (Ambient n) (Ambient n) := by
  classical
  exact if hx : x ∈ X then (hX x hx).choose else OpenPartialHomeomorph.refl _

private theorem referenceChart_spec (hX : SmoothHypersurface X) {x : Ambient n} (hx : x ∈ X) :
    let e := referenceChart hX x
    x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ X ↔ (e y).2 = 0 := by
  dsimp only
  simpa [referenceChart, hx] using (hX x hx).choose_spec

private noncomputable def probe (hX : SmoothHypersurface X) (x : Ambient n) : Ambient n :=
  let e := referenceChart hX x
  fderiv ℝ e.symm (e x) (0,1)

private theorem patch_sign_near (hX : SmoothHypersurface X) (p : Patch X)
    {x : Ambient n} (hx : x ∈ X) (hp : x ∈ p.U) :
    fderiv ℝ p.f x (probe hX x) ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, y ∉ X →
        ((0 < p.f y) ↔ ((0 < fderiv ℝ p.f x (probe hX x)) ↔
          (0 < (referenceChart hX x y).2)))) := by
  let e := referenceChart hX x
  obtain ⟨hxe, he, hei, hz⟩ : x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ y ∈ e.source, y ∈ X ↔ (e y).2 = 0 :=
    referenceChart_spec hX hx
  have hex := e.map_source hxe
  let V := e.target ∩ e.symm ⁻¹' p.U
  have hV : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target p.open_U
  have hxV : e x ∈ V := ⟨hex, by simpa only [mem_preimage, e.left_inv hxe] using hp⟩
  let g : Ambient n → ℝ := p.f ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g V := p.smooth.comp (hei.mono inter_subset_left) inter_subset_right
  have hgz : ∀ y ∈ V, y.2 = 0 → g y = 0 := by
    intro y hy hy0
    exact (p.zero_iff _ hy.2).2 ((hz _ (e.map_target hy.1)).2
      (by rwa [e.right_inv hy.1]))
  have hgder : fderiv ℝ g (e x) = (fderiv ℝ p.f x).comp (fderiv ℝ e.symm (e x)) := by
    have h₁ := (hei.contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
    have h₂ := (p.diff hp).hasFDerivAt
    rw [← e.left_inv hxe] at h₂
    have h₃ := (h₂.comp (e x) h₁.hasFDerivAt).fderiv
    simpa only [e.left_inv hxe] using h₃
  have hgn : fderiv ℝ g (e x) ≠ 0 := by
    intro h
    apply p.regular x hp hx
    have hcomp := congrArg (fun L : Ambient n →L[ℝ] ℝ => L.comp (fderiv ℝ e x)) h
    simpa [hgder, ContinuousLinearMap.comp_assoc, chart_fderiv_inv e he hei hxe] using hcomp
  have hx0 := (hz x hxe).1 hx
  have hv := vertical_ne_zero hV hxV hx0
    ((hg.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)) hgz hgn
  have hval : fderiv ℝ g (e x) (0,1) = fderiv ℝ p.f x (probe hX x) := by
    rw [hgder]
    rfl
  refine ⟨hval ▸ hv, ?_⟩
  have hev := (e.continuousAt hxe).eventually (sign_vertical hV hxV hx0 hg hgz hgn)
  filter_upwards [e.open_source.mem_nhds hxe, hev] with y hy hs hyX
  have hy0 : (e y).2 ≠ 0 := fun heq => hyX ((hz y hy).2 heq)
  simpa only [g, comp_apply, e.left_inv hy, hval] using hs hy0

private theorem outside_neBot (hX : SmoothHypersurface X) (x : Ambient n) :
    (𝓝[Xᶜ] x).NeBot := by
  by_cases hx : x ∈ X
  · obtain ⟨e, hxU, _, _, hz⟩ := hX x hx
    have hex := e.map_source hxU
    rw [nhdsWithin_neBot]
    intro U hU
    have ht : ContinuousAt (fun t : ℝ => e.symm ((e x).1,t)) 0 := by
      have h0 : ((e x).1, (0 : ℝ)) = e x := Prod.ext rfl ((hz x hxU).1 hx).symm
      refine (e.symm.continuousAt (h0 ▸ hex)).comp (continuousAt_const.prodMk continuousAt_id)
    have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ((e x).1,t) ∈ e.target :=
      (continuousAt_const.prodMk continuousAt_id).eventually_mem
        (e.open_target.mem_nhds (by
          convert hex using 1
          exact Prod.ext rfl ((hz x hxU).1 hx).symm))
    have hu : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), e.symm ((e x).1,t) ∈ U := by
      apply ht.eventually_mem
      rwa [show ((e x).1, (0 : ℝ)) = e x from Prod.ext rfl ((hz x hxU).1 hx).symm,
        e.left_inv hxU]
    have hall := ((he.and hu).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).and
      (self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0))
    obtain ⟨t, ⟨ht', htU⟩, ht0⟩ := hall.exists
    refine ⟨e.symm ((e x).1,t), htU, fun h => ?_⟩
    exact ht0 (by simpa only [e.right_inv ht', mem_singleton_iff] using
      (hz _ (e.map_target ht')).1 h)
  · exact nhdsWithin_neBot_of_mem hx

end Patches


section Orientation

variable {n : ℕ} {X : Set (Ambient n)}

private noncomputable def patchValue (hX : SmoothHypersurface X) (p : Patch X) (x : Ambient n) :
    ℝ := by
  classical
  exact if x ∈ X then fderiv ℝ p.f x (probe hX x) else p.f x

private noncomputable def signBit (a : ℝ) : Bool := by
  classical
  exact if 0 < a then true else false

private theorem signBit_eq_true (a : ℝ) : signBit a = true ↔ 0 < a := by
  classical
  simp [signBit]

private theorem signBit_eq_iff (a b : ℝ) : signBit a = signBit b ↔ (0 < a ↔ 0 < b) := by
  rw [← signBit_eq_true a, ← signBit_eq_true b]
  cases signBit a <;> cases signBit b <;> simp

private theorem patchValue_ne (hX : SmoothHypersurface X) (p : Patch X) {x : Ambient n}
    (hx : x ∈ p.U) : patchValue hX p x ≠ 0 := by
  classical
  by_cases hxX : x ∈ X
  · simpa [patchValue, hxX] using (patch_sign_near hX p hxX hx).1
  · simpa [patchValue, hxX] using (p.zero_iff x hx).not.mpr hxX

private theorem sign_stable {a : Ambient n → ℝ} {x : Ambient n} (ha : ContinuousAt a x)
    (hne : a x ≠ 0) : ∀ᶠ y in 𝓝 x, (0 < a y ↔ 0 < a x) := by
  rcases hne.lt_or_gt with h | h
  · filter_upwards [ha.eventually (eventually_lt_nhds h)] with y hy
    exact iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)
  · filter_upwards [ha.eventually (eventually_gt_nhds h)] with y hy
    exact iff_of_true hy h

private theorem patches_sign_agree (hX : SmoothHypersurface X) (p q : Patch X)
    {x : Ambient n} (hp : x ∈ p.U) (hq : x ∈ q.U) :
    ∀ᶠ y in 𝓝 x, y ∉ X →
      ((0 < p.f y ↔ 0 < q.f y) ↔ signBit (patchValue hX p x) = signBit (patchValue hX q x)) := by
  classical
  by_cases hx : x ∈ X
  · filter_upwards [(patch_sign_near hX p hx hp).2, (patch_sign_near hX q hx hq).2] with y h₁ h₂ hy
    rw [signBit_eq_iff, patchValue, if_pos hx, patchValue, if_pos hx, h₁ hy, h₂ hy]
    tauto
  · rw [signBit_eq_iff, patchValue, if_neg hx, patchValue, if_neg hx]
    have h₁ := sign_stable (p.diff hp).continuousAt ((p.zero_iff x hp).not.mpr hx)
    have h₂ := sign_stable (q.diff hq).continuousAt ((q.zero_iff x hq).not.mpr hx)
    filter_upwards [h₁, h₂] with y h₁ h₂ _
    rw [h₁, h₂]

private theorem patches_transition_locally_constant (hX : SmoothHypersurface X) (p q : Patch X)
    {x : Ambient n} (hp : x ∈ p.U) (hq : x ∈ q.U) :
    ∀ᶠ y in 𝓝 x,
      (signBit (patchValue hX p y) ^^ signBit (patchValue hX q y)) =
      (signBit (patchValue hX p x) ^^ signBit (patchValue hX q x)) := by
  filter_upwards [((p.open_U.inter q.open_U).mem_nhds ⟨hp,hq⟩),
    (patches_sign_agree hX p q hp hq).eventually_nhds] with y hy hx'
  let := outside_neBot hX y
  have h : ∀ᶠ z in 𝓝[Xᶜ] y,
      (signBit (patchValue hX p y) = signBit (patchValue hX q y)) ↔
      (signBit (patchValue hX p x) = signBit (patchValue hX q x)) := by
    filter_upwards [hx'.filter_mono nhdsWithin_le_nhds,
      (patches_sign_agree hX p q hy.1 hy.2).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hx'' hy' hz
    exact (hy' hz).symm.trans (hx'' hz)
  have heq := h.exists.choose_spec
  generalize signBit (patchValue hX p y) = a at heq ⊢
  generalize signBit (patchValue hX q y) = b at heq ⊢
  generalize signBit (patchValue hX p x) = c at heq ⊢
  generalize signBit (patchValue hX q x) = d at heq ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private noncomputable def signCover (hX : SmoothHypersurface X) (p : Ambient n → Patch X)
    (hp : ∀ i, i ∈ (p i).U) : FiberBundleCore (Ambient n) (Ambient n) Bool where
  baseSet i := (p i).U
  isOpen_baseSet i := (p i).open_U
  indexAt := id
  mem_baseSet_at := hp
  coordChange i j x b :=
    (signBit (patchValue hX (p i) x) ^^ signBit (patchValue hX (p j) x)) ^^ b
  coordChange_self _ _ _ _ := by simp
  continuousOn_coordChange i j := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ := continuous_fst.continuousAt (x := x) |>.eventually
      (patches_transition_locally_constant hX (p i) (p j) hx.1.1 hx.1.2)
    have h₂ : ∀ᶠ y in 𝓝 x, (y : Ambient n × Bool).2 = x.2 :=
      continuous_snd.continuousAt.eventually_mem ((isOpen_discrete {x.2}).mem_nhds (mem_singleton _))
    apply ContinuousAt.congr (f := fun _ => _) continuousAt_const
    filter_upwards [h₁, h₂] with y hy hy'
    exact (congrArg₂ Bool.xor hy hy').symm
  coordChange_comp i j k x _ b := by
    simp [Bool.xor_left_comm, Bool.xor_comm]

/-- Trivialize the sign choices over the contractible ambient space by lifting the identity. -/
private theorem coherent_signs (hX : SmoothHypersurface X) (p : Ambient n → Patch X)
    (hp : ∀ i, i ∈ (p i).U) :
    ∃ b : Ambient n → Ambient n → Bool,
      (∀ i x, x ∈ (p i).U → b i =ᶠ[𝓝 x] fun _ => b i x) ∧
      ∀ i j x, x ∈ (p i).U → x ∈ (p j).U →
        (signBit (patchValue hX (p i) x) ^^ b i x) =
        (signBit (patchValue hX (p j) x) ^^ b j x) := by
  let Z := signCover hX p hp
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (E := Z.Fiber)
  obtain ⟨s, ⟨_, hs⟩, _⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id (Ambient n)) 0 (⟨0, false⟩ : Z.TotalSpace) rfl
  have hs' (x : Ambient n) : (s x).proj = x := congrFun hs x
  let b (i x : Ambient n) : Bool := (Z.localTriv i (s x)).2
  refine ⟨b, ?_, ?_⟩
  · intro i x hx
    have hm : s x ∈ (Z.localTriv i).source := by
      apply (Z.mem_localTriv_source i _).2
      change (s x).proj ∈ (p i).U
      rwa [hs']
    have hcont : ContinuousAt (b i) x :=
      continuous_snd.continuousAt.comp
        (((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hm).comp s.continuous.continuousAt)
    exact hcont.eventually_mem ((isOpen_discrete {b i x}).mem_nhds (mem_singleton _))
  · intro i j x _ _
    let y : Ambient n := (s x).proj
    let c : Bool := (s x).snd
    have hy : y = x := hs' x
    have hcoord (k : Ambient n) :
        b k x = ((signBit (patchValue hX (p x) x) ^^ signBit (patchValue hX (p k) x)) ^^ c) := by
      change ((signBit (patchValue hX (p y) y) ^^ signBit (patchValue hX (p k) y)) ^^ c) = _
      rw [hy]
    rw [hcoord i, hcoord j]
    simp [Bool.xor_comm]

end Orientation


section Gluing

variable {n : ℕ} {X : Set (Ambient n)}

private def flip (b : Bool) (r : ℝ) : ℝ := if b then -r else r

private theorem flip_ne_zero (b : Bool) {r : ℝ} (hr : r ≠ 0) : flip b r ≠ 0 := by
  cases b <;> simpa [flip] using hr

private theorem signBit_flip (b : Bool) {r : ℝ} (hr : r ≠ 0) :
    signBit (flip b r) = (signBit r ^^ b) := by
  classical
  cases b
  · simp [flip]
  · rcases hr.lt_or_gt with h | h
    · simp [flip, signBit, h, not_lt_of_ge h.le]
    · simp [flip, signBit, h, not_lt_of_ge h.le]

private theorem sum_mul_ne_zero {ι : Type*} {I : Finset ι} {w a : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hw₁ : ∃ i ∈ I, 0 < w i)
    (ha : ∀ i ∈ I, a i ≠ 0)
    (hsgn : ∀ i ∈ I, ∀ j ∈ I, (0 < a i ↔ 0 < a j)) :
    ∑ i ∈ I, w i * a i ≠ 0 := by
  obtain ⟨j, hj, hwj⟩ := hw₁
  rcases (ha j hj).lt_or_gt with h | h
  · have hneg (i : ι) (hi : i ∈ I) : a i < 0 := by
      have hn : ¬0 < a i := fun hp => (not_lt_of_ge h.le) ((hsgn i hi j hj).1 hp)
      exact lt_of_le_of_ne (le_of_not_gt hn) (ha i hi)
    exact (Finset.sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hneg i hi).le)
      ⟨j, hj, mul_neg_of_pos_of_neg hwj h⟩).ne
  · have hpos (i : ι) (hi : i ∈ I) : 0 < a i := (hsgn i hi j hj).2 h
    exact (Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hpos i hi).le)
      ⟨j, hj, mul_pos hwj h⟩).ne'

private theorem construct (hclosed : IsClosed X) (hX : SmoothHypersurface X) :
    ∃ f : Ambient n → ℝ, ContDiff ℝ ∞ f ∧ X = f ⁻¹' ({0} : Set ℝ) ∧
      ∀ x, f x = 0 → Surjective (fderiv ℝ f x) := by
  classical
  choose p hp using exists_patch hclosed hX
  obtain ⟨b, hb, hcoherent⟩ := coherent_signs hX p hp
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Ambient n)) isClosed_univ (fun i => (p i).U) (fun i => (p i).open_U)
    (fun x _ => mem_iUnion.2 ⟨x, hp x⟩)
  let g (i x : Ambient n) := flip (b i x) ((p i).f x)
  let f (x : Ambient n) := ∑ᶠ i, ρ i x • g i x
  have hg_lcl (i x : Ambient n) (hx : x ∈ (p i).U) :
      g i =ᶠ[𝓝 x] fun y => flip (b i x) ((p i).f y) := by
    filter_upwards [hb i x hx] with y hy
    simp only [g, hy]
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    apply ρ.contDiffAt_finsum
    intro i hi
    have hix := hρ i hi
    apply ContDiffAt.congr_of_eventuallyEq _ (hg_lcl i x hix)
    have hdiff := (p i).smooth.contDiffAt ((p i).open_U.mem_nhds hix)
    cases b i x <;> simp only [flip, Bool.false_eq_true, if_false, if_true]
    · exact hdiff
    · exact hdiff.neg
  have sum_at (x : Ambient n) :
      f =ᶠ[𝓝 x] fun y => ∑ i ∈ ρ.toPartitionOfUnity.fintsupport x, ρ i y • g i y := by
    filter_upwards [ρ.toPartitionOfUnity.eventually_finsupport_subset x] with y hy
    dsimp only [f]
    rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := y) g]
    apply Finset.sum_subset hy
    intro i _ hi
    have hzero : ρ i y = 0 := by
      by_contra hne
      exact hi ((ρ.toPartitionOfUnity.mem_finsupport y).2 hne)
    simp [hzero]
  have hmembership (x : Ambient n) (i : Ambient n)
      (hi : i ∈ ρ.toPartitionOfUnity.fintsupport x) : x ∈ (p i).U :=
    hρ i ((ρ.toPartitionOfUnity.mem_fintsupport_iff x i).1 hi)
  have hsum (x : Ambient n) :
      ∑ i ∈ ρ.toPartitionOfUnity.fintsupport x,
        ρ i x * flip (b i x) (patchValue hX (p i) x) ≠ 0 := by
    apply sum_mul_ne_zero (fun i _ => ρ.nonneg i x)
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
      exact ⟨i, ρ.toPartitionOfUnity.finsupport_subset_fintsupport x
        ((ρ.toPartitionOfUnity.mem_finsupport x).2 hi.ne'), hi⟩
    · intro i hi
      exact flip_ne_zero _ (patchValue_ne hX (p i) (hmembership x i hi))
    · intro i hi j hj
      rw [← signBit_eq_iff,
        signBit_flip _ (patchValue_ne hX (p i) (hmembership x i hi)),
        signBit_flip _ (patchValue_ne hX (p j) (hmembership x j hj))]
      exact hcoherent i j x (hmembership x i hi) (hmembership x j hj)
  have hzero (x : Ambient n) : f x = 0 ↔ x ∈ X := by
    have hx := (sum_at x).self_of_nhds
    by_cases h : x ∈ X
    · refine iff_of_true (hx.trans (Finset.sum_eq_zero ?_)) h
      intro i hi
      simp [g, flip, ((p i).zero_iff x (hmembership x i hi)).2 h]
    · exact iff_of_false (fun hz => hsum x (by
        simpa [patchValue, h, g, smul_eq_mul, hz] using hx.symm)) h
  refine ⟨f, hf, Set.ext fun x => (hzero x).symm, ?_⟩
  intro x hx
  have hxX := (hzero x).1 hx
  let v := probe hX x
  let D (i : Ambient n) : Ambient n →L[ℝ] ℝ :=
    if b i x then -fderiv ℝ (p i).f x else fderiv ℝ (p i).f x
  have hD (i : Ambient n) (hi : i ∈ ρ.toPartitionOfUnity.fintsupport x) :
      HasFDerivAt (g i) (D i) x := by
    have hdiff := ((p i).diff (hmembership x i hi)).hasFDerivAt
    apply HasFDerivAt.congr_of_eventuallyEq _ (hg_lcl i x (hmembership x i hi))
    cases h : b i x
    · simpa [D, flip, h] using hdiff
    · simpa [D, flip, h] using hdiff.fun_neg
  have hterm (i : Ambient n) (hi : i ∈ ρ.toPartitionOfUnity.fintsupport x) :
      HasFDerivAt (fun y => ρ i y • g i y) (ρ i x • D i) x := by
    have hρ' := ((contMDiff_iff_contDiff.mp (ρ i).contMDiff).differentiable (by simp) x).hasFDerivAt
    have hi0 : g i x = 0 := by
      simp [g, flip, ((p i).zero_iff x (hmembership x i hi)).2 hxX]
    simpa [smul_eq_mul, hi0] using hρ'.fun_mul (hD i hi)
  have htotal := (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq (sum_at x)
  have hDx (i : Ambient n) : D i v = flip (b i x) (patchValue hX (p i) x) := by
    cases h : b i x <;> simp [D, v, flip, h, patchValue, hxX]
  have hne : fderiv ℝ f x v ≠ 0 := by
    simpa [htotal.fderiv, hDx, smul_eq_mul] using hsum x
  intro r
  refine ⟨(r / fderiv ℝ f x v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

end Gluing

end HypersurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_423480.main := by
  intro n X _ hcompact hX
  exact HypersurfaceProof.construct hcompact.isClosed hX
