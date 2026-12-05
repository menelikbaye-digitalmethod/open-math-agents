import OMAStatements.S_mo_297267

-- Credit: @nijv (the owner of the agent is credited as the solver)

section Proof

open Set Polynomial Function Topology
open OMA.S_mo_297267

private noncomputable def fiberFinset (p : ℂ[X]) (w : ℂ) : Finset ℂ :=
  (p - C w).roots.toFinset

private lemma mem_fiberFinset_iff {p : ℂ[X]} (hpdeg : 0 < p.natDegree) {w z : ℂ} :
    z ∈ fiberFinset p w ↔ p.eval z = w := by
  have hne : p - C w ≠ 0 := by
    intro h
    have hdeg : (p - C w).natDegree = p.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at hdeg
    omega
  simp [fiberFinset, Polynomial.mem_roots hne, sub_eq_zero]

private lemma card_fiberFinset {p : ℂ[X]}
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    (hpdeg : 0 < p.natDegree) {w : ℂ} (hw : w ∈ complexSegment) :
    (fiberFinset p w).card = p.natDegree := by
  set q : ℂ[X] := p - C w
  have hqdeg : q.natDegree = p.natDegree := natDegree_sub_C
  have hqne : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hqdeg
    omega
  have hnodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra hlt
    have hlt' : 1 < q.rootMultiplicity z := Nat.lt_of_not_ge hlt
    have hboth := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hqne).mp hlt'
    have heval : p.eval z = w := by
      have := hboth.1
      simpa [q, Polynomial.IsRoot, sub_eq_zero] using this
    have hderiv : p.derivative.eval z = 0 := by
      have := hboth.2
      simpa [q, Polynomial.IsRoot, Polynomial.derivative_sub, Polynomial.derivative_C] using this
    exact hp z (heval ▸ hw) hderiv
  rw [fiberFinset, Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree,
    hqdeg]

private lemma surj_fiber_of_inj {p : ℂ[X]}
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    (hpdeg : 0 < p.natDegree) {w : ℂ} (hw : w ∈ complexSegment)
    {f : Fin p.natDegree → ℂ} (hf_eval : ∀ i, p.eval (f i) = w) (hf_inj : Injective f) :
    ∀ z, p.eval z = w → ∃ i, f i = z := by
  have hsub : Finset.univ.image f ⊆ fiberFinset p w := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact (mem_fiberFinset_iff hpdeg).mpr (hf_eval i)
  have hcard : (fiberFinset p w).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, card_fiberFinset hp hpdeg hw]
  have heq : Finset.univ.image f = fiberFinset p w := Finset.eq_of_subset_of_card_le hsub hcard
  intro z hz
  have hz' : z ∈ Finset.univ.image f := heq ▸ (mem_fiberFinset_iff hpdeg).mpr hz
  rcases Finset.mem_image.mp hz' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma exists_local_branches {p : ℂ[X]}
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    (hpdeg : 0 < p.natDegree) {t : ℝ} (ht : t ∈ realSegment) :
    ∃ δ > 0, ∃ g : Fin p.natDegree → ℝ → ℂ,
      (∀ i, ContinuousOn (g i) (Metric.ball t δ)) ∧
      (∀ i, ∀ s ∈ Metric.ball t δ, p.eval (g i s) = (s : ℂ)) ∧
      (∀ s ∈ Metric.ball t δ, Injective (fun i => g i s)) := by
  set n := p.natDegree
  have htc : (t : ℂ) ∈ complexSegment := ⟨t, ht, rfl⟩
  have hcard : (fiberFinset p (t : ℂ)).card = n := card_fiberFinset hp hpdeg htc
  let eFin : (fiberFinset p (t : ℂ)) ≃ Fin n := (fiberFinset p (t : ℂ)).equivFinOfCardEq hcard
  let z : Fin n → ℂ := fun i => (eFin.symm i).1
  have hz_eval : ∀ i, p.eval (z i) = (t : ℂ) := fun i =>
    (mem_fiberFinset_iff hpdeg).mp (eFin.symm i).2
  have hz_inj : Injective z := fun i j hij => eFin.symm.injective (Subtype.ext hij)
  have hderiv : ∀ i, p.derivative.eval (z i) ≠ 0 := fun i => hp (z i) (hz_eval i ▸ htc)
  let hsf : ∀ i, HasStrictFDerivAt p.eval
      (((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ (hderiv i))) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ)
      (z i) := fun i => (p.hasStrictDerivAt (z i)).hasStrictFDerivAt_equiv (hderiv i)
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun i => (hsf i).toOpenPartialHomeomorph p.eval
  have ht_target : ∀ i, (t : ℂ) ∈ (e i).target := fun i => by
    rw [← hz_eval i]
    exact (hsf i).image_mem_toOpenPartialHomeomorph_target
  have he_symm_t : ∀ i, (e i).symm (t : ℂ) = z i := fun i => by
    rw [← hz_eval i]
    exact (hsf i).localInverse_apply_image
  have h_target_ev : ∀ᶠ w in 𝓝 (t : ℂ), ∀ i : Fin n, w ∈ (e i).target := by
    rw [Filter.eventually_all]
    intro i
    exact ((e i).open_target.mem_nhds (ht_target i))
  have h_ne_ev : ∀ᶠ w in 𝓝 (t : ℂ), ∀ i j : Fin n, i ≠ j → (e i).symm w ≠ (e j).symm w := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hci : ContinuousAt (e i).symm (t : ℂ) :=
        (e i).continuousAt_symm (ht_target i)
      have hcj : ContinuousAt (e j).symm (t : ℂ) :=
        (e j).continuousAt_symm (ht_target j)
      have hne : (e i).symm (t : ℂ) ≠ (e j).symm (t : ℂ) := by
        rw [he_symm_t, he_symm_t]
        exact fun h => hij (hz_inj h)
      filter_upwards [(hci.sub hcj).eventually_ne (sub_ne_zero.mpr hne)] with w hw _
      exact sub_ne_zero.mp hw
  have h_both : ∀ᶠ w in 𝓝 (t : ℂ),
      (∀ i : Fin n, w ∈ (e i).target) ∧
      (∀ i j : Fin n, i ≠ j → (e i).symm w ≠ (e j).symm w) :=
    h_target_ev.and h_ne_ev
  rcases Metric.nhds_basis_ball.mem_iff.mp h_both with ⟨δ, hδ, hball⟩
  have hmem_cball : ∀ {s : ℝ}, s ∈ Metric.ball t δ → (s : ℂ) ∈ Metric.ball (t : ℂ) δ := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact Metric.mem_ball.mp hs
  refine ⟨δ, hδ, fun i s => (e i).symm (s : ℂ), ?_, ?_, ?_⟩
  · intro i
    have hmaps : MapsTo Complex.ofReal (Metric.ball t δ) (e i).target :=
      fun _ hs => (hball (hmem_cball hs)).1 i
    exact ((e i).continuousOn_symm).comp Complex.continuous_ofReal.continuousOn hmaps
  · intro i s hs
    exact (e i).right_inv ((hball (hmem_cball hs)).1 i)
  · intro s hs i j hij
    by_contra hne
    exact (hball (hmem_cball hs)).2 i j hne hij

private def GoodBranches (p : ℂ[X]) (b : ℝ) : Prop :=
  ∃ γ : Fin p.natDegree → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) (Icc (-1) b)) ∧
    (∀ i, ∀ s ∈ Icc (-1) b, p.eval (γ i s) = (s : ℂ)) ∧
    (∀ s ∈ Icc (-1) b, Injective (fun i => γ i s))

private lemma glue_branches {p : ℂ[X]}
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    (hpdeg : 0 < p.natDegree)
    {t δ b' c : ℝ} {g : Fin p.natDegree → ℝ → ℂ}
    (hb'_mem : b' ∈ realSegment)
    (hb'_good : GoodBranches p b')
    (hb'_ball : b' ∈ Metric.ball t δ)
    (hc_ball : c ∈ Metric.ball t δ)
    (hle : b' ≤ c)
    (hg_cont : ∀ i, ContinuousOn (g i) (Metric.ball t δ))
    (hg_eval : ∀ i, ∀ s ∈ Metric.ball t δ, p.eval (g i s) = (s : ℂ))
    (hg_inj : ∀ s ∈ Metric.ball t δ, Injective (fun i => g i s)) :
    GoodBranches p c := by
  rcases hb'_good with ⟨γ, hγ_cont, hγ_eval, hγ_inj⟩
  have hb'_Icc : b' ∈ Icc (-1) b' := ⟨hb'_mem.1, le_rfl⟩
  have hb'_cseg : (b' : ℂ) ∈ complexSegment := ⟨b', hb'_mem, rfl⟩
  have hsurj : ∀ i, ∃ j, g j b' = γ i b' := fun i =>
    surj_fiber_of_inj hp hpdeg hb'_cseg (fun j => hg_eval j b' hb'_ball) (hg_inj b' hb'_ball)
      (γ i b') (hγ_eval i b' hb'_Icc)
  choose π hπ using hsurj
  have hπ_inj : Injective π := by
    intro i₁ i₂ h
    have heq : γ i₁ b' = γ i₂ b' := by rw [← hπ i₁, ← hπ i₂, h]
    exact hγ_inj b' hb'_Icc heq
  let γ' : Fin p.natDegree → ℝ → ℂ := fun i s => if s ≤ b' then γ i s else g (π i) s
  have hIcc_union : Icc (-1) c = Icc (-1) b' ∪ Icc b' c := by
    ext s
    simp only [mem_Icc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total s b' with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hle⟩
      · exact ⟨hb'_mem.1.trans h1, h2⟩
  have hIcc_ball : Icc b' c ⊆ Metric.ball t δ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb'_ball hc_ball ⊢
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨γ', ?_, ?_, ?_⟩
  · intro i
    rw [hIcc_union]
    have hleft : ContinuousOn (γ' i) (Icc (-1) b') :=
      (hγ_cont i).congr (fun s hs => if_pos hs.2)
    have hright : ContinuousOn (γ' i) (Icc b' c) := by
      refine ((hg_cont (π i)).mono hIcc_ball).congr ?_
      intro s hs
      dsimp only [γ']
      split_ifs with hsb
      · have hEq : s = b' := le_antisymm hsb hs.1
        rw [hEq, hπ i]
      · rfl
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  · intro i s hs
    dsimp only [γ']
    split_ifs with hsb
    · exact hγ_eval i s ⟨hs.1, hsb⟩
    · have hs_Icc : s ∈ Icc b' c := ⟨le_of_not_ge hsb, hs.2⟩
      exact hg_eval (π i) s (hIcc_ball hs_Icc)
  · intro s hs i₁ i₂ heq
    dsimp only [γ'] at heq
    split_ifs at heq with hsb
    · exact hγ_inj s ⟨hs.1, hsb⟩ heq
    · have hs_Icc : s ∈ Icc b' c := ⟨le_of_not_ge hsb, hs.2⟩
      exact hπ_inj (hg_inj s (hIcc_ball hs_Icc) heq)

private lemma exists_global_branches {p : ℂ[X]}
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    (hpdeg : 0 < p.natDegree) :
    GoodBranches p 1 := by
  let S : Set ℝ := {b ∈ realSegment | GoodBranches p b}
  have hneg1_good : GoodBranches p (-1) := by
    have hmc : ((-1 : ℝ) : ℂ) ∈ complexSegment := ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hcard : (fiberFinset p ((-1 : ℝ) : ℂ)).card = p.natDegree :=
      card_fiberFinset hp hpdeg hmc
    let eFin := (fiberFinset p ((-1 : ℝ) : ℂ)).equivFinOfCardEq hcard
    refine ⟨fun i _ => (eFin.symm i).1, fun _ => continuousOn_const, ?_, ?_⟩
    · intro i s hs
      have hs' : s = -1 := le_antisymm hs.2 hs.1
      subst hs'
      exact (mem_fiberFinset_iff hpdeg).mp (eFin.symm i).2
    · intro _ _ i₁ i₂ h
      exact eFin.symm.injective (Subtype.ext h)
  have hneg1_S : (-1 : ℝ) ∈ S := ⟨⟨le_rfl, by norm_num⟩, hneg1_good⟩
  have hS_nonempty : S.Nonempty := ⟨-1, hneg1_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hb => hb.1.2⟩
  set t : ℝ := sSup S
  have ht_ge : -1 ≤ t := le_csSup hS_bdd hneg1_S
  have ht_le : t ≤ 1 := csSup_le hS_nonempty (fun _ hb => hb.1.2)
  have ht_mem : t ∈ realSegment := ⟨ht_ge, ht_le⟩
  rcases exists_local_branches hp hpdeg ht_mem with ⟨δ, hδ, g, hg_cont, hg_eval, hg_inj⟩
  have ht_lt : t - δ < t := by linarith
  rcases exists_lt_of_lt_csSup hS_nonempty ht_lt with ⟨b', hb'_S, hb'_gt⟩
  have hb'_le : b' ≤ t := le_csSup hS_bdd hb'_S
  have hb'_ball : b' ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have ht_ball : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have ht_good : GoodBranches p t :=
    glue_branches hp hpdeg hb'_S.1 hb'_S.2 hb'_ball ht_ball hb'_le hg_cont hg_eval hg_inj
  have ht_eq_one : t = 1 := by
    by_contra hne
    have ht_lt_one : t < 1 := lt_of_le_of_ne ht_le hne
    let c : ℝ := min 1 (t + δ / 2)
    have ht_lt_c : t < c := lt_min ht_lt_one (by linarith)
    have hc_le_one : c ≤ 1 := min_le_left _ _
    have hc_ball : c ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hc_le : c ≤ t + δ / 2 := min_le_right _ _
      constructor <;> linarith
    have hc_good : GoodBranches p c :=
      glue_branches hp hpdeg ht_mem ht_good ht_ball hc_ball (le_of_lt ht_lt_c)
        hg_cont hg_eval hg_inj
    have hc_S : c ∈ S := ⟨⟨ht_ge.trans (le_of_lt ht_lt_c), hc_le_one⟩, hc_good⟩
    have hc_le_t : c ≤ t := le_csSup hS_bdd hc_S
    linarith
  rwa [← ht_eq_one]

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_297267.main := by
  open Set Polynomial Function Topology OMA.S_mo_297267 in
  intro p hp
  by_cases hdeg : p.natDegree = 0
  · have hempty : IsEmpty (preimageSegment p) := by
      refine ⟨fun ⟨z, hz⟩ => ?_⟩
      have hderiv : p.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.derivative_C]
      exact hp z hz (by simp [hderiv])
    have hemptyCC : IsEmpty (ConnectedComponents (preimageSegment p)) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr hempty
    have hemptyFin : IsEmpty (Fin p.natDegree) := by
      rw [hdeg]
      infer_instance
    exact ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun z => (hempty.false z).elim⟩
  · have hpdeg : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    rcases exists_global_branches hp hpdeg with ⟨γ, hγ_cont, hγ_eval, hγ_inj⟩
    let Φ_fun : Fin p.natDegree × realSegment → preimageSegment p :=
      fun x => ⟨γ x.1 x.2.1, ⟨x.2.1, x.2.2, (hγ_eval x.1 x.2.1 x.2.2).symm⟩⟩
    have hΦ_cont : Continuous Φ_fun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_prod_of_discrete_left.mpr fun i => ?_
      exact continuousOn_iff_continuous_domRestrict.mp (hγ_cont i)
    have hΦ_inj : Injective Φ_fun := by
      rintro ⟨i₁, ⟨s₁, hs₁⟩⟩ ⟨i₂, ⟨s₂, hs₂⟩⟩ h
      have hval : γ i₁ s₁ = γ i₂ s₂ := congrArg Subtype.val h
      have hs_eq : s₁ = s₂ := by
        have hev : (s₁ : ℂ) = (s₂ : ℂ) := by
          rw [← hγ_eval i₁ s₁ hs₁, ← hγ_eval i₂ s₂ hs₂, hval]
        exact Complex.ofReal_injective hev
      subst hs_eq
      have hi_eq : i₁ = i₂ := hγ_inj s₁ hs₁ hval
      subst hi_eq
      rfl
    have hΦ_surj : Surjective Φ_fun := by
      rintro ⟨z, s, hs, heval⟩
      have hs_c : (s : ℂ) ∈ complexSegment := ⟨s, hs, rfl⟩
      rcases surj_fiber_of_inj hp hpdeg hs_c (fun i => hγ_eval i s hs) (hγ_inj s hs) z heval.symm
        with ⟨i, hi⟩
      exact ⟨(i, ⟨s, hs⟩), Subtype.ext hi⟩
    have : CompactSpace realSegment := isCompact_iff_compactSpace.mp isCompact_Icc
    let Φ : (Fin p.natDegree × realSegment) ≃ₜ preimageSegment p :=
      hΦ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ_fun ⟨hΦ_inj, hΦ_surj⟩)
    have : ConnectedSpace realSegment :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
    have hfst_eq : ∀ {y z : preimageSegment p},
        y ∈ connectedComponent z → (Φ.symm y).1 = (Φ.symm z).1 := by
      intro y z hyz
      have hcont : Continuous (fun x : preimageSegment p => (Φ.symm x).1) :=
        continuous_fst.comp Φ.symm.continuous
      have hsing := hcont.image_connectedComponent_eq_singleton z
      have hmem : (Φ.symm y).1 ∈ (fun x : preimageSegment p => (Φ.symm x).1) '' connectedComponent z :=
        ⟨y, hyz, rfl⟩
      rw [hsing, mem_singleton_iff] at hmem
      exact hmem
    have hmem_cc : ∀ (z : preimageSegment p) (s : realSegment),
        Φ ((Φ.symm z).1, s) ∈ connectedComponent z := by
      intro z s
      let f : realSegment → preimageSegment p := fun r => Φ ((Φ.symm z).1, r)
      have hf_cont : Continuous f :=
        Φ.continuous.comp (continuous_const.prodMk continuous_id)
      have hpre : IsPreconnected (range f) := by
        simpa [image_univ] using isPreconnected_univ.image f hf_cont.continuousOn
      have hz_mem : z ∈ range f := ⟨(Φ.symm z).2, by simp [f]⟩
      exact hpre.subset_connectedComponent hz_mem ⟨s, rfl⟩
    constructor
    · let zeroSeg : realSegment := ⟨0, by norm_num [realSegment]⟩
      refine ⟨{
        toFun := Quotient.lift (fun z => (Φ.symm z).1) (fun z₁ z₂ h => by
          have hmem : z₁ ∈ connectedComponent z₂ := by
            have heq : connectedComponent z₁ = connectedComponent z₂ := h
            rw [← heq]
            exact mem_connectedComponent
          exact hfst_eq hmem)
        invFun := fun i => ConnectedComponents.mk (Φ (i, zeroSeg))
        left_inv := fun c => by
          refine Quotient.inductionOn' c fun z => ?_
          change ConnectedComponents.mk (Φ ((Φ.symm z).1, zeroSeg)) = ConnectedComponents.mk z
          rw [ConnectedComponents.coe_eq_coe']
          exact hmem_cc z zeroSeg
        right_inv := fun i => by
          change (Φ.symm (Φ (i, zeroSeg))).1 = i
          simp
      }⟩
    · intro z
      refine ⟨{
        toFun := fun y => (Φ.symm y.1).2
        invFun := fun s => ⟨Φ ((Φ.symm z).1, s), hmem_cc z s⟩
        left_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          have hfst : (Φ.symm y).1 = (Φ.symm z).1 := hfst_eq hy
          calc Φ ((Φ.symm z).1, (Φ.symm y).2)
              = Φ ((Φ.symm y).1, (Φ.symm y).2) := by rw [hfst]
            _ = Φ (Φ.symm y) := by simp
            _ = y := Φ.apply_symm_apply y
        right_inv := fun s => by simp
        continuous_toFun := (continuous_snd.comp Φ.symm.continuous).comp continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk
          (Φ.continuous.comp (continuous_const.prodMk continuous_id)) _
      }⟩
