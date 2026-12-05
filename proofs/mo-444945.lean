import OMAStatements.S_mo_444945

/- Christian Remling (MathOverflow, 2023-04-17) suggested extending length
by making a non-Lebesgue-measurable set null. Only the Lean formalization
is this submission's own. -/

namespace ShiftExtension
open MeasureTheory Set Filter
open scoped Topology Pointwise ENNReal

abbrev X := Fin 1 → ℝ

-- An additive rational coordinate that vanishes on the dense rational line.
private theorem coordinate : ∃ (L : ℝ →ₗ[ℚ] ℚ) (v : ℝ),
    L v = 1 ∧ ∀ q : ℚ, L (q : ℝ) = 0 := by
  let V := Submodule.span ℚ ({1} : Set ℝ)
  have h : Real.sqrt 2 ∉ V := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨L,hL,hV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨L,(L (Real.sqrt 2))⁻¹ • Real.sqrt 2, by simp [hL], ?_⟩
  intro q
  have hq : (q : ℝ) ∈ V := Submodule.mem_span_singleton.mpr ⟨q,by simp [Rat.smul_def]⟩
  have : L (q : ℝ) ∈ V.map L := ⟨_,hq,rfl⟩
  simpa [hV] using this

-- One translation interchanges the two colours. Differences of points of
-- the same colour omit arbitrarily small vectors, so Steinhaus applies.
private theorem split_exists : ∃ (S : Set X) (h : X),
    (fun x => x + h) '' Sᶜ = S ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ Sᶜ → volume B = 0 := by
  obtain ⟨L,v,hv,hq⟩ := coordinate
  let S : Set X := {x | Even ⌊L (x 0)⌋}
  let h : X := fun _ => v
  have flip (x d : X) (hd : L (d 0) = 1) : x + d ∈ S ↔ x ∉ S := by
    simp [S, Pi.add_apply, map_add, hd, Int.floor_add_one]
  refine ⟨S,h,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (flip y h hv).mpr hy
    · intro hx
      refine ⟨x-h, (flip (x-h) h hv).mp (by simpa using hx), sub_add_cancel _ _⟩
  · intro B hB hBS
    by_contra hpos
    have hnb := Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hB (pos_iff_ne_zero.mpr hpos)
    obtain ⟨q,_,_,hlim⟩ := Real.exists_seq_rat_strictMono_tendsto (-v)
    let d (k : ℕ) : X := fun _ => (q k : ℝ) + v
    have hc : Tendsto d atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
      simpa [d] using hlim.add (tendsto_const_nhds (x := v))
    have hevent : ∀ᶠ k in atTop, d k ∈ B - B := hc hnb
    obtain ⟨k,hk⟩ := hevent.exists
    obtain ⟨x,hx,y,hy,he⟩ := hk
    have hd : L (d k 0) = 1 := by simp [d,hq,hv]
    change x - y = d k at he
    have he' : y + d k = x := by rw [← he, add_comm, sub_add_cancel]
    exact hBS hx (he' ▸ (flip y (d k) hd).mpr (hBS hy))

-- Give every subset of the discarded colour measurable trace on S.
def traceSigma (S : Set X) : MeasurableSpace X :=
  ((inferInstance : MeasurableSpace X).comap (Subtype.val : S → X)).map Subtype.val

private theorem base_le (S : Set X) : (inferInstance : MeasurableSpace X) ≤ traceSigma S :=
  fun B hB => ⟨B,hB,rfl⟩

private theorem discarded_meas (S : Set X) : MeasurableSet[traceSigma S] Sᶜ := by
  refine ⟨∅, MeasurableSet.empty, ?_⟩
  ext x
  change False ↔ ¬ x.val ∈ S
  exact ⟨False.elim, fun h => h x.property⟩

noncomputable def outer (S : Set X) : OuterMeasure X :=
  OuterMeasure.restrict S (volume : Measure X).toOuterMeasure

private theorem trace_caratheodory (S : Set X) :
    traceSigma S ≤ (outer S).caratheodory := by
  rintro E ⟨B,hB,he⟩
  apply (OuterMeasure.isCaratheodory_iff _).mpr
  intro t
  have heq (x : X) (hx : x ∈ S) : x ∈ B ↔ x ∈ E := by
    exact Set.ext_iff.mp he ⟨x,hx⟩
  have h₁ : (t ∩ E) ∩ S = (t ∩ S) ∩ B := by
    ext x
    change (x ∈ t ∧ x ∈ E) ∧ x ∈ S ↔ (x ∈ t ∧ x ∈ S) ∧ x ∈ B
    grind
  have h₂ : (t \ E) ∩ S = (t ∩ S) \ B := by
    ext x
    change (x ∈ t ∧ x ∉ E) ∧ x ∈ S ↔ (x ∈ t ∧ x ∈ S) ∧ x ∉ B
    grind
  unfold outer
  rw [OuterMeasure.restrict_apply, OuterMeasure.restrict_apply, OuterMeasure.restrict_apply]
  simpa only [Measure.toOuterMeasure_apply, h₁,h₂] using
    (measure_inter_add_sdiff (μ := (volume : Measure X)) (t ∩ S) hB).symm

noncomputable def traceMeasure (S : Set X) : @Measure X (traceSigma S) :=
  @OuterMeasure.toMeasure X (traceSigma S) (outer S) (trace_caratheodory S)

private theorem trace_apply (S E : Set X) (he : MeasurableSet[traceSigma S] E) :
    traceMeasure S E = volume (E ∩ S) :=
  (@toMeasure_apply X (traceSigma S) (outer S) (trace_caratheodory S) E he).trans
    (OuterMeasure.restrict_apply S E volume.toOuterMeasure)

private theorem discarded_null (S : Set X) : traceMeasure S Sᶜ = 0 := by
  rw [trace_apply S _ (discarded_meas S)]
  simp

private theorem trace_base (S : Set X)
    (hnull : ∀ B : Set X, MeasurableSet B → B ⊆ Sᶜ → volume B = 0)
    (B : Set X) (hB : MeasurableSet B) : traceMeasure S B = volume B := by
  rw [trace_apply S B (base_le S _ hB)]
  apply le_antisymm (measure_mono inter_subset_left)
  let G := toMeasurable (volume : Measure X) (B ∩ S)
  have hG : MeasurableSet G := measurableSet_toMeasurable _ _
  have hBG : B ∩ S ⊆ G := subset_toMeasurable _ _
  have hn : volume (B \ G) = 0 := hnull _ (hB.diff hG) (fun x hx hs => hx.2 (hBG ⟨hx.1,hs⟩))
  calc
    volume B = volume (B ∩ G) := by simpa [hn] using (measure_inter_add_sdiff (μ := volume) B hG).symm
    _ ≤ volume G := measure_mono inter_subset_right
    _ = volume (B ∩ S) := measure_toMeasurable _

noncomputable def fullSigma (S : Set X) : MeasurableSpace X :=
  @NullMeasurableSpace.instMeasurableSpace X (traceSigma S) (traceMeasure S)
noncomputable def fullMeasure (S : Set X) : @Measure X (fullSigma S) := (traceMeasure S).completion

private theorem full_le (S : Set X) :
    (inferInstance : MeasurableSpace X) ≤ fullSigma S :=
  fun B hB => (base_le S B hB).nullMeasurableSet

private theorem old_version (S : Set X) (f : X → ℝ) (hf : Integrable f (fullMeasure S)) :
    ∃ g : X → ℝ, Measurable g ∧ f =ᵐ[fullMeasure S] g := by
  have hm := hf.aestronglyMeasurable
  let u := hm.mk f
  have humn : @NullMeasurable X ℝ (traceSigma S) _ u (traceMeasure S) := hm.stronglyMeasurable_mk.measurable
  let hu := humn.aemeasurable
  let w := hu.mk u
  have hw : Measurable[traceSigma S] w := hu.measurable_mk
  have hsub : @Measurable S ℝ ((inferInstance : MeasurableSpace X).comap Subtype.val) _
      (w ∘ Subtype.val) := hw
  obtain ⟨g,hg,he⟩ := hsub.exists_eq_measurable_comp
  refine ⟨g,hg,hm.ae_eq_mk.trans (hu.ae_eq_mk.trans ?_)⟩
  have hS : ∀ᵐ x ∂traceMeasure S, x ∈ S := by
    apply ae_iff.mpr
    exact discarded_null S
  filter_upwards [hS] with x hx
  exact congrFun he ⟨x,hx⟩

end ShiftExtension

open ShiftExtension MeasureTheory Set Filter OMA.S_mo_444945 in
theorem OMA.solution : type_of% @OMA.S_mo_444945.main := by
  classical
  intro hall
  obtain ⟨S,h,hflip,hnull⟩ := split_exists
  let μ := fullMeasure S
  have htrim : μ.trim (full_le S) = (volume : Measure X) := by
    ext B hB
    rw [trim_measurableSet_eq _ hB]
    exact trace_base S hnull B hB
  have integral_eq {f : X → ℝ} (hf : Measurable f) :
      (∫ x, f x ∂μ) = ∫ x, f x := by
    rw [integral_trim (full_le S) hf.stronglyMeasurable, htrim]
  specialize hall 1 (fullSigma S) μ
  have htest : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Integrable f μ ∧ (∫ x, f x ∂μ) = standardIntegral f := by
    intro f hf hc
    refine ⟨integrable_of_integrable_trim (full_le S) ?_, integral_eq hf.measurable⟩
    rw [htrim]
    exact hf.integrable_of_hasCompactSupport hc
  have hdense : ∀ f : X → ℝ, Integrable f μ → ∀ ε : ℝ, 0 < ε →
      ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ x, |f x - g x| ∂μ) < ε := by
    intro f hf ε hε
    obtain ⟨k,hk,hfk⟩ := old_version S f hf
    have hkv : Integrable k (volume : Measure X) := by
      rw [← htrim]
      exact (hf.congr hfk).trim (full_le S) hk.stronglyMeasurable
    obtain ⟨g,hgc,herr,hg,_⟩ := hkv.exists_hasCompactSupport_integral_sub_le (half_pos hε)
    refine ⟨g,hg,hgc,?_⟩
    calc
      (∫ x, |f x - g x| ∂μ) = ∫ x, |k x - g x| ∂μ := integral_congr_ae <|
        hfk.mono fun x hx => congrArg (fun a => |a - g x|) hx
      _ = ∫ x, |k x - g x| := integral_eq ((hk.sub hg.measurable).abs)
      _ ≤ ε / 2 := by simpa only [Real.norm_eq_abs] using herr
      _ < ε := half_lt_self hε
  have hcomplete : ∀ A B : Set X, A ⊆ B → MeasurableSet[fullSigma S] B →
      μ B = 0 → MeasurableSet[fullSigma S] A := by
    intro A B hAB _ hb
    exact NullMeasurableSet.of_null (μ := traceMeasure S) (measure_mono_null hAB hb)
  have hw : MeasurableSet[fullSigma S] Sᶜ :=
    (discarded_meas S).nullMeasurableSet (μ := traceMeasure S)
  have hmeasure := (hall htest hdense hcomplete Sᶜ h hw).2
  rw [hflip] at hmeasure
  have hz : μ Sᶜ = 0 := discarded_null S
  have htotal : μ univ = 0 := by
    rw [← compl_union_self S]
    exact measure_union_null hz (hmeasure ▸ hz)
  exact (NeZero.ne (volume (univ : Set X))) ((trace_base S hnull univ .univ).symm.trans htotal)
