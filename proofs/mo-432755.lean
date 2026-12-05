import OMAStatements.S_mo_432755
import Mathlib

/-!
Disproof for mo-432755: an RCPD can exist while no RCPM exists

Idea of the counterexample (the classical example of a probability space without regular
conditional probabilities, built on a non-measurable set of full outer measure in its trace).

1. Let `V ⊆ [0, 1]` be a Vitali set (one representative of every class of `[0, 1]` modulo `ℚ`).
   Countably many rational translates of `V` are disjoint, cover `[0, 1]` and lie in `[-1, 2]`,
   so `V` is not Lebesgue null-measurable; in particular its outer measure is positive and finite.
2. Sample space: `Ω = V` with the trace `ℱ` of the Borel σ-algebra of the line (the comap of the
   inclusion `g : V → ℝ`), and `P` the trace of Lebesgue outer measure on `V`, normalised:
   `P (g⁻¹ B) = λ(B ∩ V) / λ*(V)`. It is a measure by Carathéodory, since Borel sets split
   Lebesgue outer measure additively. Take `𝒜 = ℱ`, `X = ℝ` with its Borel σ-algebra, `f = g`.
3. An RCPD exists: `D(B, ω) = 1_B(f ω)`, i.e. the Dirac measure at `f ω`. It is `𝒜`-measurable
   because `𝒜 = ℱ` and `f` is measurable, and `∫_A 1_B(f) dP = P(A ∩ f⁻¹ B)`.
4. No RCPM exists. Suppose `M` were one and let `μ = f_♯ P`. For the sets `A_q = g⁻¹ (-∞, q]`,
   `q ∈ ℚ`, the defining identity gives `∫_B M(A_q, ·) dμ = μ((-∞, q] ∩ B)` for all Borel `B`,
   hence `M(A_q, ·) = 1_(-∞, q]` μ-a.e., simultaneously for all rationals `q`.
5. For μ-a.e. `x`, `M(·, x)` is a probability measure `ν` on `ℱ` with `ν(A_q) = 1_(-∞,q](x)`.
   Then `ν{g < x} = 0` and `ν{g > x} = 0` (countable unions over rationals), so if `x ∉ V`
   we would get `ν(Ω) = 0`. Hence μ-a.e. `x` lies in `V`.
6. So there is a Borel set `N'` with `μ(N') = 0` and `N'ᶜ ⊆ V`. By the formula for `P`,
   `λ(N' ∩ V) = 0`, and `V = N'ᶜ ∪ (N' ∩ V)` is a Borel set plus a null set, hence
   null-measurable, contradicting step 1.
7. All types are lifted with `ULift` so the counterexample lives in arbitrary universes `u, v`.
-/



open MeasureTheory Set

/-- The relation `x - y ∈ ℚ` on the unit interval. -/
def OMA.Mo432755.vitaliSetoid : Setoid (Icc (0 : ℝ) 1) where
  r x y := ∃ q : ℚ, (x : ℝ) - y = q
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
     fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩,
     fun ⟨q, hq⟩ ⟨r, hr⟩ => ⟨q + r, by push_cast; linarith⟩⟩

/-- A Vitali set: one representative in `[0, 1]` of every class modulo `ℚ`. -/
def OMA.Mo432755.vitaliSet : Set ℝ :=
  range fun c : Quotient OMA.Mo432755.vitaliSetoid => ((Quotient.out c : Icc (0 : ℝ) 1) : ℝ)

theorem OMA.Mo432755.vitaliSet_subset : OMA.Mo432755.vitaliSet ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨c, rfl⟩
  exact (Quotient.out c).2

theorem OMA.Mo432755.vitaliSet_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ OMA.Mo432755.vitaliSet, ∃ q : ℚ, x - v = q := by
  let c : Quotient OMA.Mo432755.vitaliSetoid := Quotient.mk _ ⟨x, hx⟩
  refine ⟨_, ⟨c, rfl⟩, ?_⟩
  have h := Quotient.mk_out (s := OMA.Mo432755.vitaliSetoid) (⟨x, hx⟩ : Icc (0 : ℝ) 1)
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  push_cast
  simp only at hq
  linarith

theorem OMA.Mo432755.vitaliSet_inj {v w : ℝ} (hv : v ∈ OMA.Mo432755.vitaliSet) (hw : w ∈ OMA.Mo432755.vitaliSet)
    (q : ℚ) (h : v - w = q) : v = w := by
  obtain ⟨c, rfl⟩ := hv
  obtain ⟨d, rfl⟩ := hw
  have hcd : c = d := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]
    exact Quotient.sound ⟨q, h⟩
  rw [hcd]

theorem OMA.Mo432755.vitaliSet_not_nullMeasurable :
    ¬ NullMeasurableSet OMA.Mo432755.vitaliSet (volume : Measure ℝ) := by
  intro hV
  let T : Icc (-1 : ℚ) 1 → Set ℝ := fun q => (fun x : ℝ => x + (-((q : ℚ) : ℝ))) ⁻¹' OMA.Mo432755.vitaliSet
  have hT_meas : ∀ q, NullMeasurableSet (T q) volume := fun q =>
    hV.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hT_vol : ∀ q, volume (T q) = volume OMA.Mo432755.vitaliSet := fun q =>
    measure_preimage_add_right volume _ _
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro q r hqr
    rw [Function.onFun, Set.disjoint_left]
    intro x hxq hxr
    apply hqr
    have h := OMA.Mo432755.vitaliSet_inj hxq hxr ((r : ℚ) - q) (by push_cast; ring)
    have h2 : ((q : ℚ) : ℝ) = ((r : ℚ) : ℝ) := by linarith
    exact Subtype.ext (by exact_mod_cast h2)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ q, T q := by
    intro x hx
    obtain ⟨v, hv, q, hq⟩ := OMA.Mo432755.vitaliSet_cover hx
    have hv01 := OMA.Mo432755.vitaliSet_subset hv
    have hq1 : q ∈ Icc (-1 : ℚ) 1 := by
      have h1 : (-1 : ℝ) ≤ (q : ℝ) := by rw [← hq]; linarith [hx.1, hx.2, hv01.1, hv01.2]
      have h2 : (q : ℝ) ≤ 1 := by rw [← hq]; linarith [hx.1, hx.2, hv01.1, hv01.2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    refine mem_iUnion.2 ⟨⟨q, hq1⟩, ?_⟩
    show x + (-(q : ℝ)) ∈ OMA.Mo432755.vitaliSet
    have h3 : x + (-(q : ℝ)) = v := by rw [← hq]; ring
    rw [h3]
    exact hv
  have hsub : (⋃ q, T q) ⊆ Icc (-1 : ℝ) 2 := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    have h01 := OMA.Mo432755.vitaliSet_subset hq
    have h1 : (-1 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2.1
    have h2 : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2
    constructor <;> linarith [h01.1, h01.2]
  have hsum : volume (⋃ q, T q) = ∑' _ : Icc (-1 : ℚ) 1, volume OMA.Mo432755.vitaliSet := by
    rw [measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) hT_meas]
    exact tsum_congr hT_vol
  have h1 : (1 : ENNReal) ≤ volume (⋃ q, T q) := by
    calc (1 : ENNReal) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ _ := measure_mono hcover
  have h3 : volume (⋃ q, T q) ≤ 3 := by
    calc volume (⋃ q, T q) ≤ volume (Icc (-1 : ℝ) 2) := measure_mono hsub
      _ = 3 := by rw [Real.volume_Icc]; norm_num
  have : Infinite (Icc (-1 : ℚ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  by_cases h0 : volume OMA.Mo432755.vitaliSet = 0
  · rw [hsum, h0] at h1
    simp at h1
  · rw [hsum, ENNReal.tsum_const_eq_top_of_ne_zero h0] at h3
    simp at h3

theorem OMA.Mo432755.vitaliSet_volume_ne_zero : volume OMA.Mo432755.vitaliSet ≠ 0 := fun h =>
  OMA.Mo432755.vitaliSet_not_nullMeasurable (NullMeasurableSet.of_null h)

theorem OMA.Mo432755.vitaliSet_volume_ne_top : volume OMA.Mo432755.vitaliSet ≠ ⊤ := by
  have h : volume OMA.Mo432755.vitaliSet ≤ 1 := by
    calc volume OMA.Mo432755.vitaliSet ≤ volume (Icc (0 : ℝ) 1) := measure_mono OMA.Mo432755.vitaliSet_subset
      _ = 1 := by simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

/-- The sample space: the Vitali set, lifted to an arbitrary universe. -/
def OMA.Mo432755.VΩ.{u} : Type u := ULift.{u, 0} ↥OMA.Mo432755.vitaliSet

/-- The inclusion of the sample space into the real line. -/
def OMA.Mo432755.VΩ.g.{u} (ω : OMA.Mo432755.VΩ.{u}) : ℝ := ((ULift.down ω : ↥OMA.Mo432755.vitaliSet) : ℝ)

theorem OMA.Mo432755.VΩ.range_g.{u} : range OMA.Mo432755.VΩ.g.{u} = OMA.Mo432755.vitaliSet := by
  ext t
  constructor
  · rintro ⟨ω, rfl⟩
    exact (ULift.down ω).2
  · intro ht
    exact ⟨ULift.up ⟨t, ht⟩, rfl⟩

/-- The trace on the Vitali set of the Borel σ-algebra of the line. -/
instance OMA.Mo432755.VΩ.instMeasurableSpace.{u} : MeasurableSpace OMA.Mo432755.VΩ.{u} :=
  MeasurableSpace.comap OMA.Mo432755.VΩ.g inferInstance

/-- The target space: the real line, lifted to an arbitrary universe. -/
def OMA.Mo432755.VX.{v} : Type v := ULift.{v, 0} ℝ

/-- The coordinate of the target space. -/
def OMA.Mo432755.VX.e.{v} (x : OMA.Mo432755.VX.{v}) : ℝ := ULift.down x

/-- The Borel σ-algebra of the line, transported to the lifted type. -/
instance OMA.Mo432755.VX.instMeasurableSpace.{v} : MeasurableSpace OMA.Mo432755.VX.{v} :=
  MeasurableSpace.comap OMA.Mo432755.VX.e inferInstance

/-- The map `f`: the inclusion of the Vitali set into the line. -/
def OMA.Mo432755.VΩ.f.{u, v} (ω : OMA.Mo432755.VΩ.{u}) : OMA.Mo432755.VX.{v} := ULift.up (OMA.Mo432755.VΩ.g ω)

theorem OMA.Mo432755.VΩ.measurable_f.{u, v} : Measurable OMA.Mo432755.VΩ.f.{u, v} := by
  rintro s ⟨B, hB, rfl⟩
  exact ⟨B, hB, rfl⟩

/-- The trace of Lebesgue outer measure on the Vitali set. -/
noncomputable def OMA.Mo432755.VΩ.trace.{u} : Measure OMA.Mo432755.VΩ.{u} :=
  (OuterMeasure.comap OMA.Mo432755.VΩ.g (volume : Measure ℝ).toOuterMeasure).toMeasure (by
    rintro s ⟨B, hB, rfl⟩
    rw [OuterMeasure.isCaratheodory_iff]
    intro t
    simp only [OuterMeasure.comap_apply, Set.image_inter_preimage, Set.image_sdiff_preimage]
    exact (measure_inter_add_sdiff _ hB).symm)

theorem OMA.Mo432755.VΩ.trace_apply.{u} {B : Set ℝ} (hB : MeasurableSet B) :
    OMA.Mo432755.VΩ.trace.{u} (OMA.Mo432755.VΩ.g ⁻¹' B) = volume (B ∩ OMA.Mo432755.vitaliSet) := by
  unfold OMA.Mo432755.VΩ.trace
  rw [toMeasure_apply _ _ (MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩), OuterMeasure.comap_apply,
    Set.image_preimage_eq_inter_range, OMA.Mo432755.VΩ.range_g]
  rfl

/-- The probability measure: the normalised trace of Lebesgue outer measure. -/
noncomputable def OMA.Mo432755.VΩ.P.{u} : Measure OMA.Mo432755.VΩ.{u} :=
  (volume OMA.Mo432755.vitaliSet)⁻¹ • OMA.Mo432755.VΩ.trace

theorem OMA.Mo432755.VΩ.P_apply.{u} {B : Set ℝ} (hB : MeasurableSet B) :
    OMA.Mo432755.VΩ.P.{u} (OMA.Mo432755.VΩ.g ⁻¹' B) = (volume OMA.Mo432755.vitaliSet)⁻¹ * volume (B ∩ OMA.Mo432755.vitaliSet) := by
  unfold OMA.Mo432755.VΩ.P
  rw [Measure.smul_apply, OMA.Mo432755.VΩ.trace_apply hB, smul_eq_mul]

instance OMA.Mo432755.VΩ.instIsProbabilityMeasure.{u} : IsProbabilityMeasure OMA.Mo432755.VΩ.P.{u} := by
  constructor
  have h : (univ : Set OMA.Mo432755.VΩ.{u}) = OMA.Mo432755.VΩ.g ⁻¹' univ := rfl
  rw [h, OMA.Mo432755.VΩ.P_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel OMA.Mo432755.vitaliSet_volume_ne_zero OMA.Mo432755.vitaliSet_volume_ne_top

theorem OMA.Mo432755.VΩ.rcpd.{u, v} :
    OMA.S_mo_432755.IsRCPD (inferInstance : MeasurableSpace OMA.Mo432755.VΩ.{u}) OMA.Mo432755.VΩ.P OMA.Mo432755.VΩ.f.{u, v}
      (fun B ω => B.indicator 1 (OMA.Mo432755.VΩ.f ω)) := by
  refine ⟨fun B _ ω => ?_, ?_, fun B hB => ?_, fun A B hA hB => ?_⟩
  · by_cases h : OMA.Mo432755.VΩ.f ω ∈ B <;> simp [h]
  · refine Filter.Eventually.of_forall fun ω => ⟨Measure.dirac (OMA.Mo432755.VΩ.f ω), inferInstance, ?_⟩
    intro B hB
    exact Measure.dirac_apply' _ hB
  · exact (measurable_one.indicator hB).comp OMA.Mo432755.VΩ.measurable_f
  · have h : (fun ω : OMA.Mo432755.VΩ.{u} => B.indicator (1 : OMA.Mo432755.VX.{v} → ENNReal) (OMA.Mo432755.VΩ.f ω))
        = (OMA.Mo432755.VΩ.f ⁻¹' B).indicator 1 := by
      ext ω
      by_cases hω : OMA.Mo432755.VΩ.f ω ∈ B <;> simp [hω]
    rw [h, lintegral_indicator_one (OMA.Mo432755.VΩ.measurable_f hB),
      Measure.restrict_apply (OMA.Mo432755.VΩ.measurable_f hB), Set.inter_comm]

theorem OMA.Mo432755.VΩ.no_rcpm.{u, v} (M : Set OMA.Mo432755.VΩ.{u} → OMA.Mo432755.VX.{v} → ENNReal) :
    ¬ OMA.S_mo_432755.IsRCPM (inferInstance : MeasurableSpace OMA.Mo432755.VΩ.{u}) OMA.Mo432755.VΩ.P OMA.Mo432755.VΩ.f M := by
  rintro ⟨-, hprob, hmeas, hint⟩
  have : IsProbabilityMeasure (OMA.Mo432755.VΩ.P.{u}.map OMA.Mo432755.VΩ.f.{u, v}) :=
    Measure.isProbabilityMeasure_map OMA.Mo432755.VΩ.measurable_f.aemeasurable
  have hA : ∀ q : ℚ, MeasurableSet (OMA.Mo432755.VΩ.g.{u} ⁻¹' Iic (q : ℝ)) := fun q =>
    ⟨_, measurableSet_Iic, rfl⟩
  have hB : ∀ q : ℚ, MeasurableSet (OMA.Mo432755.VX.e.{v} ⁻¹' Iic (q : ℝ)) := fun q =>
    ⟨_, measurableSet_Iic, rfl⟩
  -- Step 1: `M (f ⁻¹' B) · = 1_B` almost everywhere, for `B = (-∞, q]`.
  have key : ∀ q : ℚ, M (OMA.Mo432755.VΩ.g ⁻¹' Iic (q : ℝ)) =ᵐ[OMA.Mo432755.VΩ.P.map OMA.Mo432755.VΩ.f]
      (OMA.Mo432755.VX.e ⁻¹' Iic (q : ℝ)).indicator 1 := by
    intro q
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hmeas _ (hA q))
      (measurable_one.indicator (hB q)) fun s hs _ => ?_
    rw [← hint _ s (hA q) hs, lintegral_indicator_one (hB q), Measure.restrict_apply (hB q),
      Measure.map_apply OMA.Mo432755.VΩ.measurable_f ((hB q).inter hs)]
    rfl
  have hall : ∀ᵐ x ∂(OMA.Mo432755.VΩ.P.map OMA.Mo432755.VΩ.f), ∀ q : ℚ,
      M (OMA.Mo432755.VΩ.g ⁻¹' Iic (q : ℝ)) x = (OMA.Mo432755.VX.e ⁻¹' Iic (q : ℝ)).indicator 1 x :=
    ae_all_iff.2 key
  -- Step 2: almost every `x` lies in the Vitali set.
  have hin : ∀ᵐ x ∂(OMA.Mo432755.VΩ.P.map OMA.Mo432755.VΩ.f), OMA.Mo432755.VX.e x ∈ OMA.Mo432755.vitaliSet := by
    filter_upwards [hprob, hall] with x hν hx
    obtain ⟨ν, hνp, hνM⟩ := hν
    by_contra hxV
    have h1 : ν (OMA.Mo432755.VΩ.g ⁻¹' Iio (OMA.Mo432755.VX.e x)) = 0 := by
      have hsub : OMA.Mo432755.VΩ.g ⁻¹' Iio (OMA.Mo432755.VX.e x) ⊆
          ⋃ q : {q : ℚ // (q : ℝ) < OMA.Mo432755.VX.e x}, OMA.Mo432755.VΩ.g ⁻¹' Iic ((q : ℚ) : ℝ) := by
        intro ω hω
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show OMA.Mo432755.VΩ.g ω < OMA.Mo432755.VX.e x from hω)
        exact mem_iUnion.2 ⟨⟨q, hq2⟩, le_of_lt hq1⟩
      refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
      rw [hνM _ (hA q), hx q]
      have : x ∉ OMA.Mo432755.VX.e ⁻¹' Iic ((q : ℚ) : ℝ) := fun h => absurd q.2 (not_lt.2 h)
      simp [this]
    have h2 : ν (OMA.Mo432755.VΩ.g ⁻¹' Ioi (OMA.Mo432755.VX.e x)) = 0 := by
      have hsub : OMA.Mo432755.VΩ.g ⁻¹' Ioi (OMA.Mo432755.VX.e x) ⊆
          ⋃ q : {q : ℚ // OMA.Mo432755.VX.e x < (q : ℝ)}, (OMA.Mo432755.VΩ.g ⁻¹' Iic ((q : ℚ) : ℝ))ᶜ := by
        intro ω hω
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show OMA.Mo432755.VX.e x < OMA.Mo432755.VΩ.g ω from hω)
        exact mem_iUnion.2 ⟨⟨q, hq1⟩, fun h => absurd hq2 (not_lt.2 h)⟩
      refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
      rw [prob_compl_eq_zero_iff (hA q), hνM _ (hA q), hx q]
      have : x ∈ OMA.Mo432755.VX.e ⁻¹' Iic ((q : ℚ) : ℝ) := le_of_lt q.2
      simp [this]
    have huniv : (univ : Set OMA.Mo432755.VΩ.{u}) ⊆
        OMA.Mo432755.VΩ.g ⁻¹' Iio (OMA.Mo432755.VX.e x) ∪ OMA.Mo432755.VΩ.g ⁻¹' Ioi (OMA.Mo432755.VX.e x) := by
      intro ω _
      rcases lt_trichotomy (OMA.Mo432755.VΩ.g ω) (OMA.Mo432755.VX.e x) with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ (ULift.down ω).2) hxV
      · exact Or.inr h
    have h0 : ν univ = 0 := measure_mono_null huniv (measure_union_null h1 h2)
    rw [measure_univ] at h0
    exact one_ne_zero h0
  -- Step 3: hence the Vitali set would be Lebesgue measurable.
  have hnull : (OMA.Mo432755.VΩ.P.map OMA.Mo432755.VΩ.f) {x : OMA.Mo432755.VX.{v} | OMA.Mo432755.VX.e x ∉ OMA.Mo432755.vitaliSet} = 0 :=
    ae_iff.1 hin
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  obtain ⟨N', hN', rfl⟩ := hNm
  rw [Measure.map_apply OMA.Mo432755.VΩ.measurable_f ⟨N', hN', rfl⟩] at hN0
  have hN1 : OMA.Mo432755.VΩ.P.{u} (OMA.Mo432755.VΩ.g ⁻¹' N') = 0 := hN0
  rw [OMA.Mo432755.VΩ.P_apply hN'] at hN1
  have hNV : volume (N' ∩ OMA.Mo432755.vitaliSet) = 0 := by
    rcases mul_eq_zero.1 hN1 with h | h
    · exact absurd h (ENNReal.inv_ne_zero.2 OMA.Mo432755.vitaliSet_volume_ne_top)
    · exact h
  apply OMA.Mo432755.vitaliSet_not_nullMeasurable
  have hcompl : N'ᶜ ⊆ OMA.Mo432755.vitaliSet := by
    intro t ht
    by_contra htV
    exact ht (hN (show OMA.Mo432755.VX.e (ULift.up t) ∉ OMA.Mo432755.vitaliSet from htV))
  have hdecomp : OMA.Mo432755.vitaliSet = N'ᶜ ∪ (N' ∩ OMA.Mo432755.vitaliSet) := by
    ext t
    constructor
    · intro ht
      by_cases h : t ∈ N'
      · exact Or.inr ⟨h, ht⟩
      · exact Or.inl h
    · rintro (h | h)
      · exact hcompl h
      · exact h.2
  rw [hdecomp]
  exact hN'.compl.nullMeasurableSet.union (NullMeasurableSet.of_null hNV)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432755.main) := by
  intro h
  obtain ⟨M, hM⟩ := h OMA.Mo432755.VΩ OMA.Mo432755.VX inferInstance OMA.Mo432755.VΩ.P le_rfl OMA.Mo432755.VΩ.f
    OMA.Mo432755.VΩ.measurable_f ⟨_, OMA.Mo432755.VΩ.rcpd⟩
  exact OMA.Mo432755.VΩ.no_rcpm M hM
