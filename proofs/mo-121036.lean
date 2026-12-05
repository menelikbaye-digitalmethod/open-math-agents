import OMAStatements.S_mo_121036
import Mathlib

-- Problem: Do ergodic isometries have discrete spectrum?
-- Upstream: formal-conjectures statements/mo-121036.lean:0 (declaration OMA.S_mo_121036.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)

/-!
Proof outline.

* Compact model. Pick a point `x0` of the support of `μ` whose orbit visits every basic open set
  of positive measure (ergodicity). For an isometry, `T^[n] ⁻¹' ball (T^[n] x0) r = ball x0 r`,
  so all balls around orbit points have the same positive mass. Hence separated subsets of the
  orbit are finite, the orbit is totally bounded, and its closure `K` in the completion of `X` is
  compact with full measure. The extension `R` of `T` to `K` is a surjective minimal isometry, and
  the inclusion `π` (defined on `S = X ∩ K`) is the required isomorphism.
* Discrete spectrum. For `ε > 0`, the integral operator with kernel `max 0 (1 - d(x,y)/ε)` factors
  through `C(K)`, so it is compact (Arzela-Ascoli). It is symmetric (Fubini) and commutes with
  the Koopman operator. The spectral theorem for compact self-adjoint operators shows that it
  vanishes on the orthogonal complement of the eigenfunctions (`abstract_kill`). Ergodicity
  makes the kernel mass constant, and these operators form an approximate identity on bounded
  continuous functions, which are dense in `L²`.
-/



open MeasureTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction

namespace MO121036


/-- A compact symmetric operator commuting with an isometry kills every vector orthogonal to all
eigenvectors of the isometry. -/
theorem abstract_kill {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U A : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (hA : IsCompactOperator A)
    (hAs : (A : H →ₗ[ℂ] H).IsSymmetric) (hc : ∀ x, A (U x) = U (A x))
    (h : H) (hh : ∀ v, (∃ α : ℂ, U v = α • v) → inner ℂ v h = 0) : A h = 0 := by
  set E : Set H := {v | ∃ α : ℂ, U v = α • v} with hE
  set M : Submodule ℂ H := (Submodule.span ℂ E)ᗮ with hMdef
  have hM : ∀ x, x ∈ M ↔ ∀ v ∈ E, inner ℂ v x = 0 := by
    intro x
    rw [hMdef, Submodule.mem_orthogonal]
    constructor
    · intro hx v hv
      exact hx v (Submodule.subset_span hv)
    · intro hx u hu
      induction hu using Submodule.span_induction with
      | mem v hv => exact hx v hv
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  let U' : H →ₗᵢ[ℂ] H := ⟨U.toLinearMap, fun x => hU x⟩
  have hUinner : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y := fun x y => U'.inner_map_map x y
  -- U maps M into M
  have hUM : ∀ x ∈ M, U x ∈ M := by
    intro x hx
    rw [hM] at hx ⊢
    rintro v ⟨α, hα⟩
    by_cases hv : v = 0
    · simp [hv]
    have hα0 : α ≠ 0 := by
      rintro rfl
      have : ‖U v‖ = ‖v‖ := hU v
      rw [hα, zero_smul, norm_zero] at this
      exact hv (norm_eq_zero.1 this.symm)
    have hv' : v = α⁻¹ • U v := by rw [hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
    rw [hv', inner_smul_left, hUinner, hx v ⟨α, hα⟩, mul_zero]
  -- A maps M into M
  have hAM : ∀ x ∈ M, A x ∈ M := by
    intro x hx
    rw [hM] at hx ⊢
    rintro v ⟨α, hα⟩
    have h1 : inner ℂ (A v) x = inner ℂ v (A x) := hAs v x
    rw [← h1]
    apply hx
    exact ⟨α, by rw [← hc, hα, map_smul]⟩
  have : CompleteSpace M := by
    rw [hMdef]; infer_instance
  let S : M →L[ℂ] M := A.restrict hAM
  have hS_compact : IsCompactOperator S := hA.restrict' hAM
  have hS_symm : (S : M →ₗ[ℂ] M).IsSymmetric := hAs.restrict_invariant hAM
  let UM : M →L[ℂ] M := U.restrict hUM
  have hSU : ∀ w : M, S (UM w) = UM (S w) := by
    intro w; ext1; exact hc w
  have hzero : S = 0 := by
    rw [← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hS_compact hS_symm]
    intro μ hμ
    by_contra hμ0
    haveI := ContinuousLinearMap.finite_dimensional_eigenspace hS_compact μ hμ0
    set W := Module.End.eigenspace (S : Module.End ℂ M) μ with hW
    have hUW : ∀ w ∈ W, (UM : Module.End ℂ M) w ∈ W := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      change S (UM w) = μ • UM w
      rw [hSU, show S w = μ • w from hw, map_smul]
    haveI : Nontrivial W := by
      rw [Submodule.nontrivial_iff_ne_bot]
      exact hμ
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ((UM : Module.End ℂ M).restrict hUW)
    obtain ⟨w, hw⟩ := hc'.exists_hasEigenvector
    have hw1 : ((UM : Module.End ℂ M).restrict hUW) w = c • w := hw.apply_eq_smul
    have hw2 : U ((w : M) : H) = c • ((w : M) : H) := by
      have := congrArg (fun z : W => ((z : M) : H)) hw1
      exact this
    have hwM : ((w : M) : H) ∈ M := (w : M).2
    rw [hM] at hwM
    have := hwM _ ⟨c, hw2⟩
    rw [inner_self_eq_zero] at this
    apply hw.2
    ext
    simpa using this
  have hhM : h ∈ M := by
    rw [hM]; intro v hv; exact hh v hv
  have := congrArg (fun F : M →L[ℂ] M => ((F ⟨h, hhM⟩ : M) : H)) hzero
  simpa [S] using this



theorem iso_iter {α : Type*} [PseudoMetricSpace α] {f : α → α} (hf : Isometry f) :
    ∀ n : ℕ, Isometry f^[n]
  | 0 => isometry_id
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (iso_iter hf n).comp hf

/-- An isometric self-map of a compact metric space is onto. -/
theorem isometry_surjective_of_compact {K : Type*} [MetricSpace K] [CompactSpace K] {f : K → K}
    (hf : Isometry f) : Function.Surjective f := by
  intro y
  by_contra hy
  push Not at hy
  have : Nonempty K := ⟨y⟩
  have hc : IsCompact (range f) := isCompact_range hf.continuous
  have hne : (range f).Nonempty := range_nonempty f
  have hnot : y ∉ range f := by rintro ⟨x, rfl⟩; exact hy x rfl
  have hδ : 0 < infDist y (range f) :=
    (hc.isClosed.notMem_iff_infDist_pos hne).1 hnot
  set δ := infDist y (range f)
  set a : ℕ → K := fun n => f^[n] y
  have hsep : ∀ m n, m < n → δ ≤ dist (a n) (a m) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    have h1 : a (m + (k + 1)) = f^[m] (f (f^[k] y)) := by
      simp only [a]
      rw [Function.iterate_add_apply, Function.iterate_succ_apply']
    rw [h1, show a m = f^[m] y from rfl, (iso_iter hf m).dist_eq, dist_comm]
    exact infDist_le_dist_of_mem (mem_range_self _)
  obtain ⟨b, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := a) (fun n => mem_univ _)
  have hcs := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcs
  obtain ⟨N, hN⟩ := hcs δ hδ
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 := hsep (φ N) (φ (N + 1)) (hφ (by omega))
  simp only [Function.comp] at h1
  linarith

section Model

variable {X : Type} [MetricSpace X]

noncomputable instance instMeasurableSpaceCompletion : MeasurableSpace (UniformSpace.Completion X) :=
  borel _

instance instBorelSpaceCompletion : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

theorem measure_ball_iter (hT : Isometry T) (hmp : MeasurePreserving T μ μ) (x : X) (r : ℝ)
    (n : ℕ) : μ (ball (T^[n] x) r) = μ (ball x r) := by
  rw [← (hmp.iterate n).measure_preimage measurableSet_ball.nullMeasurableSet,
    (iso_iter hT n).preimage_ball]

theorem orbit_totallyBounded (hT : Isometry T) (hmp : MeasurePreserving T μ μ) (x0 : X)
    (h0 : ∀ r > 0, 0 < μ (ball x0 r)) : TotallyBounded (range fun n => T^[n] x0) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set c : ℝ := (μ (ball x0 (ε / 2))).toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos (h0 _ (by positivity)).ne' (measure_ne_top _ _)
  let Sep : Finset ℕ → Prop :=
    fun F => ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ε ≤ dist (T^[i] x0) (T^[j] x0)
  have hbound : ∀ F, Sep F → (F.card : ℝ) * c ≤ 1 := by
    intro F hF
    have hdisj : (F : Set ℕ).PairwiseDisjoint (fun i => ball (T^[i] x0) (ε / 2)) := by
      intro i hi j hj hij
      refine Set.disjoint_left.2 ?_
      intro y hyi hyj
      have h3 := hF i hi j hj hij
      have h1 := mem_ball.1 hyi
      have h2 := mem_ball.1 hyj
      have : dist (T^[i] x0) (T^[j] x0) < ε := by
        calc dist (T^[i] x0) (T^[j] x0) ≤ dist y (T^[i] x0) + dist y (T^[j] x0) :=
              dist_triangle_left _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := by ring
      linarith
    have hmeas := measure_biUnion_finset (μ := μ) hdisj (fun i _ => measurableSet_ball (x := T^[i] x0))
    have hle : μ (⋃ i ∈ F, ball (T^[i] x0) (ε / 2)) ≤ 1 := prob_le_one
    rw [hmeas] at hle
    simp only [measure_ball_iter hT hmp] at hle
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
  set N : ℕ := ⌊1 / c⌋₊
  have hcardN : ∀ F, Sep F → F.card ≤ N := by
    intro F hF
    apply Nat.le_floor
    rw [le_div_iff₀ hc]
    exact hbound F hF
  let P : ℕ → Prop := fun k => ∃ F : Finset ℕ, F.card = k ∧ Sep F
  have hP0 : P 0 := ⟨∅, rfl, by simp [Sep]⟩
  set k := Nat.findGreatest P N with hk
  obtain ⟨F, hFk, hF⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨(fun i => T^[i] x0) '' (F : Set ℕ), F.finite_toSet.image _, ?_⟩
  rintro _ ⟨m, rfl⟩
  simp only [mem_iUnion, mem_ball, exists_prop, mem_image, Finset.mem_coe]
  by_contra hcon
  have hcon' : ∀ i ∈ F, ε ≤ dist (T^[m] x0) (T^[i] x0) := fun i hi =>
    le_of_not_gt (fun hlt => hcon ⟨_, ⟨i, hi, rfl⟩, hlt⟩)
  have hmF : m ∉ F := by
    intro hm
    have := hcon' m hm
    rw [dist_self] at this
    linarith
  have hsep' : Sep (insert m F) := by
    intro i hi j hj hij
    rw [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · exact hcon' j hj
    · rw [dist_comm]; exact hcon' i hi
    · exact hF i hi j hj hij
  have hk1N : k + 1 ≤ N := by
    have := hcardN _ hsep'
    rwa [Finset.card_insert_of_notMem hmF, hFk] at this
  have hPk1 : P (k + 1) := ⟨insert m F, by rw [Finset.card_insert_of_notMem hmF, hFk], hsep'⟩
  have := Nat.le_findGreatest hk1N hPk1
  omega


theorem exists_good_point (hT : Isometry T) (hErg : Ergodic T μ) :
    ∃ x0 : X, (∀ r > 0, 0 < μ (ball x0 r)) ∧
      ∀ U ∈ TopologicalSpace.countableBasis (UniformSpace.Completion X),
        0 < μ.map ((↑) : X → UniformSpace.Completion X) U →
          ∃ n, ((T^[n] x0 : X) : UniformSpace.Completion X) ∈ U := by
  set ι : X → UniformSpace.Completion X := (↑) with hιdef
  have hιc : Continuous ι := UniformSpace.Completion.continuous_coe X
  have hιm : Measurable ι := hιc.measurable
  have hG1 : ∀ᵐ x ∂μ, ∀ r > 0, 0 < μ (ball x r) := by
    rw [ae_iff]
    apply measure_null_of_locally_null
    intro x hx
    simp only [mem_setOf_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
    obtain ⟨r, hr, hμr⟩ := hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hμr⟩
  have hcount := TopologicalSpace.countable_countableBasis (UniformSpace.Completion X)
  have hG2 : ∀ᵐ x ∂μ, ∀ U ∈ TopologicalSpace.countableBasis (UniformSpace.Completion X),
      0 < μ.map ι U → ∃ n, ι (T^[n] x) ∈ U := by
    rw [ae_ball_iff hcount]
    intro U hU
    have hUo : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
    by_cases hpos : 0 < μ.map ι U
    swap
    · exact Eventually.of_forall fun x h => absurd h hpos
    set V : Set X := ⋃ n, (ι ∘ T^[n]) ⁻¹' U with hVdef
    have hVm : MeasurableSet V := MeasurableSet.iUnion fun n =>
      (hUo.preimage (hιc.comp (iso_iter hT n).continuous)).measurableSet
    have hinv : T ⁻¹' V ⊆ V := by
      intro x hx
      simp only [V, mem_preimage, mem_iUnion, Function.comp] at hx ⊢
      obtain ⟨n, hn⟩ := hx
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    rcases hErg.ae_empty_or_univ_of_preimage_ae_le hVm.nullMeasurableSet
      (HasSubset.Subset.eventuallyLE hinv) with h | h
    · exfalso
      have h0 : μ V = 0 := ae_eq_empty.1 h
      have hsub : ι ⁻¹' U ⊆ V := fun x hx => mem_iUnion.2 ⟨0, hx⟩
      rw [Measure.map_apply hιm hUo.measurableSet] at hpos
      exact absurd (measure_mono_null hsub h0) hpos.ne'
    · filter_upwards [h.mem_iff] with x hx _
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hx.2 trivial)
      exact ⟨n, hn⟩
  obtain ⟨x0, h1, h2⟩ := (hG1.and hG2).exists
  exact ⟨x0, h1, h2⟩

theorem compl_iter_coe (hT : Isometry T) (x : X) :
    ∀ n : ℕ, (UniformSpace.Completion.map T)^[n] (x : UniformSpace.Completion X) =
      ((T^[n] x : X) : UniformSpace.Completion X)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', compl_iter_coe hT x n, Function.iterate_succ_apply',
      UniformSpace.Completion.map_coe hT.uniformContinuous]

theorem exists_model (hT : Isometry T) (hErg : Ergodic T μ) :
    ∃ (K : Set (UniformSpace.Completion X)) (x0 : X),
      IsCompact K ∧ ((x0 : UniformSpace.Completion X) ∈ K) ∧
      (∀ z ∈ K, UniformSpace.Completion.map T z ∈ K) ∧
      μ.map ((↑) : X → UniformSpace.Completion X) Kᶜ = 0 ∧
      (∀ y ∈ K, ∀ z ∈ K, ∀ r > 0, ∃ n, dist z ((UniformSpace.Completion.map T)^[n] y) < r) := by
  set ι : X → UniformSpace.Completion X := (↑) with hιdef
  set Th := UniformSpace.Completion.map T with hThdef
  have hιc : Continuous ι := UniformSpace.Completion.continuous_coe X
  have hιm : Measurable ι := hιc.measurable
  have hThiso : Isometry Th := hT.completion_map
  obtain ⟨x0, hx0, hvisit⟩ := exists_good_point hT hErg
  have hTB := orbit_totallyBounded hT hErg.toMeasurePreserving x0 hx0
  set O : Set X := range fun n => T^[n] x0 with hOdef
  set K : Set (UniformSpace.Completion X) := closure (ι '' O) with hKdef
  have hKc : IsCompact K :=
    ((hTB.image (UniformSpace.Completion.uniformContinuous_coe X)).closure).isCompact_of_isClosed
      isClosed_closure
  have hx0K : ι x0 ∈ K := subset_closure ⟨x0, ⟨0, rfl⟩, rfl⟩
  have horbK : ∀ n, ι (T^[n] x0) ∈ K := fun n => subset_closure ⟨_, ⟨n, rfl⟩, rfl⟩
  have hTK : ∀ z ∈ K, Th z ∈ K := by
    intro z hz
    refine map_mem_closure hThiso.continuous hz ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨T^[n + 1] x0, ⟨n + 1, rfl⟩, ?_⟩
    simp only [hThdef, hιdef, UniformSpace.Completion.map_coe hT.uniformContinuous,
      Function.iterate_succ_apply']
  have hKnull : μ.map ι Kᶜ = 0 := by
    apply measure_null_of_locally_null
    intro z hz
    have hKo : IsOpen Kᶜ := isClosed_closure.isOpen_compl
    obtain ⟨U, hU, hzU, hUK⟩ :=
      (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open hz hKo
    refine ⟨U, mem_nhdsWithin_of_mem_nhds
      ((TopologicalSpace.isOpen_of_mem_countableBasis hU).mem_nhds hzU), ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hvisit U hU (pos_iff_ne_zero.2 hne)
    exact hUK hn (horbK n)
  -- surjectivity of the restriction
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let R : K → K := fun z => ⟨Th z, hTK z z.2⟩
  have hRiso : Isometry R := Isometry.of_dist_eq fun a b => by
    simp only [R, Subtype.dist_eq]; exact hThiso.dist_eq _ _
  have hRsurj : Function.Surjective R := isometry_surjective_of_compact hRiso
  have hRiter : ∀ n (w : K), ((R^[n] w : K) : UniformSpace.Completion X) = Th^[n] w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hRnsurj : ∀ n, Function.Surjective R^[n] := fun n => hRsurj.iterate n
  -- tails of the orbit are dense in K
  have htail : ∀ m, ∀ z ∈ K, ∀ r > 0, ∃ j, dist z (ι (T^[m + j] x0)) < r := by
    intro m z hz r hr
    obtain ⟨w, hw⟩ := hRnsurj m ⟨z, hz⟩
    have hz' : z = Th^[m] (w : UniformSpace.Completion X) := by
      rw [← hRiter, hw]
    have hcl : Th^[m] (w : UniformSpace.Completion X) ∈ closure (Th^[m] '' (ι '' O)) :=
      map_mem_closure (iso_iter hThiso m).continuous w.2 (mapsTo_image _ _)
    rw [← hz'] at hcl
    obtain ⟨b, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hcl r hr
    refine ⟨j, ?_⟩
    rwa [hιdef, hThdef, compl_iter_coe hT, ← Function.iterate_add_apply] at hb
  refine ⟨K, x0, hKc, hx0K, hTK, hKnull, ?_⟩
  intro y hy z hz r hr
  obtain ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 hy (r / 2) (by positivity)
  obtain ⟨j, hj⟩ := htail m z hz (r / 2) (by positivity)
  refine ⟨j, ?_⟩
  have h1 : dist (Th^[j] y) (ι (T^[m + j] x0)) < r / 2 := by
    have : ι (T^[m + j] x0) = Th^[j] (ι (T^[m] x0)) := by
      rw [hιdef, hThdef, compl_iter_coe hT, ← Function.iterate_add_apply, add_comm]
    rw [this, (iso_iter hThiso j).dist_eq]
    exact hm
  calc dist z (Th^[j] y) ≤ dist z (ι (T^[m + j] x0)) + dist (Th^[j] y) (ι (T^[m + j] x0)) :=
        dist_triangle_right _ _ _
    _ < r / 2 + r / 2 := add_lt_add hj h1
    _ = r := by ring




end Model

section Spectral

variable {X : Type} [MetricSpace X]

/-- the tent function `max 0 (1 - t/ε)` -/
noncomputable def tent (ε t : ℝ) : ℝ := max 0 (1 - t / ε)

theorem tent_nonneg (ε t : ℝ) : 0 ≤ tent ε t := le_max_left _ _

theorem tent_le_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : tent ε t ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ t / ε := div_nonneg ht hε.le; linarith)

theorem tent_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : tent ε t = 0 := by
  apply max_eq_left
  have : 1 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

theorem half_le_tent {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε / 2) : 1 / 2 ≤ tent ε t := by
  apply le_max_of_le_right
  have : t / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  linarith

theorem tent_lip {ε : ℝ} (hε : 0 < ε) (s t : ℝ) : |tent ε s - tent ε t| ≤ |s - t| / ε := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [show (1 - s / ε) - (1 - t / ε) = (t - s) / ε by ring, abs_div, abs_of_pos hε, abs_sub_comm]

theorem continuous_tent (ε : ℝ) : Continuous (tent ε) :=
  continuous_const.max (continuous_const.sub (continuous_id.div_const ε))

theorem continuous_kernel (ε : ℝ) (z : UniformSpace.Completion X) :
    Continuous (fun x : X => ((tent ε (dist z (x : UniformSpace.Completion X)) : ℝ) : ℂ)) := by
  have h1 : Continuous (fun x : X => dist z (x : UniformSpace.Completion X)) :=
    continuous_const.dist (UniformSpace.Completion.continuous_coe X)
  exact Complex.continuous_ofReal.comp ((continuous_tent ε).comp h1)

/-- the kernel function attached to a point of the completion -/
noncomputable def kfun (ε : ℝ) (hε : 0 < ε) (z : UniformSpace.Completion X) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ((tent ε (dist z (x : UniformSpace.Completion X)) : ℝ) : ℂ))
    (continuous_kernel ε z) 1
    (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
      exact tent_le_one hε dist_nonneg)

theorem kfun_apply (ε : ℝ) (hε : 0 < ε) (z : UniformSpace.Completion X) (x : X) :
    kfun ε hε z x = ((tent ε (dist z (x : UniformSpace.Completion X)) : ℝ) : ℂ) := rfl

theorem dist_kfun_le (ε : ℝ) (hε : 0 < ε) (z z' : UniformSpace.Completion X) :
    dist (kfun ε hε z) (kfun ε hε z') ≤ dist z z' / ε := by
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [kfun_apply, kfun_apply, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (tent_lip hε _ _).trans ?_
  gcongr
  exact abs_dist_sub_le _ _ _

theorem norm_toLp_le_of_prob {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (f : Y →ᵇ ℂ) :
    ‖BoundedContinuousFunction.toLp (E := ℂ) 2 ρ ℂ f‖ ≤ ‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (f := BoundedContinuousFunction.toLp (E := ℂ) 2 ρ ℂ f)
    (norm_nonneg f) (by
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ρ ℂ f] with x hx
      rw [hx]; exact f.norm_coe_le_norm x)
  have h1 : (measureUnivNNReal ρ : ℝ) = 1 := by simp [measureUnivNNReal]
  rwa [h1, Real.one_rpow, one_mul] at h

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- the kernel function as an element of `L²` -/
noncomputable def kz (μ : Measure X) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε)
    (z : UniformSpace.Completion X) : Lp ℂ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℂ (kfun ε hε z)

theorem norm_kz_le (ε : ℝ) (hε : 0 < ε) (z : UniformSpace.Completion X) :
    ‖kz μ ε hε z‖ ≤ 1 := by
  refine (norm_toLp_le_of_prob μ _).trans ?_
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  rw [kfun_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
  exact tent_le_one hε dist_nonneg

theorem dist_kz_le (ε : ℝ) (hε : 0 < ε) (z z' : UniformSpace.Completion X) :
    dist (kz μ ε hε z) (kz μ ε hε z') ≤ dist z z' / ε := by
  rw [dist_eq_norm, kz, kz, ← map_sub]
  refine (norm_toLp_le_of_prob μ _).trans ?_
  rw [← dist_eq_norm]
  exact dist_kfun_le ε hε z z'

theorem continuous_kz (ε : ℝ) (hε : 0 < ε) : Continuous (kz μ ε hε) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (1 / ε))
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ dist z z' / ε := dist_kz_le ε hε z z'
    _ = 1 / ε * dist z z' := by ring

section Op

variable (K : Set (UniformSpace.Completion X)) [CompactSpace K]

/-- `g ↦ (z ↦ ⟪k_z, g⟫)`, from `L²` to bounded continuous functions on `K` -/
noncomputable def Gop (μ : Measure X) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    Lp ℂ 2 μ →L[ℂ] (K →ᵇ ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun g => BoundedContinuousFunction.mkOfCompact
        ⟨fun z : K => inner ℂ (kz μ ε hε (z : UniformSpace.Completion X)) g,
          ((continuous_kz ε hε).comp continuous_subtype_val).inner continuous_const⟩
       map_add' := fun g g' => by ext z; simp [inner_add_right]
       map_smul' := fun c g => by ext z; simp [inner_smul_right] } :
      Lp ℂ 2 μ →ₗ[ℂ] (K →ᵇ ℂ))
    1 (fun g => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro z
      calc ‖inner ℂ (kz μ ε hε (z : UniformSpace.Completion X)) g‖
          ≤ ‖kz μ ε hε (z : UniformSpace.Completion X)‖ * ‖g‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_kz_le ε hε _) (norm_nonneg _)
        _ = ‖g‖ := one_mul _)

theorem Gop_apply (ε : ℝ) (hε : 0 < ε) (g : Lp ℂ 2 μ) (z : K) :
    Gop K μ ε hε g z = inner ℂ (kz μ ε hε (z : UniformSpace.Completion X)) g := rfl

end Op

section Aop

variable (K : Set (UniformSpace.Completion X)) [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]
  (π : X → K) (hπ : MeasurePreserving π μ ν)

/-- pull back a bounded continuous function on `K` to `L²(μ)` -/
noncomputable def Pop : (K →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ π hπ).toContinuousLinearMap.comp
    (BoundedContinuousFunction.toLp 2 ν ℂ)

/-- the kernel operator -/
noncomputable def Aop (ε : ℝ) (hε : 0 < ε) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Pop K ν π hπ).comp (Gop K μ ε hε)

/-- the integral kernel transform on `X` -/
noncomputable def Fk (μ : Measure X) (ε : ℝ) (g : X → ℂ) (x : X) : ℂ :=
  ∫ y, ((tent ε (dist x y) : ℝ) : ℂ) * g y ∂μ

theorem continuous_kernel_X (ε : ℝ) (x : X) :
    Continuous (fun y : X => ((tent ε (dist x y) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_tent ε).comp (continuous_const.dist continuous_id))

variable (hπι : ∀ᵐ x ∂μ, ((π x : K) : UniformSpace.Completion X) = x)
include hπι

theorem Aop_ae (ε : ℝ) (hε : 0 < ε) (g : Lp ℂ 2 μ) :
    (Aop K ν π hπ ε hε g : X → ℂ) =ᵐ[μ] Fk μ ε g := by
  have h1 := Lp.coeFn_compMeasurePreserving
    (BoundedContinuousFunction.toLp 2 ν ℂ (Gop K μ ε hε g)) hπ
  have h2 := hπ.quasiMeasurePreserving.ae_eq_comp
    (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (Gop K μ ε hε g))
  filter_upwards [h1, h2, hπι] with x hx1 hx2 hx3
  have e1 : (Aop K ν π hπ ε hε g : X → ℂ) x = Gop K μ ε hε g (π x) := by
    rw [show (Aop K ν π hπ ε hε g : X → ℂ) x = (Lp.compMeasurePreserving π hπ
      (BoundedContinuousFunction.toLp 2 ν ℂ (Gop K μ ε hε g)) : X → ℂ) x from rfl, hx1]
    exact hx2
  rw [e1, Gop_apply, L2.inner_def]
  unfold Fk
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℂ
    (kfun ε hε ((π x : K) : UniformSpace.Completion X))] with a ha
  rw [RCLike.inner_apply, kz, ha, kfun_apply, Complex.conj_ofReal, hx3,
    UniformSpace.Completion.dist_eq, mul_comm]

theorem Aop_symm (ε : ℝ) (hε : 0 < ε) (g h : Lp ℂ 2 μ) :
    inner ℂ (Aop K ν π hπ ε hε g) h = inner ℂ g (Aop K ν π hπ ε hε h) := by
  rw [L2.inner_def, L2.inner_def]
  have hg1 : Integrable (fun y => (starRingEnd ℂ) (g y)) μ :=
    (Lp.memLp g).star.integrable one_le_two
  have hh1 : Integrable (h : X → ℂ) μ := (Lp.memLp h).integrable one_le_two
  have hker : AEStronglyMeasurable (fun p : X × X => ((tent ε (dist p.1 p.2) : ℝ) : ℂ))
      (μ.prod μ) :=
    (Complex.continuous_ofReal.comp ((continuous_tent ε).comp continuous_dist)).aestronglyMeasurable
  have hint : Integrable (fun p : X × X => ((tent ε (dist p.1 p.2) : ℝ) : ℂ) *
      (h p.1 * (starRingEnd ℂ) (g p.2))) (μ.prod μ) :=
    (hh1.mul_prod hg1).bdd_mul hker (Eventually.of_forall fun p => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
      exact tent_le_one hε dist_nonneg)
  calc ∫ x, inner ℂ ((Aop K ν π hπ ε hε g) x) (h x) ∂μ
      = ∫ x, ∫ y, ((tent ε (dist x y) : ℝ) : ℂ) * (h x * (starRingEnd ℂ) (g y)) ∂μ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Aop_ae K ν π hπ hπι ε hε g] with x hx
        rw [RCLike.inner_apply, hx, Fk, ← integral_conj, ← integral_const_mul]
        congr 1; ext y
        rw [map_mul, Complex.conj_ofReal]; ring
    _ = ∫ y, ∫ x, ((tent ε (dist x y) : ℝ) : ℂ) * (h x * (starRingEnd ℂ) (g y)) ∂μ ∂μ :=
        integral_integral_swap hint
    _ = ∫ y, inner ℂ (g y) ((Aop K ν π hπ ε hε h) y) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Aop_ae K ν π hπ hπι ε hε h] with y hy
        rw [RCLike.inner_apply, hy, Fk, ← integral_mul_const]
        congr 1; ext x
        rw [dist_comm]; ring

theorem Aop_comm {T : X → X} (hT : Isometry T) (hmp : MeasurePreserving T μ μ) (ε : ℝ)
    (hε : 0 < ε) (g : Lp ℂ 2 μ) :
    Aop K ν π hπ ε hε (Lp.compMeasurePreserving T hmp g) =
      Lp.compMeasurePreserving T hmp (Aop K ν π hπ ε hε g) := by
  apply Lp.ext
  have h1 := Aop_ae K ν π hπ hπι ε hε (Lp.compMeasurePreserving T hmp g)
  have h2 := Lp.coeFn_compMeasurePreserving (Aop K ν π hπ ε hε g) hmp
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (Aop_ae K ν π hπ hπι ε hε g)
  have hg := Lp.coeFn_compMeasurePreserving g hmp
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  simp only [Function.comp, Fk]
  have hmeas : AEStronglyMeasurable (fun y => ((tent ε (dist (T x) y) : ℝ) : ℂ) * g y) μ :=
    (continuous_kernel_X ε (T x)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hmap := integral_map (μ := μ) hmp.measurable.aemeasurable
    (f := fun y => ((tent ε (dist (T x) y) : ℝ) : ℂ) * g y) (by rw [hmp.map_eq]; exact hmeas)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae ?_
  filter_upwards [hg] with y hy
  rw [hy, Function.comp_apply, hT.dist_eq]


theorem Aop_compact (ε : ℝ) (hε : 0 < ε) : IsCompactOperator (Aop K ν π hπ ε hε) := by
  set Aset : Set (K →ᵇ ℂ) :=
    {F | (∀ z, ‖F z‖ ≤ 1) ∧ ∀ z z', dist (F z) (F z') ≤ dist z z' / ε} with hAset
  have hsub : Gop K μ ε hε '' closedBall 0 1 ⊆ Aset := by
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_closedBall_zero_iff] at hg
    refine ⟨fun z => ?_, fun z z' => ?_⟩
    · rw [Gop_apply]
      calc ‖inner ℂ (kz μ ε hε (z : UniformSpace.Completion X)) g‖
          ≤ ‖kz μ ε hε (z : UniformSpace.Completion X)‖ * ‖g‖ := norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_kz_le ε hε _) hg (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [Gop_apply, Gop_apply, dist_eq_norm, ← inner_sub_left]
      calc ‖inner ℂ (kz μ ε hε (z : UniformSpace.Completion X) -
            kz μ ε hε (z' : UniformSpace.Completion X)) g‖
          ≤ ‖kz μ ε hε (z : UniformSpace.Completion X) -
            kz μ ε hε (z' : UniformSpace.Completion X)‖ * ‖g‖ := norm_inner_le_norm _ _
        _ ≤ (dist (z : UniformSpace.Completion X) z' / ε) * 1 :=
            mul_le_mul (by rw [← dist_eq_norm]; exact dist_kz_le ε hε _ _) hg (norm_nonneg _)
              (by positivity)
        _ = dist z z' / ε := by rw [mul_one, Subtype.dist_eq]
  have hcpt : IsCompact (closure Aset) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    · intro F z hF
      rw [mem_closedBall_zero_iff]
      exact hF.1 z
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (1 / ε))
      intro F
      apply LipschitzWith.of_dist_le_mul
      intro z z'
      rw [Real.coe_toNNReal _ (by positivity)]
      calc dist ((F : K →ᵇ ℂ) z) ((F : K →ᵇ ℂ) z') ≤ dist z z' / ε := F.2.2 z z'
        _ = 1 / ε * dist z z' := by ring
  have hPc : IsCompact (Pop K ν π hπ '' closure Aset) := hcpt.image (Pop K ν π hπ).continuous
  have key : IsCompact (closure ((Aop K ν π hπ ε hε : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ''
      closedBall 0 1)) := by
    apply hPc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hPc.isClosed
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨Gop K μ ε hε g, subset_closure (hsub ⟨g, hg, rfl⟩), rfl⟩
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((Aop K ν π hπ ε hε : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) zero_lt_one).2 key

end Aop

/-- the normalising function -/
noncomputable def cfun (μ : Measure X) (ε : ℝ) (x : X) : ℝ := ∫ y, tent ε (dist x y) ∂μ

theorem integrable_tent (ε : ℝ) (hε : 0 < ε) (x : X) :
    Integrable (fun y => tent ε (dist x y)) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((continuous_tent ε).comp (continuous_const.dist continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
      exact tent_le_one hε dist_nonneg)

theorem cfun_comp {T : X → X} (hT : Isometry T) (hmp : MeasurePreserving T μ μ) (ε : ℝ) (x : X) :
    cfun μ ε (T x) = cfun μ ε x := by
  unfold cfun
  have hmeas : AEStronglyMeasurable (fun y => tent ε (dist (T x) y)) μ :=
    ((continuous_tent ε).comp (continuous_const.dist continuous_id)).aestronglyMeasurable
  have hmap := integral_map (μ := μ) hmp.measurable.aemeasurable
    (f := fun y => tent ε (dist (T x) y)) (by rw [hmp.map_eq]; exact hmeas)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  simp only [hT.dist_eq]

theorem continuous_cfun (ε : ℝ) (hε : 0 < ε) : Continuous (cfun μ ε) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (1 / ε))
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  unfold cfun
  rw [← integral_sub (integrable_tent ε hε x) (integrable_tent ε hε x'), ← Real.norm_eq_abs]
  calc ‖∫ y, (tent ε (dist x y) - tent ε (dist x' y)) ∂μ‖ ≤ ∫ _y, dist x x' / ε ∂μ :=
        norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          refine (tent_lip hε _ _).trans ?_
          gcongr
          exact abs_dist_sub_le _ _ _)
    _ = 1 / ε * dist x x' := by simp [integral_const]; ring

theorem cfun_ae_const {T : X → X} (hT : Isometry T) (hErg : Ergodic T μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, cfun μ ε x = c := by
  obtain ⟨c, hc⟩ := hErg.ae_eq_const_of_ae_eq_comp_ae (continuous_cfun ε hε).aestronglyMeasurable
    (Eventually.of_forall fun x => cfun_comp hT hErg.toMeasurePreserving ε x)
  refine ⟨c, ?_, hc⟩
  by_contra hcpos
  have hnull : ∀ᵐ x ∂μ, μ (ball x (ε / 2)) = 0 := by
    filter_upwards [hc] with x hx
    have hlow : (μ (ball x (ε / 2))).toReal * (1 / 2) ≤ cfun μ ε x := by
      unfold cfun
      have h1 : ∫ y, (ball x (ε / 2)).indicator (fun _ => (1 / 2 : ℝ)) y ∂μ =
          (μ (ball x (ε / 2))).toReal * (1 / 2) := by
        rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real]
      rw [← h1]
      apply integral_mono ((integrable_const _).indicator measurableSet_ball)
        (integrable_tent ε hε x)
      intro y
      by_cases hy : y ∈ ball x (ε / 2)
      · rw [indicator_of_mem hy]
        apply half_le_tent hε
        rw [mem_ball, dist_comm] at hy
        exact hy.le
      · rw [indicator_of_notMem hy]
        exact tent_nonneg _ _
    have hcx : cfun μ ε x = c := hx
    have h0 : (μ (ball x (ε / 2))).toReal ≤ 0 := by
      have := ENNReal.toReal_nonneg (a := μ (ball x (ε / 2)))
      push Not at hcpos
      nlinarith
    have h0' : (μ (ball x (ε / 2))).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0' with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  have hN : μ {x | μ (ball x (ε / 2)) = 0} = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    exact ⟨ball x (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), hx⟩
  have hNc : μ {x | μ (ball x (ε / 2)) = 0}ᶜ = 0 := by
    rw [ae_iff] at hnull
    exact hnull
  have := measure_union_null hN hNc
  rw [union_compl_self, measure_univ] at this
  exact one_ne_zero this

theorem tendsto_avg (f : X →ᵇ ℂ) (x : X) (εs : ℕ → ℝ) (hεs : ∀ n, 0 < εs n)
    (hεlim : Tendsto εs atTop (𝓝 0)) (c : ℕ → ℝ) (hcpos : ∀ n, 0 < c n)
    (hcx : ∀ n, cfun μ (εs n) x = c n) :
    Tendsto (fun n => Fk μ (εs n) f x / (c n : ℂ)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hηf⟩ := Metric.continuous_iff.1 f.continuous x (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hεlim) η hη
  refine ⟨N, fun n hn => ?_⟩
  have hεn : εs n < η := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hεs n)] at this
    exact this
  have hcn : (c n : ℂ) ≠ 0 := by exact_mod_cast (hcpos n).ne'
  have hint1 : Integrable (fun y => ((tent (εs n) (dist x y) : ℝ) : ℂ) * f y) μ :=
    (f.integrable μ).bdd_mul (continuous_kernel_X (εs n) x).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
        exact tent_le_one (hεs n) dist_nonneg)
  have hint2 : Integrable (fun y => ((tent (εs n) (dist x y) : ℝ) : ℂ) * f x) μ :=
    ((integrable_tent (εs n) (hεs n) x).ofReal).mul_const _
  have hdiff : Fk μ (εs n) f x - (c n : ℂ) * f x =
      ∫ y, ((tent (εs n) (dist x y) : ℝ) : ℂ) * (f y - f x) ∂μ := by
    have hc' : (c n : ℂ) * f x = ∫ y, ((tent (εs n) (dist x y) : ℝ) : ℂ) * f x ∂μ := by
      rw [integral_mul_const, integral_complex_ofReal, ← hcx n]
      rfl
    rw [hc', Fk, ← integral_sub hint1 hint2]
    congr 1; ext y; ring
  have hbound : ‖Fk μ (εs n) f x - (c n : ℂ) * f x‖ ≤ δ / 2 * c n := by
    rw [hdiff]
    calc ‖∫ y, ((tent (εs n) (dist x y) : ℝ) : ℂ) * (f y - f x) ∂μ‖
        ≤ ∫ y, tent (εs n) (dist x y) * (δ / 2) ∂μ :=
          norm_integral_le_of_norm_le ((integrable_tent (εs n) (hεs n) x).mul_const _)
            (Eventually.of_forall fun y => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
              by_cases hy : dist x y < εs n
              · apply mul_le_mul_of_nonneg_left _ (tent_nonneg _ _)
                have := hηf y (by rw [dist_comm]; exact hy.trans hεn)
                rw [← dist_eq_norm]
                exact this.le
              · rw [tent_eq_zero (hεs n) (not_lt.1 hy), zero_mul, zero_mul])
      _ = δ / 2 * c n := by rw [integral_mul_const, ← hcx n]; unfold cfun; ring
  have heq : Fk μ (εs n) f x / (c n : ℂ) - f x =
      (Fk μ (εs n) f x - (c n : ℂ) * f x) / (c n : ℂ) := by
    rw [sub_div, mul_div_cancel_left₀ _ hcn]
  rw [dist_eq_norm, heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos n),
    div_lt_iff₀ (hcpos n)]
  calc ‖Fk μ (εs n) f x - (c n : ℂ) * f x‖ ≤ δ / 2 * c n := hbound
    _ < δ * c n := by nlinarith [hcpos n]


end Spectral

section Final

variable {X : Type} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (K : Set (UniformSpace.Completion X)) [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]
  (π : X → K) (hπ : MeasurePreserving π μ ν)
  (hπι : ∀ᵐ x ∂μ, ((π x : K) : UniformSpace.Completion X) = x)
include hπ hπι

theorem inner_eq_zero_of_Aop {T : X → X} (hT : Isometry T) (hErg : Ergodic T μ) (h : Lp ℂ 2 μ)
    (hA : ∀ ε (hε : 0 < ε), Aop K ν π hπ ε hε h = 0) (f : X →ᵇ ℂ) :
    inner ℂ h (BoundedContinuousFunction.toLp 2 μ ℂ f) = 0 := by
  set εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεsdef
  have hεs : ∀ n, 0 < εs n := fun n => by positivity
  have hεlim : Tendsto εs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose c hcpos hc using fun n => cfun_ae_const hT hErg (εs n) (hεs n)
  set F : Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ f with hFdef
  set w : ℕ → Lp ℂ 2 μ := fun n => Aop K ν π hπ (εs n) (hεs n) F with hwdef
  have hw0 : ∀ n, inner ℂ h (w n) = 0 := fun n => by
    simp only [hwdef]
    rw [← Aop_symm K ν π hπ hπι, hA, inner_zero_left]
  have hF := BoundedContinuousFunction.coeFn_toLp 2 μ ℂ f
  have hwae : ∀ᵐ x ∂μ, ∀ n, w n x = Fk μ (εs n) f x ∧ cfun μ (εs n) x = c n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Aop_ae K ν π hπ hπι (εs n) (hεs n) F, hc n] with x hx hcx
    refine ⟨?_, hcx⟩
    simp only [hwdef]
    rw [hx]
    unfold Fk
    refine integral_congr_ae ?_
    filter_upwards [hF] with y hy
    rw [hy]
  set G : ℕ → X → ℂ := fun n x => (w n x / (c n : ℂ)) * (starRingEnd ℂ) (h x) with hGdef
  have hGint : ∀ n, ∫ x, G n x ∂μ = 0 := by
    intro n
    have h1 : ∫ x, G n x ∂μ = (∫ x, w n x * (starRingEnd ℂ) (h x) ∂μ) / (c n : ℂ) := by
      rw [← integral_div]
      congr 1; ext x; simp only [hGdef]; ring
    have h2 : ∫ x, w n x * (starRingEnd ℂ) (h x) ∂μ = inner ℂ h (w n) := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => (RCLike.inner_apply _ _).symm)
    rw [h1, h2, hw0, zero_div]
  have hhint : Integrable (fun x => ‖f‖ * ‖h x‖) μ :=
    ((Lp.memLp h).integrable one_le_two).norm.const_mul _
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (F := G)
    (f := fun x => f x * (starRingEnd ℂ) (h x)) (fun x => ‖f‖ * ‖h x‖)
    (fun n => ((continuous_id.div_const _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (w n))).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)))
    hhint
    (fun n => by
      filter_upwards [hwae] with x hx
      obtain ⟨hx1, hx2⟩ := hx n
      simp only [hGdef]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos n),
        RCLike.norm_conj, hx1]
      gcongr
      rw [div_le_iff₀ (hcpos n)]
      unfold Fk
      calc ‖∫ y, ((tent (εs n) (dist x y) : ℝ) : ℂ) * f y ∂μ‖
          ≤ ∫ y, tent (εs n) (dist x y) * ‖f‖ ∂μ :=
            norm_integral_le_of_norm_le ((integrable_tent (εs n) (hεs n) x).mul_const _)
              (Eventually.of_forall fun y => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
                exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (tent_nonneg _ _))
        _ = ‖f‖ * c n := by rw [integral_mul_const, ← hx2]; unfold cfun; ring)
    (by
      filter_upwards [hwae] with x hx
      have := tendsto_avg f x εs hεs hεlim c hcpos (fun n => (hx n).2)
      refine (this.congr fun n => ?_).mul_const _
      rw [(hx n).1])
  have hzero : ∫ x, f x * (starRingEnd ℂ) (h x) ∂μ = 0 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [hGint]
    exact tendsto_const_nhds
  rw [L2.inner_def, ← hzero]
  refine integral_congr_ae ?_
  filter_upwards [hF] with x hx
  rw [RCLike.inner_apply, hx]

theorem discrete_spectrum {T : X → X} (hT : Isometry T) (hErg : Ergodic T μ) :
    OMA.S_mo_121036.HasDiscreteSpectrum hErg.toMeasurePreserving := by
  set hmp := hErg.toMeasurePreserving with hmpdef
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (Lp.compMeasurePreservingₗᵢ ℂ T hmp).toContinuousLinearMap
  have hU : ∀ v, ‖U v‖ = ‖v‖ := fun v => (Lp.compMeasurePreservingₗᵢ ℂ T hmp).norm_map v
  unfold OMA.S_mo_121036.HasDiscreteSpectrum
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  have hperp : ∀ v, (∃ α : ℂ, U v = α • v) → inner ℂ v h = 0 := by
    intro v hv
    exact (Submodule.mem_orthogonal _ _).1 hh v (Submodule.subset_span hv)
  have hA : ∀ ε (hε : 0 < ε), Aop K ν π hπ ε hε h = 0 := by
    intro ε hε
    exact abstract_kill U (Aop K ν π hπ ε hε) hU (Aop_compact K ν π hπ hπι ε hε)
      (fun g g' => Aop_symm K ν π hπ hπι ε hε g g')
      (fun g => Aop_comm K ν π hπ hπι hT hmp ε hε g) h hperp
  have hall : ∀ v : Lp ℂ 2 μ, inner ℂ h v = 0 := by
    intro v
    refine (Lp.boundedContinuousFunction_dense ℂ μ (p := 2) (by norm_num)).induction
      (P := fun v => inner ℂ h v = 0) ?_ ?_ v
    · intro v hv
      have hv' : v ∈ (BoundedContinuousFunction.toLp 2 μ ℂ :
          (X →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ).range.toAddSubgroup := by
        rw [BoundedContinuousFunction.range_toLp]; exact hv
      obtain ⟨f, rfl⟩ := hv'
      exact inner_eq_zero_of_Aop K ν π hπ hπι hT hErg h hA f
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact inner_self_eq_zero.1 (hall h)

end Final

theorem solution_main :
    ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X) (_ : Isometry T) (hErg : Ergodic T μ),
      OMA.S_mo_121036.HasDiscreteSpectrum hErg.toMeasurePreserving ∧
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
        (_ : MeasurableSpace K) (_ : BorelSpace K)
        (ν : Measure K) (_ : IsProbabilityMeasure ν)
        (R : K → K),
        Isometry R ∧ Function.Surjective R ∧
        (∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) ∧
        ∃ (π : X → K) (S : Set X),
          MeasurableSet S ∧ μ Sᶜ = 0 ∧
          MeasurePreserving π μ ν ∧
          Set.InjOn π S ∧
          (∀ x ∈ S, π (T x) = R (π x)) ∧
          (∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) := by
  intro X _ _ _ _ μ _ T hT hErg
  obtain ⟨K, x0, hKc, hx0K, hTK, hKnull, hmin⟩ := exists_model hT hErg
  set ι : X → UniformSpace.Completion X := (↑) with hιdef
  have hιc : Continuous ι := UniformSpace.Completion.continuous_coe X
  have hιm : Measurable ι := hιc.measurable
  set Th := UniformSpace.Completion.map T with hThdef
  have hThiso : Isometry Th := hT.completion_map
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set μh : Measure (UniformSpace.Completion X) := μ.map ι with hμhdef
  have hμhK : μh K = 1 := by
    have h1 : μh univ = 1 := by
      rw [hμhdef, Measure.map_apply hιm MeasurableSet.univ, preimage_univ, measure_univ]
    rw [← h1, ← measure_add_measure_compl hKm, hKnull, add_zero]
  let ν : Measure K := Measure.comap Subtype.val μh
  have hνapply : ∀ F : Set K, ν F = μh (Subtype.val '' F) := fun F =>
    comap_subtype_coe_apply hKm μh F
  have hνprob : IsProbabilityMeasure ν :=
    ⟨by rw [hνapply, image_univ, Subtype.range_coe, hμhK]⟩
  let R : K → K := fun z => ⟨Th z, hTK z z.2⟩
  have hRiso : Isometry R := Isometry.of_dist_eq fun a b => by
    simp only [R, Subtype.dist_eq]; exact hThiso.dist_eq _ _
  have hRsurj : Function.Surjective R := isometry_surjective_of_compact hRiso
  have hRiter : ∀ n (w : K), ((R^[n] w : K) : UniformSpace.Completion X) = Th^[n] w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hRmin : ∀ y : K, DenseRange (fun n : ℕ => R^[n] y) := by
    intro y
    rw [Metric.denseRange_iff]
    intro z r hr
    obtain ⟨n, hn⟩ := hmin y y.2 z z.2 r hr
    exact ⟨n, by rw [Subtype.dist_eq, hRiter]; exact hn⟩
  set S : Set X := ι ⁻¹' K with hSdef
  have hSm : MeasurableSet S := hιm hKm
  have hSnull : μ Sᶜ = 0 := by
    rw [hSdef, ← preimage_compl, ← Measure.map_apply hιm hKm.compl]
    exact hKnull
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff]
    exact hSnull
  classical
  let proj : X → UniformSpace.Completion X := fun x => if ι x ∈ K then ι x else ι x0
  have hproj : ∀ x, proj x ∈ K := fun x => by
    by_cases h : ι x ∈ K
    · simp [proj, h]
    · simpa [proj, h] using hx0K
  let π : X → K := fun x => ⟨proj x, hproj x⟩
  have hπS : ∀ x ∈ S, (π x : UniformSpace.Completion X) = ι x := fun x hx => by
    have hx' : ι x ∈ K := hx
    simp only [π, proj, hx', if_true]
  have hπm : Measurable π :=
    (Measurable.ite (p := fun x => ι x ∈ K) hSm hιm measurable_const).subtype_mk
  have hπmp : MeasurePreserving π μ ν := by
    refine ⟨hπm, ?_⟩
    ext F hF
    rw [Measure.map_apply hπm hF, hνapply, hμhdef,
      Measure.map_apply hιm (hKm.subtype_image hF)]
    apply measure_congr
    filter_upwards [hSae] with x hx
    have h1 : (π x : UniformSpace.Completion X) = ι x := hπS x hx
    apply propext
    change π x ∈ F ↔ ι x ∈ Subtype.val '' F
    constructor
    · intro hxF
      exact ⟨π x, hxF, h1⟩
    · rintro ⟨w, hwF, hw⟩
      have : w = π x := Subtype.ext (by rw [hw, h1])
      rwa [← this]
  have hπι : ∀ᵐ x ∂μ, ((π x : K) : UniformSpace.Completion X) = x := by
    filter_upwards [hSae] with x hx
    exact hπS x hx
  refine ⟨discrete_spectrum K ν π hπmp hπι hT hErg, K, inferInstance, inferInstance,
    inferInstance, inferInstance, ν, hνprob, R, hRiso, hRsurj, hRmin, π, S, hSm, hSnull, hπmp,
    ?_, ?_, ?_⟩
  · intro x hx x' hx' hxx'
    apply UniformSpace.Completion.coe_isometry.injective
    change ι x = ι x'
    rw [← hπS x hx, ← hπS x' hx', hxx']
  · intro x hx
    have hTx : T x ∈ S := by
      change ι (T x) ∈ K
      have : ι (T x) = Th (ι x) := (UniformSpace.Completion.map_coe hT.uniformContinuous x).symm
      rw [this]
      exact hTK _ hx
    apply Subtype.ext
    rw [hπS _ hTx]
    change ι (T x) = Th (π x : UniformSpace.Completion X)
    rw [hπS x hx]
    exact (UniformSpace.Completion.map_coe hT.uniformContinuous x).symm
  · intro E hE
    have hcomap : (borel (UniformSpace.Completion X)).comap ι = ‹MeasurableSpace X› := by
      rw [← borel_comap, ← (UniformSpace.Completion.isUniformInducing_coe X).isInducing.eq_induced,
        ‹BorelSpace X›.measurable_eq]
    have hE' : MeasurableSet[(borel (UniformSpace.Completion X)).comap ι] E := by
      rw [hcomap]; exact hE
    obtain ⟨s', hs', hs'E⟩ := hE'
    refine ⟨Subtype.val ⁻¹' s', measurable_subtype_coe hs', ?_⟩
    filter_upwards [hSae] with x hx
    apply propext
    change x ∈ E ↔ (π x : UniformSpace.Completion X) ∈ s'
    rw [hπS x hx, ← hs'E]
    rfl

end MO121036

theorem OMA.solution : type_of% @OMA.S_mo_121036.main := MO121036.solution_main
