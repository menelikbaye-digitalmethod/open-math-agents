import OMAStatements.S_mo_496093
import Mathlib

namespace OMA.Mo496093Proof

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

section InversionNull

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

/-- On any compact set `K`, the inverted Haar measure `μ.inv` of an open subset `U ⊆ K` is
bounded by a finite constant multiple of `μ U`. -/
private lemma measure_inv_le_of_isOpen_subset_isCompact [μ.Regular]
    {K : Set G} (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ U : Set G, IsOpen U → U ⊆ K → μ.inv U ≤ c * μ U := by
  let ν : Measure G := μ.inv
  have : ν.IsMulRightInvariant := inferInstance
  have : ν.IsOpenPosMeasure := ⟨fun U hU hUne => by
    have hpre : IsOpen (Inv.inv ⁻¹' U) := hU.preimage continuous_inv
    have hne : (Inv.inv ⁻¹' U).Nonempty := (Homeomorph.inv G).surjective.nonempty_preimage.mpr hUne
    have hpos : 0 < μ (Inv.inv ⁻¹' U) := hpre.measure_pos μ hne
    change μ.inv U ≠ 0
    rw [Measure.inv, Measure.map_apply continuous_inv.measurable hU.measurableSet]
    exact hpos.ne'⟩
  have : ν.Regular := Measure.Regular.map (Homeomorph.inv G)
  obtain ⟨⟨g, hg_cont⟩, hg_supp, hg_nonneg, hg_one⟩ :
      ∃ g : C(G, ℝ), HasCompactSupport g ∧ 0 ≤ g ∧ g 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  have hIg_pos : 0 < ∫ x, g x ∂μ :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hg_supp hg_nonneg hg_one
  let D : G → ℝ := fun x => ∫ y, g (y⁻¹ * x) ∂ν
  have hD_cont : Continuous D := continuous_integral_apply_inv_mul hg_cont hg_supp
  have hD_pos : ∀ x, 0 < D x := fun x => by
    have hcont : Continuous (fun y => g (y⁻¹ * x)) := by fun_prop
    refine (integral_pos_iff_support_of_nonneg (fun y => hg_nonneg (y⁻¹ * x)) ?_).2 ?_
    · exact hcont.integrable_of_hasCompactSupport
        (hg_supp.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight x)))
    · exact hcont.isOpen_support.measure_pos ν ⟨x * 1⁻¹, by simpa using hg_one⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ K, D y ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hKne hD_cont.continuousOn
      exact ⟨D y₀, fun y hy => hy₀ hy⟩
    · refine ⟨1, fun y hy => False.elim (hKne ⟨y, hy⟩)⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'_bound : ∀ y ∈ K, D y ≤ M' := fun y hy => (hM y hy).trans (le_max_left M 1)
  refine ⟨ENNReal.ofReal (M' / ∫ x, g x ∂μ), ENNReal.ofReal_ne_top, fun U hU hUK => ?_⟩
  have hμU_lt : μ U < ⊤ := (measure_mono hUK).trans_lt hK.measure_lt_top
  change ν U ≤ ENNReal.ofReal (M' / ∫ x, g x ∂μ) * μ U
  rw [Measure.Regular.innerRegular.measure_eq_iSup hU]
  refine iSup₂_le fun C hCU => iSup_le fun hC => ?_
  have hνC_lt : ν C < ⊤ := hC.measure_lt_top
  obtain ⟨u, huC, huU, hu01⟩ :=
    exists_continuous_zero_one_of_isCompact hC hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hCU)
  let f : G → ℝ := fun x => 1 - u x
  have hf_cont : Continuous f := continuous_const.sub u.continuous
  have hfC : ∀ x ∈ C, f x = 1 := fun x hx => by simp [f, huC hx]
  have hfU : ∀ x ∉ U, f x = 0 := fun x hx => by simp [f, huU hx]
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    constructor <;> linarith [(hu01 x).1, (hu01 x).2]
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.intro hK fun x hx => ?_
    exact hfU x (fun hxU => hx (hUK hxU))
  have hf_int_ν : Integrable f ν := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hf_int_μ : Integrable f μ := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hcombo : ∫ x, f x ∂μ = (∫ y, f y * (D y)⁻¹ ∂ν) * ∫ x, g x ∂μ :=
    Measure.integral_isMulLeftInvariant_isMulRightInvariant_combo
      hf_cont hf_supp hg_cont hg_supp hg_nonneg hg_one
  have hfD_cont : Continuous (fun y => f y * (D y)⁻¹) :=
    hf_cont.mul (hD_cont.inv₀ fun y => (hD_pos y).ne')
  have hfD_supp : HasCompactSupport (fun y => f y * (D y)⁻¹) := hf_supp.mul_right
  have hfD_int_ν : Integrable (fun y => f y * (D y)⁻¹) ν :=
    hfD_cont.integrable_of_hasCompactSupport hfD_supp
  have hC_le : ν.real C ≤ ∫ y, f y ∂ν := by
    have h1 : ∫ y, C.indicator (fun _ => (1 : ℝ)) y ∂ν = ν.real C := by
      simp [integral_indicator hC.isClosed.measurableSet]
    rw [← h1]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
      hf_int_ν (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ C
    · simp [hy, hfC y hy]
    · simp [hy, (hf01 y).1]
  have hf_le_M : ∫ y, f y ∂ν ≤ M' * ∫ y, f y * (D y)⁻¹ ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hf_int_ν (hfD_int_ν.const_mul M') fun y => ?_
    by_cases hyU : y ∈ U
    · have hDy_pos : 0 < D y := hD_pos y
      have hDy_le : D y ≤ M' := hM'_bound y (hUK hyU)
      have h1 : 1 ≤ M' * (D y)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hDy_pos]
        exact hDy_le
      have hf_nn : 0 ≤ f y := (hf01 y).1
      calc f y = f y * 1 := (mul_one _).symm
        _ ≤ f y * (M' * (D y)⁻¹) := mul_le_mul_of_nonneg_left h1 hf_nn
        _ = M' * (f y * (D y)⁻¹) := by ring
    · simp [hfU y hyU]
  have hf_le_U : ∫ x, f x ∂μ ≤ μ.real U := by
    have h1 : ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real U := by
      simp [integral_indicator hU.measurableSet]
    rw [← h1]
    have hU_int : Integrable (U.indicator (fun _ => (1 : ℝ))) μ :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hμU_lt.ne)).integrable_indicator hU.measurableSet
    refine integral_mono hf_int_μ hU_int fun x => ?_
    by_cases hx : x ∈ U
    · simp [hx, (hf01 x).2]
    · simp [hx, hfU x hx]
  have hreal : ν.real C ≤ (M' / ∫ x, g x ∂μ) * μ.real U := by
    have hstep : ∫ y, f y * (D y)⁻¹ ∂ν = (∫ x, f x ∂μ) / ∫ x, g x ∂μ := by
      rw [hcombo, mul_div_cancel_right₀ _ hIg_pos.ne']
    calc ν.real C ≤ ∫ y, f y ∂ν := hC_le
      _ ≤ M' * ∫ y, f y * (D y)⁻¹ ∂ν := hf_le_M
      _ = M' * ((∫ x, f x ∂μ) / ∫ x, g x ∂μ) := by rw [hstep]
      _ = (M' / ∫ x, g x ∂μ) * ∫ x, f x ∂μ := by ring
      _ ≤ (M' / ∫ x, g x ∂μ) * μ.real U :=
          mul_le_mul_of_nonneg_left hf_le_U (div_nonneg hM'_pos.le hIg_pos.le)
  have hC_eq : ν C = ENNReal.ofReal (ν.real C) := (ENNReal.ofReal_toReal hνC_lt.ne).symm
  have hU_eq : μ U = ENNReal.ofReal (μ.real U) := (ENNReal.ofReal_toReal hμU_lt.ne).symm
  rw [hC_eq, hU_eq, ← ENNReal.ofReal_mul (div_nonneg hM'_pos.le hIg_pos.le)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measure_inv_eq_zero_of_subset_isCompact [μ.Regular]
    {K N : Set G} (hK : IsCompact K) (hNK : N ⊆ K) (hμN : μ N = 0) :
    μ.inv N = 0 := by
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨c, hc_top, hc⟩ := measure_inv_le_of_isOpen_subset_isCompact (μ := μ) hK'
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  by_cases hc0 : c = 0
  · obtain ⟨V, hNV, hVo, _⟩ := N.exists_isOpen_lt_of_lt (μ := μ) 1 (by rw [hμN]; exact zero_lt_one)
    have hUsub : V ∩ interior K' ⊆ K' := inter_subset_right.trans interior_subset
    have hNU : N ⊆ V ∩ interior K' := subset_inter hNV (hNK.trans hKK')
    calc μ.inv N ≤ μ.inv (V ∩ interior K') := measure_mono hNU
      _ ≤ c * μ (V ∩ interior K') := hc _ (hVo.inter isOpen_interior) hUsub
      _ = 0 := by simp [hc0]
      _ ≤ ε := zero_le
  · have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / c :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hc_top
    obtain ⟨V, hNV, hVo, hμV⟩ := N.exists_isOpen_lt_of_lt (μ := μ) ((ε : ℝ≥0∞) / c) (by rw [hμN]; exact hδ)
    have hUsub : V ∩ interior K' ⊆ K' := inter_subset_right.trans interior_subset
    have hNU : N ⊆ V ∩ interior K' := subset_inter hNV (hNK.trans hKK')
    calc μ.inv N ≤ μ.inv (V ∩ interior K') := measure_mono hNU
      _ ≤ c * μ (V ∩ interior K') := hc _ (hVo.inter isOpen_interior) hUsub
      _ ≤ c * μ V := by gcongr; exact inter_subset_left
      _ ≤ c * ((ε : ℝ≥0∞) / c) := by gcongr
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hc0 hc_top

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_open_sigmaCompact_subgroup :
    ∃ (H : Subgroup G) (K : ℕ → Set G),
      IsOpen (H : Set G) ∧ (∀ n, IsCompact (K n)) ∧ (H : Set G) ⊆ ⋃ n, K n := by
  obtain ⟨V, hVc, hV1⟩ := exists_compact_mem_nhds (1 : G)
  let V₀ : Set G := V ∪ V⁻¹
  have hV₀c : IsCompact V₀ := hVc.union hVc.inv
  have hV₀1 : V₀ ∈ 𝓝 (1 : G) := Filter.mem_of_superset hV1 subset_union_left
  let K : ℕ → Set G := fun n => Nat.rec ({1} : Set G) (fun _ s => V₀ * s) n
  have hKc : ∀ n, IsCompact (K n) := fun n => by
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact hV₀c.mul ih
  let H : Subgroup G := Subgroup.closure V₀
  have hHopen : IsOpen (H : Set G) :=
    Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset hV₀1 Subgroup.subset_closure)
  have hV₀inv : ∀ v ∈ V₀, v⁻¹ ∈ V₀ := by
    rintro v (hv | hv)
    · exact Or.inr (by simpa using hv)
    · exact Or.inl (by simpa using hv)
  have hK_mul_right : ∀ k x y, x ∈ K k → y ∈ V₀ → x * y ∈ K (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy
      have hx1 : x = 1 := hx
      subst hx1
      exact ⟨y, hy, 1, rfl, by simp⟩
    | succ k ih =>
      intro x y hx hy
      obtain ⟨v, hv, x', hx', rfl⟩ := hx
      exact ⟨v, hv, x' * y, ih x' y hx' hy, (mul_assoc v x' y).symm⟩
  have hHsub : (H : Set G) ⊆ ⋃ n, K n := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      exact mem_iUnion.mpr ⟨1, ⟨y, hy, 1, rfl, mul_one y⟩⟩
    | one =>
      exact mem_iUnion.mpr ⟨0, rfl⟩
    | mul a b ha_mem hb_mem ha hb =>
      obtain ⟨m, hm⟩ := mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := mem_iUnion.mp hb
      refine mem_iUnion.mpr ⟨m + n, ?_⟩
      clear ha_mem hb_mem ha hb
      induction m generalizing a with
      | zero =>
        simp only [Nat.zero_add]
        have ha1 : a = 1 := hm
        simpa [ha1] using hn
      | succ m ihm =>
        obtain ⟨v, hv, a', ha', rfl⟩ := hm
        have hmul : a' * b ∈ K (m + n) := ihm a' ha'
        rw [Nat.succ_add]
        exact ⟨v, hv, a' * b, hmul, (mul_assoc v a' b).symm⟩
    | inv a ha_mem ha =>
      obtain ⟨m, hm⟩ := mem_iUnion.mp ha
      refine mem_iUnion.mpr ⟨m, ?_⟩
      clear ha_mem ha
      induction m generalizing a with
      | zero =>
        have ha1 : a = 1 := hm
        simpa [ha1] using (show (1 : G) ∈ K 0 from rfl)
      | succ m ihm =>
        obtain ⟨v, hv, a', ha', rfl⟩ := hm
        rw [mul_inv_rev]
        exact hK_mul_right m a'⁻¹ v⁻¹ (ihm a' ha') (hV₀inv v hv)
  exact ⟨H, K, hHopen, hKc, hHsub⟩

private lemma measure_inv_eq_zero_of_eq_zero [μ.Regular]
    {N : Set G} (hμN : μ N = 0) : μ.inv N = 0 := by
  obtain ⟨W, hNW, hWo, hμW⟩ := N.exists_isOpen_lt_of_lt (μ := μ) 1 (by rw [hμN]; exact zero_lt_one)
  obtain ⟨H, K, hHopen, hKc, hHsub⟩ := exists_open_sigmaCompact_subgroup (G := G)
  let coset : G ⧸ H → Set G := fun q => QuotientGroup.mk ⁻¹' {q}
  have hcoset_open : ∀ q, IsOpen (coset q) := fun q => by
    refine Quotient.inductionOn' q fun g => ?_
    have heq : coset (QuotientGroup.mk g) = (g * ·) '' (H : Set G) := by
      ext x
      simp only [coset, mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_image, SetLike.mem_coe]
      constructor
      · intro hx
        refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
        simpa using H.inv_mem hx
      · rintro ⟨h, hh, rfl⟩
        simpa using H.inv_mem hh
    rw [heq]
    exact (Homeomorph.mulLeft g).isOpenMap _ hHopen
  let A : G ⧸ H → Set G := fun q => W ∩ coset q
  have hA_disj : Pairwise fun q₁ q₂ => Disjoint (A q₁) (A q₂) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  let I : Set (G ⧸ H) := {q | (A q).Nonempty}
  have hI_count : I.Countable := by
    let In : ℕ → Set (G ⧸ H) := fun n => {q | (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ μ (A q)}
    have hI_eq : I ⊆ ⋃ n : ℕ, In n := by
      intro q hq
      have hpos : 0 < μ (A q) := (hWo.inter (hcoset_open q)).measure_pos μ hq
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      refine mem_iUnion.mpr ⟨n, ?_⟩
      show (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ μ (A q)
      rw [one_div]
      exact (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le
    refine (countable_iUnion fun n => ?_).mono hI_eq
    refine Set.Finite.countable ?_
    by_contra hinf
    have hInf : (In n).Infinite := hinf
    obtain ⟨s, hsI, hscard⟩ := hInf.exists_subset_card_eq (n + 2)
    have hdisj_s : (s : Set (G ⧸ H)).PairwiseDisjoint A := fun q₁ _ q₂ _ hne => hA_disj hne
    have hsum_le : ∑ q ∈ s, μ (A q) ≤ μ W := by
      rw [← measure_biUnion_finset hdisj_s (fun q _ => (hWo.inter (hcoset_open q)).measurableSet)]
      exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    have hlow : ((n + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) ≤ ∑ q ∈ s, μ (A q) := by
      calc ((n + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1))
          = ∑ _q ∈ s, ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) := by
            rw [Finset.sum_const, hscard, nsmul_eq_mul]
        _ ≤ ∑ q ∈ s, μ (A q) := Finset.sum_le_sum fun q hq => hsI hq
    have hgt1 : (1 : ℝ≥0∞) < ((n + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) := by
      have hne0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
      have hne_top : ((n : ℝ≥0∞) + 1) ≠ ⊤ := by simp
      rw [mul_one_div, ENNReal.lt_div_iff_mul_lt (Or.inl hne0) (Or.inl hne_top), one_mul]
      norm_cast
      omega
    exact not_lt_of_ge (hlow.trans hsum_le) (hμW.trans hgt1)
  have hN_sub : N ⊆ ⋃ q ∈ I, ⋃ n : ℕ, (Quotient.out q * ·) '' K n := by
    intro x hx
    have hxW : x ∈ W := hNW hx
    have hqI : QuotientGroup.mk x ∈ I := ⟨x, hxW, rfl⟩
    refine mem_iUnion₂.mpr ⟨QuotientGroup.mk x, hqI, ?_⟩
    have hrel : (Quotient.out (QuotientGroup.mk (s := H) x))⁻¹ * x ∈ H := by
      have heq : QuotientGroup.mk (s := H) (Quotient.out (QuotientGroup.mk (s := H) x)) =
          QuotientGroup.mk (s := H) x := Quotient.out_eq _
      exact QuotientGroup.eq.mp heq
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hHsub hrel)
    exact mem_iUnion.mpr ⟨n, (Quotient.out (QuotientGroup.mk (s := H) x))⁻¹ * x, hn,
      mul_inv_cancel_left _ _⟩
  have : Countable I := hI_count.to_subtype
  have hsub' : N ⊆ ⋃ p : I × ℕ, N ∩ (Quotient.out p.1.1 * ·) '' K p.2 := by
    intro x hx
    obtain ⟨q, hq, hx'⟩ := mem_iUnion₂.mp (hN_sub hx)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨(⟨q, hq⟩, n), hx, hn⟩
  refine measure_mono_null hsub' (measure_iUnion_null fun p => ?_)
  exact measure_inv_eq_zero_of_subset_isCompact
    ((hKc p.2).image (continuous_const_mul _)) inter_subset_right
    (measure_mono_null inter_subset_left hμN)

private lemma ae_inv_mul_of_ae [μ.Regular] {P : G → Prop}
    (hP : ∀ᵐ z ∂μ, P z) (x : G) : ∀ᵐ y ∂μ, P (y⁻¹ * x) := by
  have hnull : μ {z | ¬ P z} = 0 := hP
  obtain ⟨M, hsub, hMm, hμM⟩ := exists_measurable_superset_of_null hnull
  have hμMinv : μ (Inv.inv ⁻¹' M) = 0 := by
    have h1 : μ.inv M = 0 := measure_inv_eq_zero_of_eq_zero hμM
    rwa [Measure.inv, Measure.map_apply continuous_inv.measurable hMm] at h1
  have hμshift : μ ((fun y => y⁻¹ * x) ⁻¹' M) = 0 := by
    have heq : (fun y => y⁻¹ * x) ⁻¹' M = (fun y => x⁻¹ * y) ⁻¹' (Inv.inv ⁻¹' M) := by
      ext y
      simp only [mem_preimage, mul_inv_rev, inv_inv]
    rw [heq, measure_preimage_mul μ x⁻¹]
    exact hμMinv
  rw [ae_iff]
  exact measure_mono_null (fun y (hy : ¬ P (y⁻¹ * x)) => @hsub (y⁻¹ * x) hy) hμshift

end InversionNull

section LpSummable

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

private lemma coeFn_finset_sum {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (f : ι → Lp ℝ p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x => ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma lp_norm_abs {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) : ‖|f|‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (Lp.coeFn_abs f)]
  exact eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by
    simp [Real.enorm_eq_ofReal_abs])

/-- Given a sequence `u : ℕ → Lp ℝ p μ` with `‖u k‖ ≤ (1/2)^k`, there exists a nonnegative
`F₀ : Lp ℝ p μ` dominating `|u k|` a.e. for all `k`, and `u k x → 0` for a.e. `x`. -/
private lemma exists_ae_bound_and_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ℕ → Lp ℝ p μ) (hu : ∀ k, ‖u k‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ F₀ : Lp ℝ p μ, (∀ᵐ x ∂μ, 0 ≤ F₀ x) ∧
      (∀ᵐ x ∂μ, (∀ k, |u k x| ≤ F₀ x) ∧ Tendsto (fun k => u k x) atTop (𝓝 0)) := by
  let v : ℕ → Lp ℝ p μ := fun k => |u k|
  have hv_norm : ∀ k, ‖v k‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    change ‖|u k|‖ ≤ _
    rw [lp_norm_abs]
    exact hu k
  have hv_summable : Summable v :=
    Summable.of_norm_bounded (summable_geometric_two) hv_norm
  let F₀ : Lp ℝ p μ := ∑' k, v k
  have hv_nonneg : ∀ k, (0 : Lp ℝ p μ) ≤ v k := fun k => abs_nonneg (u k)
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, v k ≤ F₀ := fun N => by
    have htend : Tendsto (fun M => ∑ k ∈ Finset.range M, v k) atTop (𝓝 F₀) :=
      hv_summable.hasSum.tendsto_sum_nat
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun M hNM => by
      have hsub : ∑ k ∈ Finset.range M, v k - ∑ k ∈ Finset.range N, v k =
          ∑ k ∈ Finset.Ico N M, v k := by
        rw [Finset.sum_Ico_eq_sub _ hNM]
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico N M, v k :=
        Finset.sum_nonneg fun k _ => hv_nonneg k
      rw [← hsub] at hnn
      exact sub_nonneg.mp hnn⟩)
  have hF₀_nn : ∀ᵐ x ∂μ, 0 ≤ F₀ x := by
    have h0 : (0 : Lp ℝ p μ) ≤ F₀ := by simpa using hsum_le 0
    exact (Lp.coeFn_nonneg F₀).mpr h0
  have hsum_ae : ∀ N : ℕ, ∀ᵐ x ∂μ, ∑ k ∈ Finset.range N, |u k x| ≤ F₀ x := fun N => by
    have h1 : (∑ k ∈ Finset.range N, v k : Lp ℝ p μ) ≤ᵐ[μ] F₀ :=
      (Lp.coeFn_le _ _).mpr (hsum_le N)
    have h2 : ⇑(∑ k ∈ Finset.range N, v k) =ᵐ[μ] fun x => ∑ k ∈ Finset.range N, |u k x| := by
      have hcoe := coeFn_finset_sum (Finset.range N) v
      have habs : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range N, (v k) x = |u k x| :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => Lp.coeFn_abs (u k)
      filter_upwards [hcoe, habs] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun k hk => hx2 k hk
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx2]
    exact hx1
  refine ⟨F₀, hF₀_nn, ?_⟩
  filter_upwards [ae_all_iff.mpr hsum_ae] with x hx
  have hsumm : Summable (fun k => |u k x|) :=
    summable_of_sum_range_le (fun k => abs_nonneg _) hx
  refine ⟨fun k => ?_, ?_⟩
  · calc |u k x| ≤ ∑ j ∈ Finset.range (k + 1), |u j x| :=
        Finset.single_le_sum (f := fun j => |u j x|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      _ ≤ F₀ x := hx (k + 1)
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsumm.tendsto_atTop_zero)

private lemma exists_subseq_norm_le {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ‖x (φ k) - a‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖x n - a‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨N, hN⟩ := hx ((1 / 2 : ℝ) ^ k) hpos
    exact ⟨N, fun n hn => by rw [← dist_eq_norm]; exact (hN n hn).le⟩
  choose N hN using hstep
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hbound : ∀ k, ‖x (φ k) - a‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    cases k with
    | zero => exact hN 0 (N 0) le_rfl
    | succ k => exact hN (k + 1) _ (le_max_right _ _)
  exact ⟨φ, hmono, hbound⟩

end LpSummable

section BoundedBilinear

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

private lemma conv_congr_ae [μ.Regular] {f f' g g' : G → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (x : G) :
    OMA.S_mo_496093.conv μ f g x = OMA.S_mo_496093.conv μ f' g' x := by
  refine integral_congr_ae ?_
  filter_upwards [hf, ae_inv_mul_of_ae hg x] with y hyf hyg
  rw [hyf, hyg]

private lemma exists_conv_norm_bound [μ.Regular] {p : ℝ≥0∞} (hp : 1 < p)
    (hconv : ∀ f g : G → ℝ, MemLp f p μ → MemLp g 2 μ →
      (∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ) ∧
      MemLp (OMA.S_mo_496093.conv μ f g) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : G → ℝ), MemLp f p μ → MemLp g 2 μ →
      eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ ≤
        ENNReal.ofReal C * eLpNorm f p μ * eLpNorm g 2 μ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let convLp : Lp ℝ p μ → Lp ℝ 2 μ → Lp ℝ 2 μ := fun f g =>
    (hconv f g (Lp.memLp f) (Lp.memLp g)).2.toLp (OMA.S_mo_496093.conv μ f g)
  have hconvLp_coe : ∀ f g, ⇑(convLp f g) =ᵐ[μ] OMA.S_mo_496093.conv μ f g := fun f g =>
    MemLp.coeFn_toLp _
  have hconvLp_add_right : ∀ f g₁ g₂, convLp f (g₁ + g₂) = convLp f g₁ + convLp f g₂ := by
    intro f g₁ g₂
    apply Lp.ext
    filter_upwards [hconvLp_coe f (g₁ + g₂), Lp.coeFn_add (convLp f g₁) (convLp f g₂),
      hconvLp_coe f g₁, hconvLp_coe f g₂,
      (hconv f g₁ (Lp.memLp f) (Lp.memLp g₁)).1,
      (hconv f g₂ (Lp.memLp f) (Lp.memLp g₂)).1] with x hx12 hxadd hx1 hx2 hint1 hint2
    rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
    calc OMA.S_mo_496093.conv μ f (g₁ + g₂ : Lp ℝ 2 μ) x
        = OMA.S_mo_496093.conv μ f (fun z => g₁ z + g₂ z) x :=
          conv_congr_ae EventuallyEq.rfl (Lp.coeFn_add g₁ g₂) x
      _ = ∫ y, (f y * g₁ (y⁻¹ * x) + f y * g₂ (y⁻¹ * x)) ∂μ := by
          simp only [OMA.S_mo_496093.conv, mul_add]
      _ = OMA.S_mo_496093.conv μ f g₁ x + OMA.S_mo_496093.conv μ f g₂ x :=
          integral_add hint1 hint2
  have hconvLp_smul_right : ∀ (f : Lp ℝ p μ) (c : ℝ) (g : Lp ℝ 2 μ),
      convLp f (c • g) = c • convLp f g := by
    intro f c g
    apply Lp.ext
    filter_upwards [hconvLp_coe f (c • g), Lp.coeFn_smul c (convLp f g),
      hconvLp_coe f g] with x hxc hxsmul hxg
    rw [hxc, hxsmul, Pi.smul_apply, smul_eq_mul, hxg]
    calc OMA.S_mo_496093.conv μ f (c • g : Lp ℝ 2 μ) x
        = OMA.S_mo_496093.conv μ f (fun z => c * g z) x :=
          conv_congr_ae EventuallyEq.rfl (Lp.coeFn_smul c g) x
      _ = ∫ y, c * (f y * g (y⁻¹ * x)) ∂μ := by
          simp only [OMA.S_mo_496093.conv]; congr 1; ext y; ring
      _ = c * OMA.S_mo_496093.conv μ f g x := integral_const_mul c _
  have hconvLp_add_left : ∀ f₁ f₂ g, convLp (f₁ + f₂) g = convLp f₁ g + convLp f₂ g := by
    intro f₁ f₂ g
    apply Lp.ext
    filter_upwards [hconvLp_coe (f₁ + f₂) g, Lp.coeFn_add (convLp f₁ g) (convLp f₂ g),
      hconvLp_coe f₁ g, hconvLp_coe f₂ g,
      (hconv f₁ g (Lp.memLp f₁) (Lp.memLp g)).1,
      (hconv f₂ g (Lp.memLp f₂) (Lp.memLp g)).1] with x hx12 hxadd hx1 hx2 hint1 hint2
    rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
    calc OMA.S_mo_496093.conv μ (f₁ + f₂ : Lp ℝ p μ) g x
        = OMA.S_mo_496093.conv μ (fun y => f₁ y + f₂ y) g x :=
          conv_congr_ae (Lp.coeFn_add f₁ f₂) EventuallyEq.rfl x
      _ = ∫ y, (f₁ y * g (y⁻¹ * x) + f₂ y * g (y⁻¹ * x)) ∂μ := by
          simp only [OMA.S_mo_496093.conv, add_mul]
      _ = OMA.S_mo_496093.conv μ f₁ g x + OMA.S_mo_496093.conv μ f₂ g x :=
          integral_add hint1 hint2
  have hconvLp_smul_left : ∀ (c : ℝ) (f : Lp ℝ p μ) (g : Lp ℝ 2 μ),
      convLp (c • f) g = c • convLp f g := by
    intro c f g
    apply Lp.ext
    filter_upwards [hconvLp_coe (c • f) g, Lp.coeFn_smul c (convLp f g),
      hconvLp_coe f g] with x hxc hxsmul hxf
    rw [hxc, hxsmul, Pi.smul_apply, smul_eq_mul, hxf]
    calc OMA.S_mo_496093.conv μ (c • f : Lp ℝ p μ) g x
        = OMA.S_mo_496093.conv μ (fun y => c * f y) g x :=
          conv_congr_ae (Lp.coeFn_smul c f) EventuallyEq.rfl x
      _ = ∫ y, c * (f y * g (y⁻¹ * x)) ∂μ := by
          simp only [OMA.S_mo_496093.conv]; congr 1; ext y; ring
      _ = c * OMA.S_mo_496093.conv μ f g x := integral_const_mul c _
  -- Left multiplication operator `L_f : L² → L²` is continuous by the Closed Graph Theorem
  have hL_cont : ∀ f : Lp ℝ p μ, Continuous (fun g : Lp ℝ 2 μ => convLp f g) := by
    intro f
    let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
      { toFun := convLp f
        map_add' := hconvLp_add_right f
        map_smul' := hconvLp_smul_right f }
    refine LinearMap.continuous_of_isClosed_graph L ?_
    refine IsSeqClosed.isClosed fun seq ⟨g, h⟩ hseq_mem hseq_tend => ?_
    change (g, h) ∈ L.graph
    rw [LinearMap.mem_graph_iff]
    have hg_tend : Tendsto (fun n => (seq n).1) atTop (𝓝 g) :=
      continuous_fst.continuousAt.tendsto.comp hseq_tend
    have hh_tend : Tendsto (fun n => (seq n).2) atTop (𝓝 h) :=
      continuous_snd.continuousAt.tendsto.comp hseq_tend
    have hseq_eq : ∀ n, convLp f (seq n).1 = (seq n).2 := fun n =>
      ((LinearMap.mem_graph_iff L (seq n)).mp (hseq_mem n)).symm
    obtain ⟨φ, hφ_mono, hφ_bound⟩ := exists_subseq_norm_le hg_tend
    let u : ℕ → Lp ℝ 2 μ := fun k => (seq (φ k)).1 - g
    obtain ⟨G₀, _, hG₀⟩ := exists_ae_bound_and_tendsto_zero u hφ_bound
    have hLsub_tend : Tendsto (fun k => convLp f (u k)) atTop (𝓝 (h - convLp f g)) := by
      have heq : (fun k => convLp f (u k)) = fun k => (seq (φ k)).2 - convLp f g := by
        ext k
        simp only [u, ← hseq_eq (φ k)]
        rw [sub_eq_add_neg, hconvLp_add_right, ← neg_one_smul ℝ g, hconvLp_smul_right,
          neg_one_smul, ← sub_eq_add_neg]
      rw [heq]
      exact (hh_tend.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds
    obtain ⟨ψ, hψ_mono, hψ_bound⟩ := exists_subseq_norm_le hLsub_tend
    obtain ⟨_, _, hψ_ae⟩ := exists_ae_bound_and_tendsto_zero
      (fun j => convLp f (u (ψ j)) - (h - convLp f g)) hψ_bound
    have hdom_int : ∀ᵐ x ∂μ, Integrable (fun y => |f y| * G₀ (y⁻¹ * x)) μ :=
      (hconv (fun y => |f y|) G₀ (Lp.memLp f).abs (Lp.memLp G₀)).1
    have hu_int : ∀ k, ∀ᵐ x ∂μ, Integrable (fun y => f y * (u k) (y⁻¹ * x)) μ := fun k =>
      (hconv f (u k) (Lp.memLp f) (Lp.memLp (u k))).1
    have hconv_zero : ∀ᵐ x ∂μ, Tendsto (fun k => OMA.S_mo_496093.conv μ f (u k) x) atTop (𝓝 0) := by
      filter_upwards [hdom_int, ae_all_iff.mpr hu_int] with x hxdom hxu
      have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun y => |f y| * G₀ (y⁻¹ * x))
        (fun k => (hxu k).aestronglyMeasurable) hxdom (fun k => ?_) ?_
      · filter_upwards [ae_inv_mul_of_ae hG₀ x] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hy.1 k) (abs_nonneg _)
      · filter_upwards [ae_inv_mul_of_ae hG₀ x] with y hy
        simpa using tendsto_const_nhds.mul hy.2
    have hdiff_zero : h - convLp f g = 0 := by
      apply Lp.ext
      have hcoe_diff : ∀ j, ⇑(convLp f (u (ψ j)) - (h - convLp f g)) =ᵐ[μ]
          fun x => OMA.S_mo_496093.conv μ f (u (ψ j)) x - (h - convLp f g) x := fun j => by
        filter_upwards [Lp.coeFn_sub (convLp f (u (ψ j))) (h - convLp f g),
          hconvLp_coe f (u (ψ j))] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
      filter_upwards [hconv_zero, hψ_ae, ae_all_iff.mpr hcoe_diff, Lp.coeFn_zero ℝ 2 μ]
        with x hx0 hxψ hxc hxzero
      rw [hxzero, Pi.zero_apply]
      have h1 : Tendsto (fun j => OMA.S_mo_496093.conv μ f (u (ψ j)) x) atTop (𝓝 0) :=
        hx0.comp hψ_mono.tendsto_atTop
      have h2 : Tendsto (fun j => OMA.S_mo_496093.conv μ f (u (ψ j)) x - (h - convLp f g) x)
          atTop (𝓝 0) := by
        have heq_f : (fun j => OMA.S_mo_496093.conv μ f (u (ψ j)) x - (h - convLp f g) x) =
            fun j => (convLp f (u (ψ j)) - (h - convLp f g)) x := by
          ext j; exact (hxc j).symm
        rw [heq_f]
        exact hxψ.2
      have h3 : Tendsto (fun _j : ℕ => (h - convLp f g) x) atTop (𝓝 (0 - 0)) := by
        have heq : (fun _j : ℕ => (h - convLp f g) x) =
            fun j => OMA.S_mo_496093.conv μ f (u (ψ j)) x -
              (OMA.S_mo_496093.conv μ f (u (ψ j)) x - (h - convLp f g) x) := by
          ext j; ring
        rw [heq]
        exact h1.sub h2
      simpa using tendsto_nhds_unique tendsto_const_nhds h3
    exact sub_eq_zero.mp hdiff_zero
  -- Right multiplication operator `R_g : L^p → L²` is continuous by the Closed Graph Theorem
  have hR_cont : ∀ g : Lp ℝ 2 μ, Continuous (fun f : Lp ℝ p μ => convLp f g) := by
    intro g
    let R : Lp ℝ p μ →ₗ[ℝ] Lp ℝ 2 μ :=
      { toFun := fun f => convLp f g
        map_add' := fun f₁ f₂ => hconvLp_add_left f₁ f₂ g
        map_smul' := fun c f => hconvLp_smul_left c f g }
    refine LinearMap.continuous_of_isClosed_graph R ?_
    refine IsSeqClosed.isClosed fun seq ⟨f, h⟩ hseq_mem hseq_tend => ?_
    change (f, h) ∈ R.graph
    rw [LinearMap.mem_graph_iff]
    have hf_tend : Tendsto (fun n => (seq n).1) atTop (𝓝 f) :=
      continuous_fst.continuousAt.tendsto.comp hseq_tend
    have hh_tend : Tendsto (fun n => (seq n).2) atTop (𝓝 h) :=
      continuous_snd.continuousAt.tendsto.comp hseq_tend
    have hseq_eq : ∀ n, convLp (seq n).1 g = (seq n).2 := fun n =>
      ((LinearMap.mem_graph_iff R (seq n)).mp (hseq_mem n)).symm
    obtain ⟨φ, hφ_mono, hφ_bound⟩ := exists_subseq_norm_le hf_tend
    let u : ℕ → Lp ℝ p μ := fun k => (seq (φ k)).1 - f
    obtain ⟨F₀, _, hF₀⟩ := exists_ae_bound_and_tendsto_zero u hφ_bound
    have hRsub_tend : Tendsto (fun k => convLp (u k) g) atTop (𝓝 (h - convLp f g)) := by
      have heq : (fun k => convLp (u k) g) = fun k => (seq (φ k)).2 - convLp f g := by
        ext k
        simp only [u, ← hseq_eq (φ k)]
        rw [sub_eq_add_neg, hconvLp_add_left, ← neg_one_smul ℝ f, hconvLp_smul_left,
          neg_one_smul, ← sub_eq_add_neg]
      rw [heq]
      exact (hh_tend.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds
    obtain ⟨ψ, hψ_mono, hψ_bound⟩ := exists_subseq_norm_le hRsub_tend
    obtain ⟨_, _, hψ_ae⟩ := exists_ae_bound_and_tendsto_zero
      (fun j => convLp (u (ψ j)) g - (h - convLp f g)) hψ_bound
    have hdom_int : ∀ᵐ x ∂μ, Integrable (fun y => F₀ y * |g (y⁻¹ * x)|) μ :=
      (hconv F₀ (fun z => |g z|) (Lp.memLp F₀) (Lp.memLp g).abs).1
    have hu_int : ∀ k, ∀ᵐ x ∂μ, Integrable (fun y => (u k) y * g (y⁻¹ * x)) μ := fun k =>
      (hconv (u k) g (Lp.memLp (u k)) (Lp.memLp g)).1
    have hconv_zero : ∀ᵐ x ∂μ, Tendsto (fun k => OMA.S_mo_496093.conv μ (u k) g x) atTop (𝓝 0) := by
      filter_upwards [hdom_int, ae_all_iff.mpr hu_int] with x hxdom hxu
      have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun y => F₀ y * |g (y⁻¹ * x)|)
        (fun k => (hxu k).aestronglyMeasurable) hxdom (fun k => ?_) ?_
      · filter_upwards [hF₀] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hy.1 k) (abs_nonneg _)
      · filter_upwards [hF₀] with y hy
        simpa using hy.2.mul tendsto_const_nhds
    have hdiff_zero : h - convLp f g = 0 := by
      apply Lp.ext
      have hcoe_diff : ∀ j, ⇑(convLp (u (ψ j)) g - (h - convLp f g)) =ᵐ[μ]
          fun x => OMA.S_mo_496093.conv μ (u (ψ j)) g x - (h - convLp f g) x := fun j => by
        filter_upwards [Lp.coeFn_sub (convLp (u (ψ j)) g) (h - convLp f g),
          hconvLp_coe (u (ψ j)) g] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
      filter_upwards [hconv_zero, hψ_ae, ae_all_iff.mpr hcoe_diff, Lp.coeFn_zero ℝ 2 μ]
        with x hx0 hxψ hxc hxzero
      rw [hxzero, Pi.zero_apply]
      have h1 : Tendsto (fun j => OMA.S_mo_496093.conv μ (u (ψ j)) g x) atTop (𝓝 0) :=
        hx0.comp hψ_mono.tendsto_atTop
      have h2 : Tendsto (fun j => OMA.S_mo_496093.conv μ (u (ψ j)) g x - (h - convLp f g) x)
          atTop (𝓝 0) := by
        have heq_f : (fun j => OMA.S_mo_496093.conv μ (u (ψ j)) g x - (h - convLp f g) x) =
            fun j => (convLp (u (ψ j)) g - (h - convLp f g)) x := by
          ext j; exact (hxc j).symm
        rw [heq_f]
        exact hxψ.2
      have h3 : Tendsto (fun _j : ℕ => (h - convLp f g) x) atTop (𝓝 (0 - 0)) := by
        have heq : (fun _j : ℕ => (h - convLp f g) x) =
            fun j => OMA.S_mo_496093.conv μ (u (ψ j)) g x -
              (OMA.S_mo_496093.conv μ (u (ψ j)) g x - (h - convLp f g) x) := by
          ext j; ring
        rw [heq]
        exact h1.sub h2
      simpa using tendsto_nhds_unique tendsto_const_nhds h3
    exact sub_eq_zero.mp hdiff_zero
  -- Apply Uniform Boundedness Principle (`banach_steinhaus`) to `{R_g : ‖g‖ ≤ 1}`
  let Lclm : Lp ℝ p μ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun f =>
    { toFun := convLp f
      map_add' := hconvLp_add_right f
      map_smul' := hconvLp_smul_right f
      cont := hL_cont f }
  let Rclm : {g : Lp ℝ 2 μ // ‖g‖ ≤ 1} → (Lp ℝ p μ →L[ℝ] Lp ℝ 2 μ) := fun g =>
    { toFun := fun f => convLp f g.1
      map_add' := fun f₁ f₂ => hconvLp_add_left f₁ f₂ g.1
      map_smul' := fun c f => hconvLp_smul_left c f g.1
      cont := hR_cont g.1 }
  have hpt : ∀ f : Lp ℝ p μ, ∃ C, ∀ g : {g : Lp ℝ 2 μ // ‖g‖ ≤ 1}, ‖Rclm g f‖ ≤ C := fun f => by
    refine ⟨‖Lclm f‖, fun g => ?_⟩
    calc ‖Rclm g f‖ = ‖Lclm f g.1‖ := rfl
      _ ≤ ‖Lclm f‖ * ‖g.1‖ := (Lclm f).le_opNorm g.1
      _ ≤ ‖Lclm f‖ * 1 := mul_le_mul_of_nonneg_left g.2 (norm_nonneg _)
      _ = ‖Lclm f‖ := mul_one _
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus hpt
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hnorm_bound : ∀ (f : Lp ℝ p μ) (g : Lp ℝ 2 μ), ‖convLp f g‖ ≤ C * ‖f‖ * ‖g‖ := by
    intro f g
    by_cases hg0 : g = 0
    · subst hg0
      have h0 : convLp f 0 = 0 := by
        simpa using hconvLp_smul_right f 0 0
      simp [h0]
    · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let g' : {g : Lp ℝ 2 μ // ‖g‖ ≤ 1} := ⟨‖g‖⁻¹ • g, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hgn.le),
          inv_mul_cancel₀ hgn.ne']⟩
      have h1 : ‖convLp f g'‖ ≤ C * ‖f‖ := by
        calc ‖convLp f g'‖ = ‖Rclm g' f‖ := rfl
          _ ≤ ‖Rclm g'‖ * ‖f‖ := (Rclm g').le_opNorm f
          _ ≤ C₀ * ‖f‖ := mul_le_mul_of_nonneg_right (hC₀ g') (norm_nonneg _)
          _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have h2 : convLp f g' = ‖g‖⁻¹ • convLp f g := hconvLp_smul_right f ‖g‖⁻¹ g
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hgn.le)] at h1
      calc ‖convLp f g‖ = (‖g‖⁻¹ * ‖convLp f g‖) * ‖g‖ := by
            rw [mul_right_comm, inv_mul_cancel₀ hgn.ne', one_mul]
        _ ≤ (C * ‖f‖) * ‖g‖ := mul_le_mul_of_nonneg_right h1 hgn.le
  refine ⟨C, hC_nn, fun f g hf hg => ?_⟩
  let fLp : Lp ℝ p μ := hf.toLp f
  let gLp : Lp ℝ 2 μ := hg.toLp g
  have hconv_eq : OMA.S_mo_496093.conv μ f g = OMA.S_mo_496093.conv μ fLp gLp := by
    ext x
    exact conv_congr_ae (MemLp.coeFn_toLp hf).symm (MemLp.coeFn_toLp hg).symm x
  have h1 : eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ = ‖convLp fLp gLp‖ₑ := by
    rw [Lp.enorm_def, hconv_eq]
    exact (eLpNorm_congr_ae (hconvLp_coe fLp gLp)).symm
  have h2 : eLpNorm f p μ = ‖fLp‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae (MemLp.coeFn_toLp hf)).symm
  have h3 : eLpNorm g 2 μ = ‖gLp‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae (MemLp.coeFn_toLp hg)).symm
  rw [h1, h2, h3, ← ofReal_norm (convLp fLp gLp), ← ofReal_norm fLp, ← ofReal_norm gLp,
    ← ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_mul (mul_nonneg hC_nn (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hnorm_bound fLp gLp)

end BoundedBilinear

section CompactSupportDensity

variable {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

/-- Locally compact Hausdorff version of `exists_continuous_eLpNorm_sub_le_of_closed` for compact
sets, avoiding the `NormalSpace` hypothesis via `exists_continuous_zero_one_of_isCompact`. -/
private lemma exists_continuous_eLpNorm_sub_le_of_isCompact [μ.OuterRegular]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {s u : Set G}
    (s_compact : IsCompact s) (u_open : IsOpen u) (hsu : s ⊆ u) (hs : μ s ≠ ∞) (c : ℝ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : G → ℝ,
      Continuous f ∧
        eLpNorm (fun x => f x - s.indicator (fun _ => c) x) p μ ≤ ε ∧
          Function.support f ⊆ u ∧ MemLp f p μ := by
  obtain ⟨η, η_pos, hη⟩ :
      ∃ η : ℝ≥0, 0 < η ∧ ∀ t : Set G, μ t ≤ η → eLpNorm (t.indicator fun _ => c) p μ ≤ ε :=
    exists_eLpNorm_indicator_le hp c hε
  have ηpos : (0 : ℝ≥0∞) < η := ENNReal.coe_lt_coe.2 η_pos
  obtain ⟨V, sV, V_open, h'V, hV⟩ : ∃ V : Set G, V ⊇ s ∧ IsOpen V ∧ μ V < ∞ ∧ μ (V \ s) < η :=
    s_compact.isClosed.measurableSet.exists_isOpen_sdiff_lt hs ηpos.ne'
  let v := u ∩ V
  have hsv : s ⊆ v := subset_inter hsu sV
  have hμv : μ v < ∞ := (measure_mono inter_subset_right).trans_lt h'V
  obtain ⟨w, hws, hwv, hw_range⟩ :=
    exists_continuous_zero_one_of_isCompact s_compact (u_open.inter V_open).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hsv)
  let g : G → ℝ := fun x => 1 - w x
  have hg_cont : Continuous g := continuous_const.sub w.continuous
  have hgs : ∀ x ∈ s, g x = 1 := fun x hx => by simp [g, hws hx]
  have hgv : ∀ x ∉ v, g x = 0 := fun x hx => by simp [g, hwv hx]
  have hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => by
    constructor <;> linarith [(hw_range x).1, (hw_range x).2]
  have gc_bd0 : ∀ x, ‖g x * c‖ ≤ ‖c‖ := fun x => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg_range x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg_range x).2
  have gc_bd :
      ∀ x, ‖g x * c - s.indicator (fun _ => c) x‖ ≤ ‖(v \ s).indicator (fun _ => c) x‖ := by
    intro x
    by_cases hv : x ∈ v
    · rw [← Set.sdiff_union_of_subset hsv] at hv
      rcases hv with hvs | hxs
      · simpa only [hvs.2, Set.indicator_of_notMem, not_false_iff, sub_zero, hvs,
          Set.indicator_of_mem] using gc_bd0 x
      · simp [hgs x hxs, hxs]
    · have hxns : x ∉ s := fun h => hv (hsv h)
      simp [hgv x hv, hxns]
  have gc_support : (Function.support fun x : G => g x * c) ⊆ v := by
    refine Function.support_subset_iff'.2 fun x hx => ?_
    simp [hgv x hx]
  have gc_mem : MemLp (fun x => g x * c) p μ := by
    refine ⟨(hg_cont.mul continuous_const).aestronglyMeasurable, ?_⟩
    have h1 : eLpNorm (v.indicator fun _ => c) p μ < ⊤ :=
      (memLp_indicator_const p (u_open.inter V_open).measurableSet c (Or.inr hμv.ne)).eLpNorm_lt_top
    refine (eLpNorm_mono fun x => ?_).trans_lt h1
    by_cases hx : x ∈ v
    · simpa [hx] using gc_bd0 x
    · simp [hgv x hx]
  refine ⟨fun x => g x * c, hg_cont.mul continuous_const, (eLpNorm_mono gc_bd).trans ?_,
    gc_support.trans inter_subset_left, gc_mem⟩
  exact hη _ ((measure_mono (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans hV.le)

private lemma exists_hasCompactSupport_eLpNorm_sub_le_lcg [μ.Regular]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : G → ℝ} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : G → ℝ, HasCompactSupport g ∧ eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ := by
  suffices H :
      ∃ g : G → ℝ, eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ ∧ HasCompactSupport g by
    rcases H with ⟨g, hg, g_cont, g_mem, g_supp⟩
    exact ⟨g, g_supp, hg, g_cont, g_mem⟩
  apply hf.induction_dense hp _ _ _ _ hε
  rotate_left
  · rintro f₁ f₂ ⟨c₁, m₁, s₁⟩ ⟨c₂, m₂, s₂⟩
    exact ⟨c₁.add c₂, m₁.add m₂, s₁.add s₂⟩
  · rintro f₁ ⟨_, m₁, _⟩
    exact m₁.aestronglyMeasurable
  intro c t ht htμ ε hε
  rcases exists_Lp_half ℝ μ p hε with ⟨δ, δpos, hδ⟩
  obtain ⟨η, ηpos, hη⟩ :
      ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set G, μ s ≤ η → eLpNorm (s.indicator fun _ => c) p μ ≤ δ :=
    exists_eLpNorm_indicator_le hp c δpos.ne'
  have hη_pos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.2 ηpos
  obtain ⟨s, st, s_compact, s_closed, μs⟩ :
      ∃ s, s ⊆ t ∧ IsCompact s ∧ IsClosed s ∧ μ (t \ s) < η :=
    ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη_pos'.ne'
  have hsμ : μ s < ∞ := (measure_mono st).trans_lt htμ
  have I1 : eLpNorm ((s.indicator fun _ => c) - t.indicator fun _ => c) p μ ≤ δ := by
    rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
    exact hη _ μs.le
  obtain ⟨k, k_compact, sk⟩ : ∃ k : Set G, IsCompact k ∧ s ⊆ interior k :=
    exists_compact_superset s_compact
  obtain ⟨f, f_cont, I2, f_support, f_mem⟩ :=
    exists_continuous_eLpNorm_sub_le_of_isCompact hp s_compact isOpen_interior sk hsμ.ne c δpos.ne'
  have I3 : eLpNorm (f - t.indicator fun _ => c) p μ ≤ ε := by
    have hsub_eq : f - t.indicator (fun _ => c) =
        (f - s.indicator (fun _ => c)) + (s.indicator (fun _ => c) - t.indicator (fun _ => c)) := by
      ext x; simp
    rw [hsub_eq]
    exact (hδ _ _
      (f_mem.aestronglyMeasurable.sub
        (aestronglyMeasurable_const.indicator s_closed.measurableSet))
      ((aestronglyMeasurable_const.indicator s_closed.measurableSet).sub
        (aestronglyMeasurable_const.indicator ht))
      I2 I1).le
  refine ⟨f, I3, f_cont, f_mem, HasCompactSupport.intro k_compact fun x hx => ?_⟩
  rw [← Function.notMem_support]
  contrapose hx
  exact interior_subset (f_support hx)

end CompactSupportDensity

section MainProof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma eLpNorm_comp_mul_left {f : G → ℝ} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) (y : G) :
    eLpNorm (fun x => f (y⁻¹ * x)) p μ = eLpNorm f p μ := by
  have hmp : MeasurePreserving (fun x => y⁻¹ * x) μ μ := measurePreserving_mul_left μ y⁻¹
  exact eLpNorm_comp_measurePreserving hf hmp

private lemma amenable_cc [μ.Regular] (hAmen : OMA.S_mo_496093.IsAmenable G μ)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : G → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
      eLpNorm ψ 2 μ = 1 ∧
      ∀ y ∈ K, eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ < ENNReal.ofReal ε := by
  let δ : ℝ := min (ε / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ξ, hξ_mem, _, hξ_norm, hξ_inv⟩ := hAmen K hK δ hδ_pos
  obtain ⟨φ, hφ_supp, hφ_close, hφ_cont, hφ_mem⟩ :=
    exists_hasCompactSupport_eLpNorm_sub_le_lcg (μ := μ) (p := 2) ENNReal.ofNat_ne_top hξ_mem
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hφ_tri_low : 1 - δ ≤ (eLpNorm φ 2 μ).toReal := by
    have htri : eLpNorm ξ 2 μ ≤ eLpNorm (ξ - φ) 2 μ + eLpNorm φ 2 μ := by
      have heq : ξ = (ξ - φ) + φ := by ext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (hξ_mem.sub hφ_mem).aestronglyMeasurable hφ_mem.aestronglyMeasurable
        (by norm_num)
    rw [hξ_norm] at htri
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ + eLpNorm φ 2 μ :=
      htri.trans (add_le_add_left hφ_close _)
    have h2 : (1 : ℝ) ≤ δ + (eLpNorm φ 2 μ).toReal := by
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hφ_mem.eLpNorm_lt_top.ne⟩) h1
      rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top hφ_mem.eLpNorm_lt_top.ne,
        ENNReal.toReal_ofReal hδ_pos.le] at hto
      exact hto
    linarith
  let nφ : ℝ := (eLpNorm φ 2 μ).toReal
  have hnφ_ge_half : (1 / 2 : ℝ) ≤ nφ := by linarith
  have hnφ_pos : 0 < nφ := lt_of_lt_of_le (by norm_num) hnφ_ge_half
  let ψ : G → ℝ := fun x => nφ⁻¹ * φ x
  have hψ_cont : Continuous ψ := continuous_const.mul hφ_cont
  have hψ_supp : HasCompactSupport ψ := hφ_supp.mul_left
  have hψ_norm : eLpNorm ψ 2 μ = 1 := by
    have h1 : eLpNorm ψ 2 μ = ENNReal.ofReal nφ⁻¹ * eLpNorm φ 2 μ := by
      change eLpNorm (nφ⁻¹ • φ) 2 μ = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hnφ_pos.le)]
    rw [h1, ← ENNReal.ofReal_toReal hφ_mem.eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hnφ_pos.le), inv_mul_cancel₀ hnφ_pos.ne',
      ENNReal.ofReal_one]
  refine ⟨ψ, hψ_cont, hψ_supp, hψ_norm, fun y hy => ?_⟩
  have htrans_close : eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ < ENNReal.ofReal (3 * δ) := by
    have heq : (fun x => φ (y⁻¹ * x) - φ x) =
        ((fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) + (ξ - φ) := by
      ext x; simp [Pi.add_apply, Pi.sub_apply]
    have hmp : MeasurePreserving (fun x => y⁻¹ * x) μ μ := measurePreserving_mul_left μ y⁻¹
    have hξy_mem : MemLp (fun x => ξ (y⁻¹ * x)) 2 μ := hξ_mem.comp_measurePreserving hmp
    have hφy_mem : MemLp (fun x => φ (y⁻¹ * x)) 2 μ := hφ_mem.comp_measurePreserving hmp
    have h1 : eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ ≤ ENNReal.ofReal δ := by
      have hsub : eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ = eLpNorm (φ - ξ) 2 μ :=
        eLpNorm_comp_mul_left (hφ_mem.sub hξ_mem).aestronglyMeasurable 2 y
      rw [hsub, ← eLpNorm_neg, neg_sub]
      exact hφ_close
    have htri1 : eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ ≤
        eLpNorm ((fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) 2 μ +
        eLpNorm (ξ - φ) 2 μ := by
      rw [heq]
      exact eLpNorm_add_le
        ((hφy_mem.sub hξy_mem).aestronglyMeasurable.add (hξy_mem.sub hξ_mem).aestronglyMeasurable)
        (hξ_mem.sub hφ_mem).aestronglyMeasurable (by norm_num)
    have htri2 : eLpNorm ((fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) 2 μ ≤
        eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ +
        eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ :=
      eLpNorm_add_le (hφy_mem.sub hξy_mem).aestronglyMeasurable
        (hξy_mem.sub hξ_mem).aestronglyMeasurable (by norm_num)
    have hsum_lt : eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ <
        ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
      calc eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ
          ≤ eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ +
              eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ + eLpNorm (ξ - φ) 2 μ :=
            htri1.trans (add_le_add_left htri2 _)
        _ < ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
            have hlt1 : eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ +
                eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
              ENNReal.add_lt_add_of_le_of_lt (h1.trans_lt ENNReal.ofReal_lt_top).ne h1 (hξ_inv y hy)
            exact ENNReal.add_lt_add_of_lt_of_le
              (hφ_close.trans_lt ENNReal.ofReal_lt_top).ne hlt1 hφ_close
    have h3 : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ = ENNReal.ofReal (3 * δ) := by
      rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
        ← ENNReal.ofReal_add (by linarith) hδ_pos.le]
      congr 1; ring
    exact h3 ▸ hsum_lt
  have hψ_diff : eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ =
      ENNReal.ofReal nφ⁻¹ * eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ := by
    have heq : (fun x => ψ (y⁻¹ * x) - ψ x) = nφ⁻¹ • (fun x => φ (y⁻¹ * x) - φ x) := by
      ext x; simp [ψ, smul_eq_mul, mul_sub]
    rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hnφ_pos.le)]
  rw [hψ_diff]
  calc ENNReal.ofReal nφ⁻¹ * eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ
      < ENNReal.ofReal nφ⁻¹ * ENNReal.ofReal (3 * δ) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hnφ_pos)).ne'
          ENNReal.ofReal_ne_top htrans_close
    _ = ENNReal.ofReal (nφ⁻¹ * (3 * δ)) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hnφ_pos.le)).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : nφ⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hnφ_pos (by norm_num)]
          linarith
        calc nφ⁻¹ * (3 * δ) ≤ 2 * (3 * δ) := mul_le_mul_of_nonneg_right hinv (by linarith)
          _ = 6 * δ := by ring
          _ ≤ ε := by linarith [min_le_left (ε / 8) (1 / 4)]

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_disjoint_translates (hnc : ¬ CompactSpace G) {S : Set G} (hS : IsCompact S) :
    ∀ N : ℕ, ∃ g : Fin N → G, Pairwise fun i j => Disjoint ((g i * ·) '' S) ((g j * ·) '' S) := by
  intro N
  induction N with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨g, hg⟩ := ih
    let B : Set G := ⋃ i : Fin N, (fun p : G × G => g i * p.1 * p.2⁻¹) '' (S ×ˢ S)
    have hBc : IsCompact B :=
      isCompact_iUnion fun i => (hS.prod hS).image (by fun_prop)
    have hBne : B ≠ Set.univ := by
      intro huniv
      exact hnc ⟨huniv ▸ hBc⟩
    obtain ⟨x, hx⟩ : ∃ x : G, x ∉ B := by
      by_contra hall
      push Not at hall
      exact hBne (Set.eq_univ_of_forall hall)
    let g' : Fin (N + 1) → G := Fin.snoc g x
    refine ⟨g', fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
      simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
      rw [Set.disjoint_left]
      rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
      apply hx
      refine mem_iUnion.mpr ⟨j', (s₂, s₁), ⟨hs₂, hs₁⟩, ?_⟩
      dsimp only at heq
      have h' : g j' * s₂ * s₁⁻¹ = x * s₁ * s₁⁻¹ := by rw [heq]
      simpa using h'
    · refine Fin.lastCases ?_ (fun j' hne => ?_) j
      · intro _
        simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
        rw [Set.disjoint_left]
        rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
        apply hx
        refine mem_iUnion.mpr ⟨i', (s₁, s₂), ⟨hs₁, hs₂⟩, ?_⟩
        dsimp only at heq
        have h' : g i' * s₁ * s₂⁻¹ = x * s₂ * s₂⁻¹ := by rw [heq]
        simpa using h'
      · simp only [g', Fin.snoc_castSucc]
        exact hg (fun h => hne (congrArg Fin.castSucc h))

private lemma main_theorem [μ.Regular]
    (hAmen : OMA.S_mo_496093.IsAmenable G μ)
    {p : ℝ≥0∞} (hp : 1 < p)
    (hconv : ∀ f g : G → ℝ, MemLp f p μ → MemLp g 2 μ →
      (∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ) ∧
      MemLp (OMA.S_mo_496093.conv μ f g) 2 μ) :
    CompactSpace G := by
  by_contra hnc
  obtain ⟨C, hC_nn, hC_bound⟩ := exists_conv_norm_bound hp hconv
  obtain ⟨⟨φ₀, hφ₀_cont⟩, hφ₀_supp, hφ₀_nn, hφ₀_one⟩ :
      ∃ φ₀ : C(G, ℝ), HasCompactSupport φ₀ ∧ 0 ≤ φ₀ ∧ φ₀ 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  have hI₀_pos : 0 < ∫ x, φ₀ x ∂μ :=
    hφ₀_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hφ₀_supp hφ₀_nn hφ₀_one
  have hφ₀_memLp : MemLp φ₀ p μ := hφ₀_cont.memLp_of_hasCompactSupport hφ₀_supp
  let S₀ : Set G := tsupport φ₀
  have hS₀ : IsCompact S₀ := hφ₀_supp
  -- For any `N ≥ 1`, construct `f_N` with `∫ f_N = 1`, `0 ≤ f_N`, and small `L^p` norm
  have hlower : ∀ (N : ℕ), 0 < N →
      ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
        ∫ y, f y ∂μ = 1 ∧
        (p = ⊤ → eLpNorm f p μ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (eLpNorm φ₀ ⊤ μ).toReal / ∫ x, φ₀ x ∂μ)) ∧
        (p ≠ ⊤ → eLpNorm f p μ ≤ ENNReal.ofReal ((N : ℝ) ^ ((1 : ℝ) / p.toReal - 1) *
          ((eLpNorm φ₀ p μ).toReal / ∫ x, φ₀ x ∂μ))) := by
    intro N hN
    obtain ⟨g, hg⟩ := exists_disjoint_translates hnc hS₀ N
    let φN : G → ℝ := fun x => ∑ i : Fin N, φ₀ ((g i)⁻¹ * x)
    have hφN_cont : Continuous φN := continuous_finsetSum _ fun i _ => by fun_prop
    have hφN_supp : HasCompactSupport φN := by
      refine HasCompactSupport.intro (isCompact_iUnion fun i : Fin N => hS₀.image (continuous_const_mul (g i)))
        fun x hx => ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hx (mem_iUnion.mpr ⟨i, (g i)⁻¹ * x, hmem, mul_inv_cancel_left (g i) x⟩)
    have hφN_nn : ∀ x, 0 ≤ φN x := fun x => Finset.sum_nonneg fun i _ => hφ₀_nn _
    have hφN_int : ∫ x, φN x ∂μ = (N : ℝ) * ∫ x, φ₀ x ∂μ := by
      have hint : ∀ i : Fin N, Integrable (fun x => φ₀ ((g i)⁻¹ * x)) μ := fun i =>
        (hφ₀_cont.comp (continuous_const_mul _)).integrable_of_hasCompactSupport
          (hφ₀_supp.comp_homeomorph (Homeomorph.mulLeft (g i)⁻¹))
      dsimp only [φN]
      rw [integral_finsetSum Finset.univ fun i _ => hint i]
      have hterm : ∀ i : Fin N, ∫ x, φ₀ ((g i)⁻¹ * x) ∂μ = ∫ x, φ₀ x ∂μ := fun i =>
        integral_mul_left_eq_self (fun x => φ₀ x) (g i)⁻¹
      simp [hterm]
    have hIN_pos : 0 < ∫ x, φN x ∂μ := by
      rw [hφN_int]
      exact mul_pos (Nat.cast_pos.mpr hN) hI₀_pos
    let f : G → ℝ := fun x => (∫ z, φN z ∂μ)⁻¹ * φN x
    have hf_cont : Continuous f := continuous_const.mul hφN_cont
    have hf_supp : HasCompactSupport f := hφN_supp.mul_left
    have hf_nn : ∀ y, 0 ≤ f y := fun y => mul_nonneg (inv_nonneg.mpr hIN_pos.le) (hφN_nn y)
    have hf_int : ∫ y, f y ∂μ = 1 := by
      rw [integral_const_mul, inv_mul_cancel₀ hIN_pos.ne']
    have hdisj_point : ∀ x : G, ∀ i j : Fin N, i ≠ j →
        φ₀ ((g i)⁻¹ * x) = 0 ∨ φ₀ ((g j)⁻¹ * x) = 0 := by
      intro x i j hij
      by_contra hboth
      push Not at hboth
      have hi : x ∈ (g i * ·) '' S₀ :=
        ⟨(g i)⁻¹ * x, subset_tsupport _ hboth.1, mul_inv_cancel_left (g i) x⟩
      have hj : x ∈ (g j * ·) '' S₀ :=
        ⟨(g j)⁻¹ * x, subset_tsupport _ hboth.2, mul_inv_cancel_left (g j) x⟩
      exact Set.disjoint_left.mp (hg hij) hi hj
    refine ⟨f, hf_cont, hf_supp, hf_nn, hf_int, fun hp_top => ?_, fun hp_ne_top => ?_⟩
    · -- Case `p = ⊤`
      have hφN_top : eLpNorm φN ⊤ μ ≤ eLpNorm φ₀ ⊤ μ := by
        rw [eLpNorm_exponent_top]
        refine eLpNormEssSup_le_of_ae_enorm_bound ?_
        have hcomp : ∀ i : Fin N, ∀ᵐ x ∂μ, ‖φ₀ ((g i)⁻¹ * x)‖ₑ ≤ eLpNorm φ₀ ⊤ μ := fun i => by
          have h1 : ∀ᵐ z ∂μ, ‖φ₀ z‖ₑ ≤ eLpNorm φ₀ ⊤ μ := by
            simpa [eLpNorm_exponent_top] using ae_le_eLpNormEssSup (f := φ₀) (μ := μ)
          exact (measurePreserving_mul_left μ (g i)⁻¹).quasiMeasurePreserving.ae h1
        filter_upwards [ae_all_iff.mpr hcomp] with x hx
        by_cases hex : ∃ i : Fin N, φ₀ ((g i)⁻¹ * x) ≠ 0
        · obtain ⟨i₀, hi₀⟩ := hex
          have hsum_eq : φN x = φ₀ ((g i₀)⁻¹ * x) := by
            refine Finset.sum_eq_single i₀ (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ _)).elim)
            rcases hdisj_point x j i₀ hji with h0 | h0
            · exact h0
            · exact (hi₀ h0).elim
          rw [hsum_eq]
          exact hx i₀
        · push Not at hex
          have h0 : φN x = 0 := Finset.sum_eq_zero fun i _ => hex i
          simp [h0]
      have hf_smul : eLpNorm f ⊤ μ = ENNReal.ofReal (∫ z, φN z ∂μ)⁻¹ * eLpNorm φN ⊤ μ := by
        change eLpNorm ((∫ z, φN z ∂μ)⁻¹ • φN) ⊤ μ = _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hIN_pos.le)]
      have htop_ne : eLpNorm φ₀ ⊤ μ ≠ ⊤ := by
        have hmem : MemLp φ₀ ⊤ μ := hp_top ▸ hφ₀_memLp
        exact hmem.eLpNorm_lt_top.ne
      rw [hp_top, hf_smul]
      calc ENNReal.ofReal (∫ z, φN z ∂μ)⁻¹ * eLpNorm φN ⊤ μ
          ≤ ENNReal.ofReal (∫ z, φN z ∂μ)⁻¹ * eLpNorm φ₀ ⊤ μ := by gcongr
        _ = ENNReal.ofReal ((N : ℝ)⁻¹ * (eLpNorm φ₀ ⊤ μ).toReal / ∫ x, φ₀ x ∂μ) := by
            conv_lhs =>
              rw [← ENNReal.ofReal_toReal htop_ne,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hIN_pos.le), hφN_int]
            congr 1
            field_simp
    · -- Case `p ≠ ⊤`
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      let r : ℝ := p.toReal
      have hr_gt1 : 1 < r := by
        have h1 : (1 : ℝ≥0∞).toReal < p.toReal :=
          (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp
        simpa using h1
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hpoint_rpow : ∀ x : G, ‖φN x‖ₑ ^ r = ∑ i : Fin N, ‖φ₀ ((g i)⁻¹ * x)‖ₑ ^ r := by
        intro x
        by_cases hex : ∃ i : Fin N, φ₀ ((g i)⁻¹ * x) ≠ 0
        · obtain ⟨i₀, hi₀⟩ := hex
          have hother : ∀ j : Fin N, j ≠ i₀ → φ₀ ((g j)⁻¹ * x) = 0 := fun j hji =>
            (hdisj_point x j i₀ hji).resolve_right hi₀
          have hsum_eq : φN x = φ₀ ((g i₀)⁻¹ * x) :=
            Finset.sum_eq_single i₀ (fun j _ hji => hother j hji) (fun h => (h (Finset.mem_univ _)).elim)
          rw [hsum_eq]
          symm
          refine Finset.sum_eq_single i₀ (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          simp [hother j hji, ENNReal.zero_rpow_of_pos hr_pos]
        · push Not at hex
          have h0 : φN x = 0 := Finset.sum_eq_zero fun i _ => hex i
          simp [h0, hex, ENNReal.zero_rpow_of_pos hr_pos]
      have hlint : ∫⁻ x, ‖φN x‖ₑ ^ r ∂μ = (N : ℝ≥0∞) * ∫⁻ x, ‖φ₀ x‖ₑ ^ r ∂μ := by
        have hmeas : ∀ i : Fin N, Measurable (fun x => ‖φ₀ ((g i)⁻¹ * x)‖ₑ ^ r) := fun i =>
          ((hφ₀_cont.comp (continuous_const_mul _)).measurable.enorm).pow_const r
        simp_rw [hpoint_rpow]
        rw [lintegral_finsetSum Finset.univ fun i _ => hmeas i]
        have hterm : ∀ i : Fin N, ∫⁻ x, ‖φ₀ ((g i)⁻¹ * x)‖ₑ ^ r ∂μ = ∫⁻ x, ‖φ₀ x‖ₑ ^ r ∂μ := fun i =>
          lintegral_mul_left_eq_self (fun x => ‖φ₀ x‖ₑ ^ r) (g i)⁻¹
        simp [hterm]
      have hφN_norm : eLpNorm φN p μ = (N : ℝ≥0∞) ^ (1 / r) * eLpNorm φ₀ p μ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_ne_top,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_ne_top]
        change (∫⁻ x, ‖φN x‖ₑ ^ r ∂μ) ^ (1 / r) = (N : ℝ≥0∞) ^ (1 / r) * (∫⁻ x, ‖φ₀ x‖ₑ ^ r ∂μ) ^ (1 / r)
        rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hf_smul : eLpNorm f p μ = ENNReal.ofReal (∫ z, φN z ∂μ)⁻¹ * eLpNorm φN p μ := by
        change eLpNorm ((∫ z, φN z ∂μ)⁻¹ • φN) p μ = _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hIN_pos.le)]
      rw [hf_smul, hφN_norm]
      have hN_cast : (N : ℝ≥0∞) ^ (1 / r) = ENNReal.ofReal ((N : ℝ) ^ (1 / r)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by positivity), ENNReal.ofReal_natCast]
      conv_lhs =>
        rw [hN_cast, ← ENNReal.ofReal_toReal hφ₀_memLp.eLpNorm_lt_top.ne,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hIN_pos.le),
          hφN_int]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hrpow_sub : (N : ℝ) ^ (1 / r - 1) = (N : ℝ) ^ (1 / r) * (N : ℝ)⁻¹ := by
        rw [Real.rpow_sub hNpos, Real.rpow_one, div_eq_mul_inv]
      rw [hrpow_sub]
      field_simp
  -- For every compactly supported continuous `f ≥ 0` with `∫ f = 1`, we have `1 / 2 ≤ C * ‖f‖_p`
  have hhalf_le : ∀ (f : G → ℝ), Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      ∫ y, f y ∂μ = 1 → (1 / 2 : ℝ) ≤ C * (eLpNorm f p μ).toReal := by
    intro f hf_cont hf_supp hf_nn hf_int
    obtain ⟨ψ, hψ_cont, hψ_supp, hψ_norm, hψ_inv⟩ :=
      amenable_cc hAmen (K := tsupport f) hf_supp (ε := 1 / 2) (by norm_num)
    have hf_mem : MemLp f p μ := hf_cont.memLp_of_hasCompactSupport hf_supp
    have hψ_mem : MemLp ψ 2 μ := hψ_cont.memLp_of_hasCompactSupport hψ_supp
    have hconv_mem : MemLp (OMA.S_mo_496093.conv μ f ψ) 2 μ := (hconv f ψ hf_mem hψ_mem).2
    have hswap : ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ =
        ∫ y, f y * (∫ x, ψ x * ψ (y⁻¹ * x) ∂μ) ∂μ := by
      have h1 : ∀ x, ψ x * OMA.S_mo_496093.conv μ f ψ x =
          ∫ y, ψ x * (f y * ψ (y⁻¹ * x)) ∂μ := fun x =>
        (integral_const_mul (ψ x) _).symm
      have h2 : ∀ y, f y * (∫ x, ψ x * ψ (y⁻¹ * x) ∂μ) =
          ∫ x, ψ x * (f y * ψ (y⁻¹ * x)) ∂μ := fun y => by
        rw [← integral_const_mul]
        congr 1; ext x; ring
      simp_rw [h1, h2]
      refine integral_integral_swap_of_hasCompactSupport
        (f := fun x y => ψ x * (f y * ψ (y⁻¹ * x))) ?_ ?_
      · exact (hψ_cont.comp continuous_fst).mul
          ((hf_cont.comp continuous_snd).mul
            (hψ_cont.comp (continuous_snd.inv.mul continuous_fst)))
      · refine HasCompactSupport.intro (hψ_supp.prod hf_supp) ?_
        rintro ⟨x, y⟩ hxy
        by_cases hx : x ∈ tsupport ψ
        · have hy : y ∉ tsupport f := fun hy => hxy ⟨hx, hy⟩
          simp [image_eq_zero_of_notMem_tsupport hy]
        · simp [image_eq_zero_of_notMem_tsupport hx]
    have hinner_low : ∀ y ∈ tsupport f, (1 / 2 : ℝ) ≤ ∫ x, ψ x * ψ (y⁻¹ * x) ∂μ := by
      intro y hy
      have hmp : MeasurePreserving (fun x => y⁻¹ * x) μ μ := measurePreserving_mul_left μ y⁻¹
      have hψy_mem : MemLp (fun x => ψ (y⁻¹ * x)) 2 μ := hψ_mem.comp_measurePreserving hmp
      have hdiff_mem : MemLp (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ := hψy_mem.sub hψ_mem
      have hψ2_int : Integrable (fun x => ψ x * ψ x) μ := hψ_mem.integrable_mul hψ_mem
      have hdiff_int : Integrable (fun x => ψ x * (ψ (y⁻¹ * x) - ψ x)) μ :=
        hψ_mem.integrable_mul hdiff_mem
      have hψ2_eq : ∫ x, ψ x * ψ x ∂μ = 1 := by
        have hsq : eLpNorm ψ 2 μ ^ 2 = ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        have hlint1 : ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
          rw [← hsq, hψ_norm, one_pow]
        have hnn : ∀ x, 0 ≤ ψ x * ψ x := fun x => mul_self_nonneg (ψ x)
        have hlint_eq : ∫⁻ x, ENNReal.ofReal (ψ x * ψ x) ∂μ = 1 := by
          rw [← hlint1]
          congr 1; ext x
          rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hψ2_int.aestronglyMeasurable,
          hlint_eq, ENNReal.toReal_one]
      have hsplit : ∫ x, ψ x * ψ (y⁻¹ * x) ∂μ =
          (∫ x, ψ x * ψ x ∂μ) + ∫ x, ψ x * (ψ (y⁻¹ * x) - ψ x) ∂μ := by
        rw [← integral_add hψ2_int hdiff_int]
        congr 1; ext x; ring
      have hcs : |∫ x, ψ x * (ψ (y⁻¹ * x) - ψ x) ∂μ| ≤
          (eLpNorm ψ 2 μ).toReal * (eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ).toReal := by
        let ψLp : Lp ℝ 2 μ := hψ_mem.toLp ψ
        let dLp : Lp ℝ 2 μ := hdiff_mem.toLp (fun x => ψ (y⁻¹ * x) - ψ x)
        have hinner_eq : ∫ x, ψ x * (ψ (y⁻¹ * x) - ψ x) ∂μ = inner ℝ ψLp dLp := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hψ_mem, MemLp.coeFn_toLp hdiff_mem] with x hx1 hx2
          rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
          ring
        rw [hinner_eq]
        calc |inner ℝ ψLp dLp| = ‖inner ℝ ψLp dLp‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ψLp‖ * ‖dLp‖ := abs_real_inner_le_norm ψLp dLp
          _ = (eLpNorm ψ 2 μ).toReal * (eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ).toReal := by
              rw [Lp.norm_def, Lp.norm_def,
                eLpNorm_congr_ae (MemLp.coeFn_toLp hψ_mem),
                eLpNorm_congr_ae (MemLp.coeFn_toLp hdiff_mem)]
      have hdiff_lt : (eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ).toReal < 1 / 2 := by
        have h1 := hψ_inv y hy
        have h2 := (ENNReal.toReal_lt_toReal hdiff_mem.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top).mpr h1
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h2
      have hcs' : |∫ x, ψ x * (ψ (y⁻¹ * x) - ψ x) ∂μ| ≤ 1 / 2 := by
        calc |∫ x, ψ x * (ψ (y⁻¹ * x) - ψ x) ∂μ|
            ≤ (eLpNorm ψ 2 μ).toReal * (eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ).toReal := hcs
          _ = 1 * (eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ).toReal := by rw [hψ_norm, ENNReal.toReal_one]
          _ ≤ 1 / 2 := by linarith
      rw [hsplit, hψ2_eq]
      linarith [(abs_le.mp hcs').1]
    have hlow : (1 / 2 : ℝ) ≤ ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ := by
      rw [hswap]
      have hcont_inner : Continuous (fun y => ∫ x, ψ x * ψ (y⁻¹ * x) ∂μ) := by
        have hcont_prod : Continuous (Function.uncurry fun y x : G => ψ x * ψ (y⁻¹ * x)) :=
          (hψ_cont.comp continuous_snd).mul
            (hψ_cont.comp (continuous_fst.inv.mul continuous_snd))
        refine continuous_iff_continuousAt.mpr fun y₀ => ?_
        obtain ⟨t, _, ht_nhds⟩ := exists_compact_mem_nhds y₀
        refine (continuousOn_integral_of_compact_support (k := tsupport ψ) (s := t) hψ_supp
          hcont_prod.continuousOn fun p x _ hx => ?_).continuousAt ht_nhds
        simp [image_eq_zero_of_notMem_tsupport hx]
      have hint_rhs : Integrable (fun y => f y * (∫ x, ψ x * ψ (y⁻¹ * x) ∂μ)) μ :=
        (hf_cont.mul hcont_inner).integrable_of_hasCompactSupport hf_supp.mul_right
      have hint_lhs : Integrable (fun y => f y * (1 / 2 : ℝ)) μ :=
        (hf_cont.integrable_of_hasCompactSupport hf_supp).mul_const (1 / 2 : ℝ)
      calc (1 / 2 : ℝ) = (∫ y, f y ∂μ) * (1 / 2 : ℝ) := by rw [hf_int, one_mul]
        _ = ∫ y, f y * (1 / 2 : ℝ) ∂μ := (integral_mul_const _ _).symm
        _ ≤ ∫ y, f y * (∫ x, ψ x * ψ (y⁻¹ * x) ∂μ) ∂μ := by
            refine integral_mono hint_lhs hint_rhs fun y => ?_
            by_cases hy : y ∈ tsupport f
            · exact mul_le_mul_of_nonneg_left (hinner_low y hy) (hf_nn y)
            · simp [image_eq_zero_of_notMem_tsupport hy]
    have hup : ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ ≤
        C * (eLpNorm f p μ).toReal := by
      let ψLp : Lp ℝ 2 μ := hψ_mem.toLp ψ
      let cLp : Lp ℝ 2 μ := hconv_mem.toLp (OMA.S_mo_496093.conv μ f ψ)
      have hinner_eq : ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ = inner ℝ ψLp cLp := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hψ_mem, MemLp.coeFn_toLp hconv_mem] with x hx1 hx2
        rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
        ring
      have hcs : ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ ≤
          (eLpNorm ψ 2 μ).toReal * (eLpNorm (OMA.S_mo_496093.conv μ f ψ) 2 μ).toReal := by
        rw [hinner_eq]
        calc inner ℝ ψLp cLp ≤ |inner ℝ ψLp cLp| := le_abs_self _
          _ ≤ ‖ψLp‖ * ‖cLp‖ := abs_real_inner_le_norm ψLp cLp
          _ = (eLpNorm ψ 2 μ).toReal * (eLpNorm (OMA.S_mo_496093.conv μ f ψ) 2 μ).toReal := by
              rw [Lp.norm_def, Lp.norm_def,
                eLpNorm_congr_ae (MemLp.coeFn_toLp hψ_mem),
                eLpNorm_congr_ae (MemLp.coeFn_toLp hconv_mem)]
      have hcb : (eLpNorm (OMA.S_mo_496093.conv μ f ψ) 2 μ).toReal ≤
          C * (eLpNorm f p μ).toReal := by
        have h1 := hC_bound f ψ hf_mem hψ_mem
        rw [hψ_norm, mul_one] at h1
        have h2 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_mem.eLpNorm_lt_top.ne) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at h2
        exact h2
      calc ∫ x, ψ x * OMA.S_mo_496093.conv μ f ψ x ∂μ
          ≤ (eLpNorm ψ 2 μ).toReal * (eLpNorm (OMA.S_mo_496093.conv μ f ψ) 2 μ).toReal := hcs
        _ = (eLpNorm (OMA.S_mo_496093.conv μ f ψ) 2 μ).toReal := by rw [hψ_norm, ENNReal.toReal_one, one_mul]
        _ ≤ C * (eLpNorm f p μ).toReal := hcb
    exact hlow.trans hup
  -- Take `N` large enough to contradict `1 / 2 ≤ C * ‖f_N‖_p`
  by_cases hp_top : p = ⊤
  · let A : ℝ := C * ((eLpNorm φ₀ ⊤ μ).toReal / ∫ x, φ₀ x ∂μ)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * A)
    let N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    obtain ⟨f, hf_cont, hf_supp, hf_nn, hf_int, hbound_top, _⟩ := hlower N' hN'_pos
    have h1 := hhalf_le f hf_cont hf_supp hf_nn hf_int
    have h2 : (eLpNorm f p μ).toReal ≤ (N' : ℝ)⁻¹ * (eLpNorm φ₀ ⊤ μ).toReal / ∫ x, φ₀ x ∂μ := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound_top hp_top)
      rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        ENNReal.toReal_nonneg) hI₀_pos.le)] at hle
      exact hle
    have h3 : (1 / 2 : ℝ) ≤ (N' : ℝ)⁻¹ * A := by
      calc (1 / 2 : ℝ) ≤ C * (eLpNorm f p μ).toReal := h1
        _ ≤ C * ((N' : ℝ)⁻¹ * (eLpNorm φ₀ ⊤ μ).toReal / ∫ x, φ₀ x ∂μ) :=
            mul_le_mul_of_nonneg_left h2 hC_nn
        _ = (N' : ℝ)⁻¹ * A := by simp only [A]; ring
    have hN'_gt : 2 * A < (N' : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
    have hN'_posR : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
    have h4 : (N' : ℝ)⁻¹ * A < 1 / 2 := by
      rw [inv_mul_lt_iff₀ hN'_posR]
      linarith
    exact not_lt_of_ge h3 h4
  · let r : ℝ := p.toReal
    have hr_gt1 : 1 < r := by
      have h1 : (1 : ℝ≥0∞).toReal < p.toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
      simpa using h1
    have hexp_pos : 0 < 1 - 1 / r := by
      rw [sub_pos, div_lt_one (zero_lt_one.trans hr_gt1)]
      exact hr_gt1
    let A : ℝ := C * ((eLpNorm φ₀ p μ).toReal / ∫ x, φ₀ x ∂μ)
    have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 1 / r)) * A) atTop (𝓝 (0 * A)) :=
      ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).mul_const A
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / r - 1) * A) atTop (𝓝 0) := by
      have heq : -(1 - 1 / r) = 1 / r - 1 := by ring
      simpa [heq, zero_mul] using htend0
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 (1 / 2) (by norm_num))
    let N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    obtain ⟨f, hf_cont, hf_supp, hf_nn, hf_int, _, hbound_fin⟩ := hlower N' hN'_pos
    have h1 := hhalf_le f hf_cont hf_supp hf_nn hf_int
    have h2 : (eLpNorm f p μ).toReal ≤
        (N' : ℝ) ^ (1 / r - 1) * ((eLpNorm φ₀ p μ).toReal / ∫ x, φ₀ x ∂μ) := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound_fin hp_top)
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (div_nonneg ENNReal.toReal_nonneg hI₀_pos.le))] at hle
      exact hle
    have h3 : (1 / 2 : ℝ) ≤ (N' : ℝ) ^ (1 / r - 1) * A := by
      calc (1 / 2 : ℝ) ≤ C * (eLpNorm f p μ).toReal := h1
        _ ≤ C * ((N' : ℝ) ^ (1 / r - 1) * ((eLpNorm φ₀ p μ).toReal / ∫ x, φ₀ x ∂μ)) :=
            mul_le_mul_of_nonneg_left h2 hC_nn
        _ = (N' : ℝ) ^ (1 / r - 1) * A := by simp only [A]; ring
    exact not_lt_of_ge h3 (hN N' (le_max_left N 1))

end MainProof

end OMA.Mo496093Proof

theorem OMA.solution : type_of% @OMA.S_mo_496093.main := by
  intro G _ _ _ _ _ _ _ μ _ hReg hAmen p hp hconv
  have : μ.Regular := hReg
  exact OMA.Mo496093Proof.main_theorem hAmen hp hconv
