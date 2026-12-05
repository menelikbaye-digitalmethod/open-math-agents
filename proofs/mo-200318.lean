import OMAStatements.S_mo_200318
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ProjectionCounterexample
open OMA.S_mo_200318
open Set MeasureTheory
open scoped Topology

/-- Unique nearest point of `{-1, 1}` on the open punctured line. -/
noncomputable def nearest (x : ℝ) : ℝ := if x < 0 then -1 else 1

def locallyConstantOn (g : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, g y = g x

noncomputable def l1Dist (Ω : Set ℝ) (g₁ g₂ : ℝ → ℝ) : ℝ :=
  ∫ x in Ω, |g₁ x - g₂ x|

open scoped ContDiff ENNReal

private def flat : Jet ℝ ℝ := 0

private lemma locally_smooth {g : ℝ → ℝ} {Ω : Set ℝ} (hg : locallyConstantOn g Ω) :
    ContDiffOn ℝ ∞ g Ω := by
  intro x hx
  have eqv : g =ᶠ[𝓝 x] (fun _ => g x) := hg x hx
  exact (contDiffAt_const.congr_of_eventuallyEq eqv).contDiffWithinAt

private lemma locally_sobolev {g : ℝ → ℝ} {Ω : Set ℝ}
    (hg : locallyConstantOn g Ω) (hi : IntegrableOn g Ω) :
    Sobolev volume Ω 1 2 g flat := by
  refine ⟨memLp_one_iff_integrable.mpr hi, fun k _ => ?_, ?_⟩
  · change MemLp (0 : ℝ → (ℝ [×(k+1)]→L[ℝ] ℝ)) 1 (volume.restrict Ω)
    exact MemLp.zero (ε := (ℝ [×(k+1)]→L[ℝ] ℝ)) (μ := volume.restrict Ω) (p := 1)
  intro K hK hcompact
  refine ⟨fun _ => g, fun _ => locally_smooth hg, ?_, ?_⟩
  · simp
  intro k _
  have he : iteratedFDeriv ℝ (k+1) g =ᵐ[volume.restrict K] 0 := by
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
    have eqv : g =ᶠ[𝓝 x] (fun _ => g x) := hg x (hK hx)
    rw [(eqv.iteratedFDeriv (𝕜 := ℝ) (k+1)).eq_of_nhds]
    simp [iteratedFDeriv_const_of_ne]
  have hn : eLpNorm (iteratedFDeriv ℝ (k+1) g - flat k) 1 (volume.restrict K) = 0 := by
    change eLpNorm (iteratedFDeriv ℝ (k+1) g - 0) 1 _ = 0
    rw [sub_zero, eLpNorm_congr_ae he]
    exact eLpNorm_zero (ε := (ℝ [×(k+1)]→L[ℝ] ℝ)) (μ := volume.restrict K) (p := 1)
  simp [hn]

private lemma lp_one_dist (Ω : Set ℝ) (g h : ℝ → ℝ)
    (hg : IntegrableOn g Ω) (hh : IntegrableOn h Ω) :
    (eLpNorm (g - h) 1 (volume.restrict Ω)).toReal = l1Dist Ω g h := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (hg.sub hh).aestronglyMeasurable]
  rfl

private lemma sum_flat (Ω : Set ℝ) (g h : ℝ → ℝ)
    (hg : IntegrableOn g Ω) (hh : IntegrableOn h Ω) :
    (∑ k ∈ Finset.range (2+1), orderDist (volume.restrict Ω) 1 g h flat flat k) =
      l1Dist Ω g h := by
  have hz (k : ℕ) : orderDist (volume.restrict Ω) 1 g h flat flat (k+1) = 0 := by
    simp only [orderDist, sub_self]
    rw [eLpNorm_zero (ε := (ℝ [×(k+1)]→L[ℝ] ℝ))]
    rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hz 1,hz 0,add_zero,add_zero]
  exact lp_one_dist Ω g h hg hh

private lemma smooth_nearest : ContDiffOn ℝ ∞ nearest {y | y ≠ 0} := by
  apply locally_smooth
  intro x hx
  rcases lt_or_gt_of_ne hx with hn | hp
  · filter_upwards [gt_mem_nhds hn] with y hy
    simp [nearest,hy,hn]
  · filter_upwards [lt_mem_nhds hp] with y hy
    simp [nearest,not_lt.mpr hy.le,not_lt.mpr hp.le]

private lemma two_embedded : Embedded ({-1,1} : Set ℝ) := by
  refine ⟨⊥, ?_⟩
  intro a ha
  refine ⟨{z | z ≠ -a}, isOpen_ne, ?_, fun z => z-a, (contDiff_id.sub contDiff_const).contDiffOn, ?_, ?_⟩
  · rcases ha with ha | ha
    · change a = -1 at ha; subst a; norm_num
    · change a = 1 at ha; subst a; norm_num
  · rw [(hasFDerivAt_sub_const (𝕜 := ℝ) (x := a) a).fderiv]
    exact Function.bijective_id
  · intro y hy
    change y ≠ -a at hy
    simp only [Submodule.mem_bot, Set.mem_insert_iff,Set.mem_singleton_iff, sub_eq_zero] at *
    rcases ha with rfl | rfl <;> simp_all

private lemma nearest_spec (y : ℝ) (hy : y ≠ 0) :
    nearest y ∈ ({-1,1} : Set ℝ) ∧ ∀ z ∈ ({-1,1} : Set ℝ),
      dist y (nearest y) ≤ dist y z ∧ (dist y (nearest y) = dist y z → z = nearest y) := by
  rcases lt_or_gt_of_ne hy with hn|hp
  · have h : |y - (-1)| < |y - 1| := by
      rw [abs_of_neg (by linarith : y-1 < 0),abs_lt]; constructor <;> linarith
    simp only [sub_neg_eq_add] at h
    simp [nearest,hn, Real.dist_eq,h.le,h.ne]
  · have h : |y-1| < |y-(-1)| := by
      rw [abs_of_pos (by linarith : 0 < y-(-1)),abs_lt]; constructor <;> linarith
    simp only [sub_neg_eq_add] at h
    simp [nearest,not_lt.mpr hp.le,Real.dist_eq,h.le,h.ne]
private def SpecialClaim : Prop :=
  ∀ Ω : Set ℝ, IsOpen Ω → Ω ⊆ Icc 0 1 →
    ∃ C h : ℝ, 0 < C ∧ 0 < h ∧
      ∀ g₁ g₂ : ℝ → ℝ, locallyConstantOn g₁ Ω → locallyConstantOn g₂ Ω →
        IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
        (∀ x ∈ Ω, g₁ x ≠ 0 ∧ g₂ x ≠ 0) →
        l1Dist Ω g₁ (fun _ => 1) ≤ h → l1Dist Ω g₂ (fun _ => 1) ≤ h →
        l1Dist Ω (nearest ∘ g₁) (nearest ∘ g₂) ≤ C * l1Dist Ω g₁ g₂

private theorem specialize (hmain : type_of% @OMA.S_mo_200318.main) : SpecialClaim := by
  intro Ω hΩ hsub
  have bounded : Bornology.IsBounded Ω := isCompact_Icc.isBounded.subset hsub
  have finite : volume Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have hf : IntegrableOn (fun _ : ℝ => (1:ℝ)) Ω := integrableOn_const finite
  have localOne : locallyConstantOn (fun _ : ℝ => (1:ℝ)) Ω := fun _ _ => .of_forall fun _ => rfl
  have hM : IsCompact ({-1,1} : Set ℝ) := (Set.finite_singleton (1:ℝ)).insert (-1) |>.isCompact
  have hU : IsOpen {y : ℝ | y ≠ 0} := isOpen_ne
  have hsubU : ({-1,1} : Set ℝ) ⊆ {y | y ≠ 0} := by
    intro x hx; rcases hx with rfl | hx
    · norm_num
    · change x = 1 at hx; subst x; norm_num
  obtain ⟨C,h,hC,hh,est⟩ := hmain ℝ ℝ volume Ω hΩ bounded _ _ _ hM two_embedded hU hsubU
    smooth_nearest (fun y hy => nearest_spec y hy) 1 2 (by simp) (by norm_num)
    (fun _ => 1) flat (locally_sobolev localOne hf) (by simp)
  refine ⟨C,h,hC,hh,?_⟩
  intro g₁ g₂ l₁ l₂ i₁ i₂ nonzero b₁ b₂
  have good := est g₁ g₂ flat flat (locally_sobolev l₁ i₁) (locally_sobolev l₂ i₂)
    ((ae_restrict_mem hΩ.measurableSet).mono nonzero)
    (by rwa [sum_flat _ _ _ i₁ hf]) (by rwa [sum_flat _ _ _ i₂ hf]) 0 (by omega)
  obtain ⟨D,hd,bd⟩ := good
  have hproj := memLp_one_iff_integrable.mp hd.1
  change (eLpNorm ((nearest ∘ g₁ - nearest ∘ g₂) - 0) 1 (volume.restrict Ω)).toReal ≤
    C * (eLpNorm (g₁-g₂) 1 (volume.restrict Ω)).toReal at bd
  rw [sub_zero,lp_one_dist _ _ _ i₁ i₂,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hproj.aestronglyMeasurable] at bd
  exact bd

open Filter
private noncomputable def lower (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 2)
private noncomputable def upper (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 1)
private def cell (n : ℕ) : Set ℝ := Ioo (lower n) (upper n)
private def domain : Set ℝ := ⋃ n, cell n

private lemma lower_pos (n : ℕ) : 0 < lower n := by unfold lower; positivity
private lemma upper_pos (n : ℕ) : 0 < upper n := by unfold upper; positivity
private lemma lower_lt_upper (n : ℕ) : lower n < upper n := by
  unfold lower upper
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma upper_le_lower {n m : ℕ} (h : n < m) : upper m ≤ lower n := by
  have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  unfold upper lower
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma cell_disjoint (n m : ℕ) (hne : n ≠ m) : Disjoint (cell n) (cell m) := by
  rw [Set.disjoint_left]
  intro x hx hy
  change lower n < x ∧ x < upper n at hx
  change lower m < x ∧ x < upper m at hy
  rcases lt_or_gt_of_ne hne with h | h
  · have := upper_le_lower h
    linarith [hy.2, hx.1]
  · have := upper_le_lower h
    linarith [hx.2, hy.1]

private lemma cell_subset (n : ℕ) : cell n ⊆ domain := subset_iUnion cell n
private lemma open_cell (n : ℕ) : IsOpen (cell n) := isOpen_Ioo
private lemma domain_open : IsOpen domain := isOpen_iUnion open_cell

private lemma domain_bounded : domain ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  change lower n < x ∧ x < upper n at hn
  refine ⟨(lower_pos n).le.trans hn.1.le, hn.2.le.trans ?_⟩
  unfold upper
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def testMap (n : ℕ) (a : ℝ) : ℝ → ℝ := by
  classical
  exact (cell n).piecewise (fun _ => a) (fun _ => 1)

private lemma testMap_locallyConstant (n : ℕ) (a : ℝ) : locallyConstantOn (testMap n a) domain := by
  intro x hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  filter_upwards [(open_cell m).mem_nhds hm] with y hy
  classical
  by_cases h : m = n
  · subst m
    simp [testMap, Set.piecewise_eq_of_mem, hm, hy]
  · have hdis : Disjoint (cell m) (cell n) := cell_disjoint _ _ h
    have hxm : x ∉ cell n := fun hxn => Set.disjoint_left.mp hdis hm hxn
    have hym : y ∉ cell n := fun hyn => Set.disjoint_left.mp hdis hy hyn
    simp [testMap, Set.piecewise_eq_of_notMem, hxm, hym]

private lemma testMap_integrable (n : ℕ) (a : ℝ) : IntegrableOn (testMap n a) domain := by
  classical
  have hfin : (volume : Measure ℝ) domain ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono domain_bounded)
  have hcap (s : Set ℝ) : ((volume : Measure ℝ).restrict domain) s ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin ?_
    calc
      ((volume : Measure ℝ).restrict domain) s ≤ (volume.restrict domain) univ :=
        measure_mono (subset_univ s)
      _ = volume domain := Measure.restrict_apply_univ domain
  exact Integrable.piecewise (open_cell n).measurableSet
    (integrableOn_const (hcap _)) (integrableOn_const (hcap _))

private lemma testMap_ne_zero (n : ℕ) (a : ℝ) (ha : a ≠ 0) (x : ℝ) : testMap n a x ≠ 0 := by
  by_cases hx : x ∈ cell n <;> simp [testMap, Set.piecewise, hx, ha]

private lemma testMap_one (n : ℕ) : testMap n 1 = fun _ => 1 := by
  ext x
  by_cases hx : x ∈ cell n <;> simp [testMap, Set.piecewise, hx]

private lemma l1Dist_testMap (n : ℕ) (a b : ℝ) :
    l1Dist domain (testMap n a) (testMap n b) = (upper n - lower n) * |a - b| := by
  have hf : (fun x => |testMap n a x - testMap n b x|) =
      (cell n).indicator (fun _ => |a - b|) := by
    ext x
    by_cases hx : x ∈ cell n <;> simp [testMap, Set.piecewise, hx]
  unfold l1Dist
  rw [hf, integral_indicator (open_cell n).measurableSet,
    Measure.restrict_restrict (open_cell n).measurableSet, Set.inter_eq_left.mpr (cell_subset n),
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def]
  rw [cell, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (lower_lt_upper n).le)]

private lemma testMap_nearest (n : ℕ) (a : ℝ) :
    nearest ∘ testMap n a = testMap n (nearest a) := by
  ext x
  by_cases hx : x ∈ cell n <;> simp [testMap, Set.piecewise, hx, nearest]

private lemma exists_short_cell (h : ℝ) (hh : 0 < h) :
    ∃ n : ℕ, 2 * (upper n - lower n) < h := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / h)
  refine ⟨n, ?_⟩
  have hden : 2 / h < 2 * (n : ℝ) + 1 := hn.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmul : 2 < (2 * (n : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hden
  have hu : 2 * upper n < h := by
    unfold upper
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).2
    simpa [mul_comm] using hmul
  linarith [lower_pos n]

private theorem fails : ¬ SpecialClaim := by
  intro hmain
  obtain ⟨C, h, hC, hh, hEstimate⟩ := hmain domain domain_open domain_bounded
  obtain ⟨n, hn⟩ := exists_short_cell h hh
  let a : ℝ := 1 / (C + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    change 1 / (C + 1) < 1
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hCa : C * a < 1 := by
    change C * (1 / (C + 1)) < 1
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hdpos : 0 < upper n - lower n := sub_pos.mpr (lower_lt_upper n)
  have hclose (b : ℝ) (hb : |b - 1| ≤ 2) :
      l1Dist domain (testMap n b) (fun _ => 1) ≤ h := by
    rw [← testMap_one n, l1Dist_testMap]
    calc
      (upper n - lower n) * |b - 1| ≤ (upper n - lower n) * 2 :=
        mul_le_mul_of_nonneg_left hb hdpos.le
      _ ≤ h := by linarith
  have h := hEstimate (testMap n a) (testMap n (-a))
    (testMap_locallyConstant _ _) (testMap_locallyConstant _ _)
    (testMap_integrable _ _) (testMap_integrable _ _)
    (fun x _ => ⟨testMap_ne_zero _ _ ha.ne' x, testMap_ne_zero _ _ (neg_ne_zero.mpr ha.ne' ) x⟩)
    (hclose a (by rw [abs_le]; constructor <;> linarith))
    (hclose (-a) (by rw [abs_le]; constructor <;> linarith))
  rw [testMap_nearest, testMap_nearest, l1Dist_testMap, l1Dist_testMap] at h
  have han : ¬ a < 0 := not_lt_of_ge ha.le
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  rw [nearest, nearest, if_neg han, if_pos hneg] at h
  rw [abs_of_nonneg (show 0 ≤ a - -a by linarith),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - -1)] at h
  have hlt := mul_lt_mul_of_pos_right hCa (show 0 < 2 * (upper n - lower n) by positivity)
  nlinarith only [h, hlt]

end ProjectionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200318.main) :=
  fun h => ProjectionCounterexample.fails (ProjectionCounterexample.specialize h)
