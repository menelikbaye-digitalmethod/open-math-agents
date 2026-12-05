import OMAStatements.S_mo_259501
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace OMA.S_mo_259501

private theorem measurableSet_box {n : ℕ} (a : Fin n → ℝ) :
    MeasurableSet (box a) := by
  have h : box a = ⋂ i : Fin n, (fun x : Fin n → ℝ => |x i|) ⁻¹' Iic (a i) := by
    ext x
    simp [box]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Iic.preimage (by fun_prop)

private theorem box_mono {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i ≤ b i) :
    box a ⊆ box b :=
  fun _ hx i => (hx i).trans (h i)

-- Enlarging a closed box by a positive amount gives its mass in the limit from above.
private theorem box_mass_upperSemicontinuous {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] : UpperSemicontinuous (fun a => μ (box a)) := by
  intro a c hc
  let expanded (r : ℝ) := box (fun i => a i + r)
  have intersection : (⋂ r > (0 : ℝ), expanded r) = box a := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx i
      exact le_of_forall_pos_le_add fun r hr => hx r hr i
    · intro hx r hr
      exact box_mono (fun i => le_add_of_nonneg_right hr.le) hx
  have limit : Tendsto (fun r => μ (expanded r)) (𝓝[>] (0 : ℝ)) (𝓝 (μ (box a))) := by
    rw [← intersection]
    exact tendsto_measure_biInter_gt
      (fun r _ => (measurableSet_box _).nullMeasurableSet)
      (fun _ _ _ hrs => box_mono (fun _ => add_le_add_right hrs _))
      ⟨1, zero_lt_one, measure_ne_top μ _⟩
  have close : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (expanded r) < c :=
    limit (Iio_mem_nhds hc)
  obtain ⟨r, hr, hmass⟩ :=
    (eventually_mem_nhdsWithin.and close).exists
  have nearby : ∀ᶠ b in 𝓝 a, ∀ i, b i < a i + r := by
    refine eventually_all.2 fun i => ?_
    exact (continuousAt_apply i a) (Iio_mem_nhds (lt_add_of_pos_right _ hr))
  filter_upwards [nearby] with b hb
  exact (measure_mono (box_mono fun i => (hb i).le)).trans_lt hmass

-- Compare finitely many enclosing grid boxes at each mesh size. Every limit of
-- their maximizing half-lengths along a convergent subsequence is optimal.
private theorem maxOn_of_grid {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    {B : ℝ} (hB : ∀ a ∈ K, ∀ i, 0 ≤ a i ∧ a i ≤ B) :
    ∃ best ∈ K, IsMaxOn (fun a => μ (box a)) K best := by
  classical
  let denom (m : ℕ) : ℝ := (m : ℝ) + 1
  have hdenom (m : ℕ) : 0 < denom m := by dsimp [denom]; positivity
  let grid (m : ℕ) : Set (Fin n → ℝ) :=
    (fun q : Fin n → ℕ => fun i => (q i : ℝ) / denom m) ''
      {q | ∀ i, q i ≤ ⌈denom m * B⌉₊}
  let caps (m : ℕ) : Set (Fin n → ℝ) :=
    {p ∈ grid m | ∃ a ∈ K, ∀ i, a i ≤ p i ∧ p i ≤ a i + 1 / denom m}
  have hfinite (m : ℕ) : (caps m).Finite :=
    ((Set.Finite.pi' fun _ : Fin n => finite_Iic (⌈denom m * B⌉₊)).image
      (fun q : Fin n → ℕ => fun i => (q i : ℝ) / denom m)).subset
      (fun p hp => hp.1)
  have cover (m : ℕ) (a : Fin n → ℝ) (ha : a ∈ K) :
      ∃ p ∈ caps m, ∀ i, a i ≤ p i := by
    let q (i : Fin n) : ℕ := ⌈denom m * a i⌉₊
    let p (i : Fin n) : ℝ := (q i : ℝ) / denom m
    have lower (i : Fin n) : a i ≤ p i := by
      apply (le_div_iff₀ (hdenom m)).2
      simpa [q, mul_comm] using Nat.le_ceil (denom m * a i)
    have upper (i : Fin n) : p i ≤ a i + 1 / denom m := by
      apply (div_le_iff₀ (hdenom m)).2
      rw [add_mul, div_mul_cancel₀ _ (hdenom m).ne']
      simpa [q, mul_comm] using
        (Nat.ceil_lt_add_one (mul_nonneg (hdenom m).le (hB a ha i).1)).le
    have hq (i : Fin n) : q i ≤ ⌈denom m * B⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left (hB a ha i).2 (hdenom m).le)
    exact ⟨p, ⟨⟨q, hq, rfl⟩, a, ha, fun i => ⟨lower i, upper i⟩⟩, lower⟩
  have hnonempty (m : ℕ) : (caps m).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨p, hp, _⟩ := cover m a ha
    exact ⟨p, hp⟩
  have hgridMax (m : ℕ) :
      ∃ p ∈ caps m, ∀ q ∈ caps m, μ (box q) ≤ μ (box p) :=
    Set.exists_max_image (caps m) (fun p => μ (box p)) (hfinite m) (hnonempty m)
  choose cap hcap hmax using hgridMax
  have hcompanion (m : ℕ) :
      ∃ a ∈ K, ∀ i, a i ≤ cap m i ∧ cap m i ≤ a i + 1 / denom m :=
    (hcap m).2
  choose base hbase hclose using hcompanion
  obtain ⟨best, hbest, φ, hφ, hlim⟩ := hK.tendsto_subseq hbase
  have hcaplim : Tendsto (cap ∘ φ) atTop (𝓝 best) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hleft : Tendsto (fun m => base (φ m) i) atTop (𝓝 (best i)) :=
      tendsto_pi_nhds.1 hlim i
    have hstep : Tendsto (fun m => 1 / denom (φ m)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hright : Tendsto (fun m => base (φ m) i + 1 / denom (φ m))
        atTop (𝓝 (best i)) := by simpa using hleft.add hstep
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hleft hright
      (fun m => (hclose (φ m) i).1) (fun m => (hclose (φ m) i).2)
  refine ⟨best, hbest, fun b hb => ?_⟩
  change μ (box b) ≤ μ (box best)
  by_contra! hlt
  have hnear : ∀ᶠ a in 𝓝 best, μ (box a) < μ (box b) :=
    box_mass_upperSemicontinuous μ best _ hlt
  obtain ⟨m, hm⟩ := (hcaplim.eventually hnear).exists
  obtain ⟨p, hp, hbp⟩ := cover (φ m) b hb
  exact (not_lt_of_ge ((measure_mono (box_mono hbp)).trans (hmax (φ m) p hp))) hm

private theorem standardNormal_small_interval {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ standardNormal (Icc (-δ) δ) < c := by
  have : NullSingletonClass standardNormal := by
    constructor
    intro x
    rw [standardNormal, Measure.smul_apply, measure_singleton, smul_zero]
  have : IsFiniteMeasure standardNormal := by
    constructor
    rw [standardNormal, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top
  have limit : Tendsto (fun r : ℝ => standardNormal (Icc (-r) r))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_measure_Icc (standardNormal) 0
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), standardNormal (Icc (-r) r) < c :=
    (limit.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hc)
  have bound : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hbound, hsmall⟩ :=
    (eventually_mem_nhdsWithin.and (bound.and small)).exists
  exact ⟨δ, hδ, hbound.le, hsmall⟩

-- A lower bound on every half-length gives an upper bound by the volume constraint.
private theorem widths_bounded {n : ℕ} {a : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (ha : UnitVolume a) (h : ∀ i, δ ≤ a i) :
    ∀ i, a i ≤ 1 / (2 * (2 * δ) ^ n) := by
  intro i
  let others := (Finset.univ : Finset (Fin n)).erase i
  have hprod : (∏ j ∈ others, 2 * a j) * (2 * a i) = 1 :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).trans ha.2
  have hle : (2 * δ) ^ n ≤ ∏ j ∈ others, 2 * a j := by
    calc
      (2 * δ) ^ n = ∏ _j : Fin n, (2 * δ) := by simp
      _ ≤ ∏ _j ∈ others, (2 * δ) :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
          (fun _ _ => by positivity) (fun _ _ _ => by linarith)
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity)
        (fun j _ => mul_le_mul_of_nonneg_left (h j) (by norm_num))
  apply (le_div_iff₀ (by positivity)).2
  calc
    a i * (2 * (2 * δ) ^ n) = (2 * δ) ^ n * (2 * a i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by have := ha.1 i; positivity)
    _ = 1 := hprod

end OMA.S_mo_259501

open OMA.S_mo_259501

theorem OMA.solution : type_of% @OMA.S_mo_259501.main := by
  intro n μ _ _ hmarginal
  let cube : Fin n → ℝ := fun _ => 1 / 2
  have hcube : UnitVolume cube := by
    constructor
    · intro i
      norm_num [cube]
    · have h : ∀ i, 2 * cube i = 1 := fun _ => by norm_num [cube]
      simp [h]
  by_cases positive : ∃ a, UnitVolume a ∧ 0 < μ (box a)
  · obtain ⟨a, ha, ha'⟩ := positive
    obtain ⟨δ, hδ, hδ', hsmall⟩ := standardNormal_small_interval ha'
    let B := 1 / (2 * (2 * δ) ^ n)
    have lower_bound {b : Fin n → ℝ} (hb : μ (box a) ≤ μ (box b)) :
        ∀ i, δ ≤ b i := by
      intro i
      by_contra! hi
      have subset : box b ⊆ (fun x : Fin n → ℝ => x i) ⁻¹' Icc (-δ) δ := by
        intro x hx
        exact abs_le.mp ((hx i).trans hi.le)
      have mass := measure_mono (μ := μ) subset
      rw [← Measure.map_apply (by fun_prop : Measurable (fun x : Fin n → ℝ => x i))
        measurableSet_Icc, hmarginal i] at mass
      exact (not_lt_of_ge (hb.trans mass)) hsmall
    let bounds : Set (Fin n → ℝ) := Icc (fun _ => δ) (fun _ => B)
    let volumeOne := {b : Fin n → ℝ | ∏ i, (2 * b i) = 1}
    let K := bounds ∩ volumeOne
    have feasible_of_large_mass {b : Fin n → ℝ} (hb : UnitVolume b)
        (hmass : μ (box a) ≤ μ (box b)) : b ∈ K := by
      have hl := lower_bound hmass
      exact ⟨⟨hl, widths_bounded hδ hδ' hb hl⟩, hb.2⟩
    have hclosed : IsClosed volumeOne :=
      isClosed_eq (by fun_prop) continuous_const
    have hcompact : IsCompact K := isCompact_Icc.inter_right hclosed
    have haK : a ∈ K := feasible_of_large_mass ha le_rfl
    obtain ⟨best, hbest, hmax⟩ :=
      maxOn_of_grid μ hcompact ⟨a, haK⟩
        (fun b hb i => ⟨hδ.le.trans (hb.1.1 i), hb.1.2 i⟩)
    have hbest' : UnitVolume best :=
      ⟨fun i => hδ.trans_le (hbest.1.1 i), hbest.2⟩
    refine ⟨best, hbest', fun b hb => ?_⟩
    by_cases hm : μ (box a) ≤ μ (box b)
    · exact hmax (feasible_of_large_mass hb hm)
    · exact (le_of_not_ge hm).trans (hmax haK)
  · refine ⟨cube, hcube, fun b hb => ?_⟩
    have hzero : μ (box b) = 0 := by
      by_contra hne
      exact positive ⟨b, hb, bot_lt_iff_ne_bot.mpr hne⟩
    simp [hzero]
