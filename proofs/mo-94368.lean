import OMAStatements.S_mo_94368
import Mathlib

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology unitInterval
open OMA.S_mo_94368

namespace OMA.P_mo_94368

noncomputable def bit (A : Set ℤ) (z : ℤ) : ℝ :=
  A.indicator (fun _ => 1) z

theorem bit_range (A : Set ℤ) (z : ℤ) : bit A z ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hz : z ∈ A <;> simp [bit, hz]

noncomputable def average (start : ℕ → ℤ) (A : Set ℤ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), bit A (start n + (i : ℤ))) / ((n : ℝ) + 1)

theorem average_range (start : ℕ → ℤ) (A : Set ℤ) (n : ℕ) :
    average start A n ∈ Icc (0 : ℝ) 1 := by
  rw [average, mem_Icc]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (bit_range A _).1) (by positivity)
  · refine (div_le_one (by positivity)).2 ?_
    calc
      (∑ i ∈ Finset.range (n + 1), bit A (start n + (i : ℤ))) ≤
          ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (bit_range A _).2
      _ = _ := by simp

theorem average_add (start : ℕ → ℤ) (A B : Set ℤ) (h : Disjoint A B) (n : ℕ) :
    average start (A ∪ B) n = average start A n + average start B n := by
  have hbit (z : ℤ) : bit (A ∪ B) z = bit A z + bit B z := by
    classical
    by_cases ha : z ∈ A
    · have hb : z ∉ B := fun hb => Set.disjoint_left.mp h ha hb
      simp [bit, ha, hb]
    · by_cases hb : z ∈ B <;> simp [bit, ha, hb]
  simp_rw [average, hbit, Finset.sum_add_distrib, add_div]

def translateSet (A : Set ℤ) (t : ℤ) : Set ℤ := {z | z + t ∈ A}

theorem shift_difference (start : ℕ → ℤ) (A : Set ℤ) (n : ℕ) :
    average start (translateSet A 1) n - average start A n =
      (bit A (start n + (n : ℤ) + 1) - bit A (start n)) / ((n : ℝ) + 1) := by
  classical
  have hbit (z : ℤ) : bit (translateSet A 1) z = bit A (z + 1) := by
    by_cases hz : z + 1 ∈ A <;> simp [bit, translateSet, hz]
  let f : ℕ → ℝ := fun i => bit A (start n + (i : ℤ))
  have hshift : (∑ i ∈ Finset.range (n + 1), f (i + 1)) -
      (∑ i ∈ Finset.range (n + 1), f i) = f (n + 1) - f 0 := by
    simpa only [Finset.sum_sub_distrib] using Finset.sum_range_sub f (n + 1)
  simp only [average, hbit, ← sub_div]
  simpa [f, Int.natCast_add, add_assoc] using
    congrArg (fun x : ℝ => x / ((n : ℝ) + 1)) hshift

theorem shift_vanishes (start : ℕ → ℤ) (A : Set ℤ) :
    Tendsto (fun n => average start (translateSet A 1) n - average start A n) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd :
      Tendsto (fun n => |average start (translateSet A 1) n - average start A n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hInv
    rw [shift_difference, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1), ← one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ := bit_range A (start n + (n : ℤ) + 1)
    have h₂ := bit_range A (start n)
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hd

theorem translate_all (value : Set ℤ → ℝ)
    (h : ∀ A, value (translateSet A 1) = value A) (A : Set ℤ) (t : ℤ) :
    value (translateSet A t) = value A := by
  have hstep (t : ℤ) : value (translateSet A (t + 1)) = value (translateSet A t) := by
    convert h (translateSet A t) using 2
    ext z
    simp only [translateSet, mem_ofPred_eq]
    rw [add_comm t 1, add_assoc]
  induction t using Int.inductionOn' (b := 0) with
  | zero => simp [translateSet]
  | succ t _ ih => exact (hstep t).trans ih
  | pred t _ ih => exact (hstep (t - 1)).symm.trans (by simpa using ih)

-- Take one common free ultrafilter for the averages of all subsets.
theorem exists_mean (start : ℕ → ℤ) (A : Set ℤ) (c : ℝ)
    (hconst : ∀ n, average start A n = c) :
    ∃ m : InvariantMean, m.value A = c := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim (B : Set ℤ) : ∃ x ∈ Icc (0 : ℝ) 1, Tendsto (average start B) u (𝓝 x) := by
    apply isCompact_Icc.ultrafilter_le_nhds (u.map (average start B))
    rw [Ultrafilter.coe_map, le_principal_iff]
    change ∀ᶠ n in (u : Filter ℕ), average start B n ∈ Icc (0 : ℝ) 1
    exact Filter.Eventually.of_forall (average_range start B)
  choose value hvalue hconv using hlim
  have hstep (B : Set ℤ) : value (translateSet B 1) = value B := by
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((hconv (translateSet B 1)).sub (hconv B))
      ((shift_vanishes start B).mono_left hu)
  refine ⟨⟨value, fun B => (hvalue B).1, ?_, ?_, translate_all value hstep⟩, ?_⟩
  · apply tendsto_nhds_unique (hconv univ)
    refine tendsto_const_nhds.congr (fun n => ?_)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [average, bit, hn]
  · intro B C hBC
    apply tendsto_nhds_unique (hconv (B ∪ C))
    exact ((hconv B).add (hconv C)).congr (fun n => (average_add start B C hBC n).symm)
  · apply tendsto_nhds_unique (hconv A)
    exact tendsto_const_nhds.congr (fun n => (hconst n).symm)

noncomputable def fair : Measure (Set ℤ) :=
  setBernoulli univ ⟨1 / 2, by norm_num⟩

instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

def cylinderEvent (b : Prop) (s : Finset ℤ) : Set (Set ℤ) :=
  {A | ∀ z ∈ s, (z ∈ A) = b}

theorem measurable_cylinder (b : Prop) (s : Finset ℤ) :
    MeasurableSet (cylinderEvent b s) := by
  have h : cylinderEvent b s = ⋂ z ∈ (s : Set ℤ), {A | (z ∈ A) = b} := by
    ext A
    simp [cylinderEvent]
  rw [h]
  refine MeasurableSet.biInter s.finite_toSet.countable fun z _ => ?_
  exact (measurable_set_mem z) (measurableSet_singleton b)

theorem measure_cylinder (b : Prop) (s : Finset ℤ) :
    fair (cylinderEvent b s) = ∏ _z ∈ s, (2 : ℝ≥0∞)⁻¹ := by
  classical
  rw [fair, setBernoulli_apply']
  have he :
      (fun p : ℤ → Prop => {i | p i}) ⁻¹' cylinderEvent b s =
        (s : Set ℤ).pi (fun _ => ({b} : Set Prop)) := by
    ext p
    simp [cylinderEvent, Set.mem_pi]
  rw [he, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton b)]
  apply Finset.prod_congr rfl
  intro z _
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : (↑(unitInterval.toNNReal p) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (1 / 2) = _
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hs : unitInterval.symm p = p := by
    apply Subtype.ext
    norm_num [p, unitInterval.symm]
  change (unitInterval.toNNReal p • Measure.dirac (z ∈ (univ : Set ℤ)) +
    unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False) {b} =
      (2 : ℝ≥0∞)⁻¹
  rw [hs]
  by_cases hb : b
  · simp [eq_true hb, hp]
  · simp [eq_false hb, hp]

noncomputable def block (n k : ℕ) : Finset ℤ :=
  Finset.Ico ((k : ℤ) * (n + 1)) (((k : ℤ) + 1) * (n + 1))

theorem card_block (n k : ℕ) : (block n k).card = n + 1 := by
  rw [block, Int.card_Ico]
  have he : ((k : ℤ) + 1) * ((n : ℤ) + 1) - (k : ℤ) * ((n : ℤ) + 1) =
      ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [he, Int.toNat_natCast]

theorem blocks_disjoint (n : ℕ) : Pairwise (Disjoint on block n) := by
  suffices h : ∀ i j : ℕ, i < j → Disjoint (block n i) (block n j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro i j hij
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  rw [block, Finset.mem_Ico] at hz₁ hz₂
  have hcast : (i : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hbound := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ (n : ℤ) + 1)
  exact (not_lt_of_ge (hbound.trans hz₂.1)) hz₁.2

theorem indep_blocks (b : Prop) (n : ℕ) :
    iIndepSet (fun k => cylinderEvent b (block n k)) fair := by
  classical
  apply (iIndepSet_iff_meas_biInter fun k => measurable_cylinder b (block n k)).2
  intro s
  have he : (⋂ k ∈ (s : Set ℕ), cylinderEvent b (block n k)) =
      cylinderEvent b (s.biUnion (block n)) := by
    apply Set.ext
    intro A
    simp only [mem_iInter, Finset.mem_coe, cylinderEvent, mem_ofPred_eq]
    constructor
    · intro h z hz
      obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz
      exact h k hk z hzk
    · intro h k hk z hz
      exact h z (Finset.mem_biUnion.mpr ⟨k, hk, hz⟩)
  change fair (⋂ k ∈ (s : Set ℕ), cylinderEvent b (block n k)) = _
  rw [he]
  simp only [measure_cylinder]
  exact Finset.prod_biUnion (fun i _ j _ hij => blocks_disjoint n hij)

theorem ae_block (b : Prop) (n : ℕ) :
    ∀ᵐ A ∂fair, ∃ k, A ∈ cylinderEvent b (block n k) := by
  have hmeas k := measurable_cylinder b (block n k)
  have hmass (k : ℕ) : fair (cylinderEvent b (block n k)) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    rw [measure_cylinder, Finset.prod_const, card_block]
  have hsum : (∑' k, fair (cylinderEvent b (block n k))) = ∞ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ (by simp))
  have hlim := measure_limsup_eq_one hmeas (indep_blocks b n) hsum
  have hae : ∀ᵐ A ∂fair, A ∈ limsup (fun k => cylinderEvent b (block n k)) atTop := by
    exact (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hmeas).nullMeasurableSet).2
      (hlim.trans (measure_univ (μ := fair)).symm)
  filter_upwards [hae] with A hA
  exact (mem_limsup_iff_frequently_mem.mp hA).exists

theorem average_on_blocks (A : Set ℤ) (b : Prop) (c : ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, A ∈ cylinderEvent b (block n (k n)))
    (hc : ∀ z : ℤ, (z ∈ A) = b → bit A z = c) (n : ℕ) :
    average (fun n => (k n : ℤ) * (n + 1)) A n = c := by
  have hbit (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      bit A ((k n : ℤ) * (n + 1) + i) = c := by
    apply hc
    apply hk n
    rw [block, Finset.mem_Ico]
    have hi' : (i : ℤ) < (n : ℤ) + 1 := by exact_mod_cast Finset.mem_range.mp hi
    constructor
    · have : 0 ≤ (i : ℤ) := by positivity
      omega
    · linarith [show ((k n : ℤ) + 1) * ((n : ℤ) + 1) =
          (k n : ℤ) * ((n : ℤ) + 1) + ((n : ℤ) + 1) by ring]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [average, Finset.sum_congr rfl hbit]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ c hn

end OMA.P_mo_94368

open OMA.P_mo_94368

theorem OMA.solution : type_of% @OMA.S_mo_94368.main := by
  classical
  change ∀ᵐ A ∂fair, ∃ m₁ m₂ : InvariantMean, m₁.value A ≠ m₂.value A
  have h₀ := ae_all_iff.2 (ae_block False)
  have h₁ := ae_all_iff.2 (ae_block True)
  filter_upwards [h₀, h₁] with A hA₀ hA₁
  choose k₀ hk₀ using hA₀
  choose k₁ hk₁ using hA₁
  obtain ⟨m₀, hm₀⟩ := exists_mean _ A 0 (average_on_blocks A False 0 k₀ hk₀
    fun z hz => by simp [bit, show z ∉ A from fun hz' => Eq.mp hz hz'])
  obtain ⟨m₁, hm₁⟩ := exists_mean _ A 1 (average_on_blocks A True 1 k₁ hk₁
    fun z hz => by simp [bit, show z ∈ A from Eq.mpr hz trivial])
  exact ⟨m₀, m₁, by simp [hm₀, hm₁]⟩
