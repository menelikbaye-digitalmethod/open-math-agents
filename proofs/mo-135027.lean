import OMAStatements.S_mo_135027
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

-- Laren-Hagen (Codex, GPT-6)
-- Outcomes are countable sets of times. A cone above a countable set has probability one.
open MeasureTheory Filter Set
open scoped Topology ENNReal
private abbrev Outcomes := {s : Set ℝ // s.Countable}
private def Large (U : Set Outcomes) := ∃ s : Outcomes, ∀ w : Outcomes, s.val ⊆ w.val → w ∈ U
private lemma large_mono {U V : Set Outcomes} (h : U ⊆ V) : Large U → Large V := by
  rintro ⟨s,hs⟩
  exact ⟨s,fun w hw => h (hs w hw)⟩
private lemma large_univ : Large univ := ⟨⟨∅,countable_empty⟩,fun _ _ => trivial⟩
private lemma large_meet {U V : Set Outcomes} (hu : Large U) (hv : Large V) : (U ∩ V).Nonempty := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  let w : Outcomes := ⟨s.val ∪ t.val, s.property.union t.property⟩
  exact ⟨w, hs w subset_union_left, ht w subset_union_right⟩
private lemma large_not {U V : Set Outcomes} (hd : Disjoint U V) (hu : Large U) : ¬ Large V :=
  fun hv => Set.disjoint_iff_inter_eq_empty.mp hd ▸ (large_meet hu hv) |>.ne_empty rfl
/-- Countably many prescribed sets of observations can be satisfied simultaneously. -/
private lemma large_inter (s : ℕ → Set Outcomes) (h : ∀ i, Large (s i)) : Large (⋂ i, s i) := by
  choose t ht using h
  refine ⟨⟨⋃ i, (t i).val, countable_iUnion fun i => (t i).property⟩, ?_⟩
  intro w hw
  exact mem_iInter.mpr fun i => ht i w ((subset_iUnion (fun j => (t j).val) i).trans hw)
private lemma large_alt {s : ℕ → Set Outcomes} (h : ∀ i, Large (s i) ∨ Large (s i)ᶜ)
    (hn : ¬ ∃ i, Large (s i)) : Large (⋃ i, s i)ᶜ := by
  rw [compl_iUnion]
  exact large_inter _ fun i => (h i).resolve_left (fun hi => hn ⟨i,hi⟩)
private instance outcomeMeas : MeasurableSpace Outcomes where
  MeasurableSet' U := Large U ∨ Large Uᶜ
  measurableSet_empty := Or.inr (by simpa using large_univ)
  measurableSet_compl := by intro s h; simpa using h.symm
  measurableSet_iUnion := by
    intro s h
    by_cases hex : ∃ i, Large (s i)
    · obtain ⟨i,hi⟩ := hex
      exact Or.inl (large_mono (subset_iUnion s i) hi)
    · exact Or.inr (large_alt h hex)
private noncomputable def mass (s : Set Outcomes) : ℝ≥0∞ := by
  classical exact if Large s then 1 else 0
private noncomputable def prob : Measure Outcomes := by
  classical
  apply Measure.ofMeasurable (fun s _ => mass s)
  · exact if_neg (fun ⟨s,hs⟩ => hs s Subset.rfl)
  · intro f hf hd
    by_cases hex : ∃ i, Large (f i)
    · obtain ⟨i,hi⟩ := hex
      rw [tsum_eq_single i]
      · simp [mass, hi, large_mono (subset_iUnion f i) hi]
      · intro j hj
        exact if_neg (large_not (hd hj.symm) hi)
    · have hc := large_alt hf hex
      rw [show mass (⋃ i, f i) = 0 from if_neg (large_not disjoint_compl_left hc)]
      have none (i : ℕ) : ¬ Large (f i) := fun hi => hex ⟨i,hi⟩
      simp [mass, none]
private lemma prob_apply (s : Set Outcomes) (hs : MeasurableSet s) : prob s = mass s :=
  Measure.ofMeasurable_apply s hs
private instance prob_one : IsProbabilityMeasure prob :=
  ⟨by rw [prob_apply _ MeasurableSet.univ]; simp [mass,large_univ]⟩
private lemma contains_large (t : ℝ) : Large {w : Outcomes | t ∈ w.val} :=
  ⟨⟨{t}, countable_singleton t⟩, fun w hw => hw (by simp)⟩
private lemma mem_ae (t : ℝ) : ∀ᵐ w ∂prob, t ∈ w.val := by
  apply ae_iff.mpr
  let s : Set Outcomes := {w | t ∈ w.val}
  have hs : MeasurableSet s := Or.inl (contains_large t)
  change prob sᶜ = 0
  rw [prob_apply _ hs.compl]
  exact if_neg (large_not disjoint_compl_right (contains_large t))
/-- At each fixed time the path is almost surely zero, and on each outcome it is one almost everywhere. -/
private noncomputable def path (w : Outcomes) (t : ℝ) : ℝ := by
  classical exact if t ∈ w.val then 0 else 1

theorem OMA.solution : type_of% @OMA.S_mo_135027.main := by
  classical
  intro claim
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  have hm : μ univ = 1 := by simp [μ,Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hm]; norm_num⟩
  let oneF := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp (fun _ => (1:ℝ))
  have hone : (⇑oneF) =ᵐ[μ] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  have hne : oneF ≠ 0 := by
    intro hz
    rw [hz] at hone
    have eq := (Lp.coeFn_zero ℝ 2 μ).symm.trans hone
    have hn : ∀ᵐ t ∂μ, False := eq.mono fun t e => one_ne_zero e.symm
    simpa [ae_iff,hm] using hn
  have h := claim Outcomes prob 0 1 (fun _ => path) (fun _ _ => 0)
    (fun _ _ => oneF) (fun _ => 0) (fun _ => measurable_const) measurable_const
    (fun _ t _ => Measurable.ite (show MeasurableSet {w : Outcomes | t ∈ w.val} from Or.inl (contains_large t))
      measurable_const measurable_const) (fun _ _ => measurable_const)
    (fun _ w => hone.trans ((w.property.ae_notMem μ).mono (fun t ht => by simp [path,ht])))
    (fun _ => Lp.coeFn_zero ℝ 2 μ)
  have hfin (k : ℕ) (t : Fin k → Icc (0:ℝ) 1)
      (g : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
      (∫ w, g (fun i => path w (t i)) ∂prob) = ∫ _w, g (fun _ => 0) ∂prob := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i : Fin k => mem_ae (t i))] with w hw
    congr 1
    funext i
    simp [path, hw i]
  specialize h (fun k t g => by simpa only [hfin k t g] using
    (tendsto_const_nhds (x := ∫ _w, g (fun _ => 0) ∂prob) (f := (atTop : Filter PNat))))
    (fun ε hε => ⟨{oneF}, isCompact_singleton, fun n => by simpa using hε⟩)
  let test := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : Lp ℝ 2 μ => min ‖u‖ 1) (continuous_norm.min continuous_const) 1
    (fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact min_le_right _ _)
  have lim := h test
  simp only [integral_const, probReal_univ, one_smul] at lim
  have he := tendsto_nhds_unique lim (tendsto_const_nhds (x := test oneF))
  change min ‖(0 : Lp ℝ 2 μ)‖ 1 = min ‖oneF‖ 1 at he
  simp only [norm_zero, min_eq_left zero_le_one] at he
  exact (lt_min (norm_pos_iff.mpr hne) zero_lt_one).ne he
