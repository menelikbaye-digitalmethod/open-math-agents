import OMAStatements.S_mo_490898
import Mathlib

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace OMA.P_mo_490898

private abbrev hit (μ : unitInterval → Measure ℝ) (A : Set ℝ) :=
  {x | 0 < μ x A}

private lemma hit_mono (μ : unitInterval → Measure ℝ) {A B : Set ℝ} (h : A ⊆ B) :
    hit μ A ⊆ hit μ B := fun _ hx => lt_of_lt_of_le hx (measure_mono h)

/-- Add a cell when the measure of the newly hit indices is at least twice its mass under ν.
The resulting union has mass at most one half. Each cell also satisfies the reverse
inequality on the indices that still miss the union. -/
private lemma select_cells (μ : unitInterval → Measure ℝ) (ν : Measure ℝ)
    (hm : ∀ A, MeasurableSet A → MeasurableSet (hit μ A))
    (C : ℕ → Set ℝ) (hC : ∀ i, MeasurableSet (C i)) :
    ∃ B : Set ℝ, MeasurableSet B ∧ 2 * ν B ≤ 1 ∧
      ∀ i, volume (hit μ (C i) \ hit μ B) ≤ 2 * ν (C i) := by
  classical
  let takeCell (i : ℕ) (A : Set ℝ) := 2 * ν (C i) ≤ volume (hit μ (C i) \ hit μ A)
  let U : ℕ → Set ℝ := Nat.rec ∅ fun i A => if takeCell i A then A ∪ C i else A
  have step (i : ℕ) : U (i+1) = if takeCell i (U i) then U i ∪ C i else U i := rfl
  have monoU : Monotone U := monotone_nat_of_le_succ fun i => by
    rw [step]; split <;> simp
  have mU (i : ℕ) : MeasurableSet (U i) := by
    induction i with
    | zero => exact MeasurableSet.empty
    | succ i ih => rw [step]; split <;> first | exact ih.union (hC i) | exact ih
  have cost (i : ℕ) : 2 * ν (U i) ≤ volume (hit μ (U i)) := by
    induction i with
    | zero => simp [U]
    | succ i ih =>
      rw [step]; split
      next h =>
        calc
          2 * ν (U i ∪ C i) ≤ 2 * (ν (U i) + ν (C i)) := by
            gcongr; exact measure_union_le _ _
          _ ≤ volume (hit μ (U i)) + volume (hit μ (C i) \ hit μ (U i)) := by
            rw [mul_add]; exact add_le_add ih h
          _ = volume (hit μ (U i) ∪ (hit μ (C i) \ hit μ (U i))) := by
            rw [measure_union disjoint_sdiff_self_right ((hm _ (hC i)).diff (hm _ (mU i)))]
          _ ≤ volume (hit μ (U i ∪ C i)) := measure_mono (union_subset
            (hit_mono _ subset_union_left) (sdiff_subset.trans (hit_mono _ subset_union_right)))
      next => exact ih
  refine ⟨⋃ i, U i, MeasurableSet.iUnion mU, ?_, fun i => ?_⟩
  · rw [monoU.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le fun i => (cost i).trans (prob_le_one)
  · by_cases h : takeCell i (U i)
    · have sub : C i ⊆ ⋃ j, U j :=
        (show C i ⊆ U (i+1) by rw [step, if_pos h]; exact subset_union_right).trans
          (subset_iUnion U (i+1))
      simp [sdiff_eq_empty.mpr (hit_mono μ sub)]
    · exact (measure_mono (sdiff_subset_sdiff_right (hit_mono μ (subset_iUnion U i)))).trans
        (le_of_not_ge h)

private abbrev Word (n : ℕ) := Fin n → Bool

private def initialBits (f : ℝ → ℕ → Bool) (n : ℕ) (y : ℝ) : Word n :=
  fun i => f y i

private def cell (f : ℝ → ℕ → Bool) (n : ℕ) (b : Word n) : Set ℝ :=
  initialBits f n ⁻¹' {b}

private lemma measurable_cell {f : ℝ → ℕ → Bool} (hf : Measurable f) (n : ℕ) (b : Word n) :
    MeasurableSet (cell f n b) :=
  (measurable_pi_lambda (initialBits f n) fun (i : Fin n) => (measurable_pi_apply (i : ℕ)).comp hf) (measurableSet_singleton b)

/-- A diffuse probability hits arbitrarily many cells at sufficiently fine partition levels. -/
private lemma many_cells (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    {f : ℝ → ℕ → Bool} (inj : Injective f) :
    Tendsto (fun n => ∑ b : Word n, (if 0 < ρ (cell f n b) then (1 : ℝ≥0∞) else 0))
      atTop (𝓝 ⊤) := by
  classical
  let G := {y | ∀ n, 0 < ρ (cell f n (initialBits f n y))}
  have hG : ∀ᵐ y ∂ρ, y ∈ G := by
    apply ae_all_iff.mpr
    intro n
    have h (b : Word n) : ∀ᵐ y ∂ρ, y ∈ cell f n b → 0 < ρ (cell f n b) := by
      by_cases hpos : 0 < ρ (cell f n b)
      · exact ae_of_all _ fun _ _ => hpos
      · have hz := le_antisymm (le_of_not_gt hpos) bot_le
        exact (show ∀ᵐ y ∂ρ, y ∉ cell f n b from ae_iff.mpr (by simpa using hz)).mono
          fun _ hy hmem => (hy hmem).elim
    filter_upwards [ae_all_iff.mpr h] with y hy
    exact hy (initialBits f n y) rfl
  have infG : G.Infinite := by
    intro hfin
    exact (hG.and (hfin.countable.ae_notMem ρ)).exists.elim fun _ h => h.2 h.1
  let pts := Set.Infinite.natEmbedding G infG
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro k
  let p (i : Fin (k+1)) : ℝ := (pts i).val
  have hp : Injective p := fun i j hij =>
    Fin.ext (pts.injective (Subtype.ext hij))
  have sep (i j : Fin (k+1)) :
      ∀ᶠ n : ℕ in atTop, initialBits f n (p i) = initialBits f n (p j) → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · have hd : ∃ t, f (p i) t ≠ f (p j) t := by
        by_contra! he
        exact h (hp (inj (funext he)))
      obtain ⟨t, ht⟩ := hd
      filter_upwards [eventually_gt_atTop t] with n hn
      intro he
      exact (ht (congrFun he ⟨t, hn⟩)).elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (sep i))] with n hn
  let s := Finset.univ.filter (fun b : Word n => 0 < ρ (cell f n b))
  have hc : k+1 ≤ s.card := by
    simpa using (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k+1)))) (t := s)
      (fun i => initialBits f n (p i)) (fun i _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (pts i).property n⟩) (fun i _ j _ => hn i j))
  rw [Finset.sum_boole]
  exact_mod_cast (show k < s.card by omega)

end OMA.P_mo_490898

open OMA.P_mo_490898 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490898.main) := by
  classical
  rintro ⟨μ, hprob, hdiff, h⟩
  letI (x : unitInterval) : IsProbabilityMeasure (μ x) := hprob x
  letI (x : unitInterval) : NullSingletonClass (μ x) := hdiff x
  have hm : Measurable μ := Measure.measurable_of_measurable_coe _ fun A hA => (h A hA).1
  have mhit (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet (hit μ A) :=
    measurableSet_lt measurable_const (h A hA).1
  let ν := volume.bind μ
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ hprob)
  obtain ⟨f, hf, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Σ n, Word n)
  obtain ⟨B, hB, cost, bound⟩ := select_cells μ ν mhit (fun i => cell f (enum i).1 (enum i).2)
    (fun i => measurable_cell hf _ _)
  -- On the indices that miss B, the expected number of hit cells is bounded at every level.
  let η := volume.restrict (hit μ B)ᶜ
  have hb (n : ℕ) (b : Word n) : η (hit μ (cell f n b)) ≤ 2 * ν (cell f n b) := by
    obtain ⟨i, hi⟩ := henum ⟨n, b⟩
    have hi' := bound i
    rw [hi] at hi'
    simpa only [η, Measure.restrict_apply (mhit _ (measurable_cell hf n b)), sdiff_eq]
      using hi'
  let I (n : ℕ) (b : Word n) := (hit μ (cell f n b)).indicator (1 : unitInterval → ℝ≥0∞)
  have mI (n : ℕ) (b : Word n) : Measurable (I n b) :=
    measurable_const.indicator (mhit _ (measurable_cell hf n b))
  let N (n : ℕ) (x : unitInterval) := ∑ b : Word n, I n b x
  have hN (n : ℕ) : ∫⁻ x, N n x ∂η ≤ 2 := by
    calc
      ∫⁻ x, N n x ∂η = ∑ b : Word n, η (hit μ (cell f n b)) := by
        simp only [N, lintegral_finsetSum _ (fun b _ => mI n b), I,
          lintegral_indicator_one (mhit _ (measurable_cell hf _ _))]
      _ ≤ ∑ b : Word n, 2 * ν (cell f n b) := Finset.sum_le_sum fun b _ => hb n b
      _ = 2 := by
        rw [← Finset.mul_sum]
        have hh := sum_measure_preimage_singleton (μ := ν) Finset.univ
          (f := initialBits f n) (fun b _ => measurable_cell hf n b)
        simpa [cell] using congrArg (fun t : ℝ≥0∞ => 2 * t) hh
  have grows (x : unitInterval) : liminf (fun n => N n x) atTop = ⊤ := by
    simpa only [N, I, Set.indicator_apply, Pi.one_apply, hit, Set.mem_setOf_eq]
      using (many_cells (μ x) hinj).liminf_eq
  -- For each diffuse measure this count tends to infinity, so the missed indices form a null set.
  have fatou := lintegral_liminf_le (u := atTop) (μ := η) (f := N)
    (fun n => Finset.measurable_sum _ (fun b _ => mI n b))
  have small := fatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hN))
  simp only [grows, lintegral_const] at small
  have missed : volume (hit μ B)ᶜ = 0 := by
    by_contra hn
    have hu : η univ ≠ 0 := by simpa [η] using hn
    simpa [ENNReal.top_mul hu] using small
  have pos : 0 < ν Bᶜ := by
    apply pos_iff_ne_zero.mpr
    intro hz
    rw [(prob_compl_eq_zero_iff hB).mp hz] at cost
    norm_num at cost
  have hp := (h Bᶜ hB.compl).2 (by simpa [ν, Measure.bind_apply hB.compl hm.aemeasurable] using pos)
  exact hp.ne' (measure_mono_null (fun x hx hpos =>
    (ne_of_gt hpos) ((prob_compl_eq_one_iff hB).mp hx)) missed)
