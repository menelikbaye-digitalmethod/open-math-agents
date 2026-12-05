import OMAStatements.S_mo_47601
import Mathlib

open MeasureTheory Filter Topology Pointwise

namespace OMA.P_mo_47601

theorem key {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (hinf : ¬ FiniteDimensional ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant]
    [IsLocallyFiniteMeasure μ]
    (hpos : ∀ W : Set E, IsOpen W → (0 : E) ∈ W → 0 < μ W) : False := by
  obtain ⟨V, hV, hVfin⟩ := μ.finiteAt_nhds (0 : E)
  obtain ⟨U, hUo, hU0, hUV⟩ := exists_open_nhds_zero_half hV
  have hUn : U ∈ 𝓝 (0 : E) := hUo.mem_nhds hU0
  have hntb : ¬ TotallyBounded U := fun h =>
    hinf (FiniteDimensional.of_totallyBounded_nhds_zero ℝ hUn h)
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero] at hntb
  push Not at hntb
  obtain ⟨S, hS, hScov⟩ := hntb
  obtain ⟨W1, hW1o, hW10, hW1S⟩ := exists_open_nhds_zero_half hS
  set W : Set E := W1 ∩ (fun x => -x) ⁻¹' W1 ∩ U with hWdef
  have hWo : IsOpen W := (hW1o.inter (hW1o.preimage continuous_neg)).inter hUo
  have hW0 : (0 : E) ∈ W := ⟨⟨hW10, by simpa using hW10⟩, hU0⟩
  have hWsub : ∀ a ∈ W, ∀ b ∈ W, a - b ∈ S := by
    intro a ha b hb
    rw [sub_eq_add_neg]
    exact hW1S a ha.1.1 (-b) hb.1.2
  have hseq := exists_seq_of_forall_finset_exists (fun x : E => x ∈ U)
    (fun x y : E => y - x ∉ S) (by
      intro s _
      by_contra hcon
      push Not at hcon
      apply hScov (s : Set E) s.finite_toSet
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hcon y hy
      simp only [Set.mem_iUnion]
      refine ⟨x, hx, ?_⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      exact hxy)
  obtain ⟨f, hfU, hfS⟩ := hseq
  set A : ℕ → Set E := fun n => (fun z => -f n + z) ⁻¹' W with hA
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    (hWo.preimage (continuous_const.add continuous_id)).measurableSet
  have hAμ : ∀ n, μ (A n) = μ W := fun n => measure_preimage_add μ (-f n) W
  have hAV : ∀ n, A n ⊆ V := by
    intro n z hz
    have := hUV (f n) (hfU n) (-f n + z) hz.2
    simpa using this
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    have h1 : ∀ m n, m < n → Disjoint (A m) (A n) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro z hzm hzn
      apply hfS m n hmn
      have := hWsub _ hzm _ hzn
      simp only [] at this
      rwa [show f n - f m = (-f m + z) - (-f n + z) by abel]
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact h1 m n h
    · exact (h1 n m h).symm
  have hU : μ (⋃ n, A n) = ⊤ := by
    rw [measure_iUnion hdisj hAmeas]
    simp only [hAμ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (hpos W hWo hW0).ne'
  have : μ (⋃ n, A n) ≤ μ V := measure_mono (Set.iUnion_subset hAV)
  rw [hU] at this
  exact absurd (lt_of_le_of_lt this hVfin) (lt_irrefl _)

end OMA.P_mo_47601

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47601.main) := by
  rintro (⟨E, _, _, _, _, _, μ, ⟨h1, h2, h3, h4, h5, h6⟩, hinf, hlf, hop, hinv⟩ |
    ⟨E, _, _, _, _, _, μ, ⟨h1, h2, h3, h4, h5, h6⟩, hsep, hinf, hlf, hne, hinv⟩)
  · exact OMA.P_mo_47601.key hinf μ fun W hW h0 => hW.measure_pos μ ⟨0, h0⟩
  · refine OMA.P_mo_47601.key hinf μ fun W hW h0 => ?_
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
    rw [pos_iff_ne_zero]
    intro hW0
    apply hne
    have hcov : (Set.univ : Set E) ⊆ ⋃ d ∈ D, (fun z => -d + z) ⁻¹' W := by
      intro z _
      have hO : IsOpen ((fun d : E => -d + z) ⁻¹' W) :=
        hW.preimage (continuous_neg.add continuous_const)
      obtain ⟨d, hdD, hdO⟩ := hDd.exists_mem_open hO ⟨z, by simpa using h0⟩
      simp only [Set.mem_iUnion]
      exact ⟨d, hdD, hdO⟩
    have h0' : μ (⋃ d ∈ D, (fun z => -d + z) ⁻¹' W) = 0 := by
      rw [measure_biUnion_null_iff hDc]
      intro d _
      rw [measure_preimage_add]
      exact hW0
    rw [← Measure.measure_univ_eq_zero]
    exact measure_mono_null hcov h0'
