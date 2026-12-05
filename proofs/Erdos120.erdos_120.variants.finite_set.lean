import FormalConjectures.ErdosProblems.«120»

open Set MeasureTheory Filter
open scoped Topology Pointwise

theorem OMA.solution : type_of% @Erdos120.erdos_120.variants.finite_set := by
  rintro A h ⟨E, hE, hpos, havoid⟩
  lift A to Finset ℝ using h
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
  have h0 : Tendsto (fun a : ℝ => ∑ x ∈ A, volume (((a * x) +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum A fun x _ =>
      (tendsto_measure_vadd_sdiff_isCompact_isClosed hK hK.isClosed).comp
        (by simpa using (continuous_mul_const x).tendsto 0)
  obtain ⟨a, hsum, ha⟩ := (nhdsWithin_neBot.1
    (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))) (h0.eventually_lt_const hKpos)
  refine hsum.not_ge ((le_trans (measure_mono fun b hb => ?_)
    (measure_biUnion_finset_le A fun x => -(a * x) +ᵥ (((a * x) +ᵥ K) \ K))).trans_eq ?_)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxE⟩ := not_subset.mp (havoid a b ha)
    exact mem_iUnion₂.mpr ⟨x, hx, a * x + b,
      ⟨⟨b, hb, rfl⟩, (hxE <| hKE ·)⟩, by simp⟩
  · simp
