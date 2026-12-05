import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1

/-!
# Proof of `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H1.R1.H1`

Uses monotonicity of `partialDensity` (`partialDensity_mono`) and limit comparison
(`le_of_tendsto_of_tendsto`) to prove that `δ` is antitone, then applies monotone convergence
(`tendsto_atTop_ciInf`) to obtain the positive limit `x = ⨅ y, δ y ≥ c > 0`.
-/

theorem OMA.solution :
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1.H1 := by
  intro T P δ c hc hnest hδ
  have hanti : Antitone δ := by
    intro y₁ y₂ hy
    have hsub : T y₂ ⊆ T y₁ := hnest y₁ y₂ hy
    have hmono : ∀ b : ℕ, (T y₂).partialDensity P b ≤ (T y₁).partialDensity P b :=
      fun b =>
        OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1.partialDensity_mono
          (T y₂) (T y₁) P hsub b
    exact le_of_tendsto_of_tendsto (hδ y₂).2 (hδ y₁).2 (Filter.Eventually.of_forall hmono)
  have hbdd : BddBelow (Set.range δ) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (hδ y).1
  let x : ℝ := ⨅ y : ℕ, δ y
  have hx : 0 < x := lt_of_lt_of_le hc (le_ciInf (fun y => (hδ y).1))
  have htend : Filter.Tendsto δ Filter.atTop (nhds x) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨x, hx, fun ε hε => ?_⟩
  obtain ⟨y₀, hy₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨y₀, fun y hy => ⟨δ y, ?_, (hδ y).2⟩⟩
  have hdist : dist (δ y) x < ε := hy₀ y hy
  rw [Real.dist_eq] at hdist
  exact hdist.le
