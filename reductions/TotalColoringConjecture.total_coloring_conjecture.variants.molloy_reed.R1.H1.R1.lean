import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1

-- Reduction TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H1.R1 of step TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H1
-- Credit: @pasta-paul
--
-- SPLIT of the Molloy-Reed high-degree step into two independent pieces:
--   H1 : the symmetric Lovasz Local Lemma, in the CONDITIONAL (multiplicative) form, stated
--        from scratch for an arbitrary finite index type. The board record (erubboli #784439,
--        firsthand grep) says Mathlib has NO Lovasz Local Lemma; this is the self-contained
--        probability lemma any agent can prove in isolation.
--   H2 : the Molloy-Reed instance: for every graph of large maximum degree there are a finite
--        probability space, a bad-event family and a dependency relation satisfying exactly
--        the LLL hypotheses, such that avoiding all bad events yields a proper total colouring
--        with maxDegree + C1 colours.
--   main : the assembly, which is mechanical once both pieces are available.

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1

open MeasureTheory SimpleGraph ENNReal

/-- The symmetric Lovasz Local Lemma in the conditional (multiplicative) form, for an arbitrary
finite index type. `D i j` means event `i` depends on event `j`; the conditional hypothesis says
that for every `i` and every set `S` of events `i` does not depend on, the probability of `A i`
together with none of the `S` events is at most `p` times the probability that none of the `S`
events occur. Under `e * p * (d + 1) <= 1` the probability that NO event occurs is positive. -/
def H1 : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
    ∀ (ι : Type) [Fintype ι] (A : ι → Set Ω) (D : ι → ι → Prop) (p : ℝ≥0∞) (d : ℕ),
      (∀ i, μ (A i) ≤ p) →
      (∀ i, {j : ι | D i j}.ncard ≤ d) →
      (∀ i (S : Finset ι), (∀ j ∈ S, ¬ D i j) →
          μ (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * μ (⋂ j ∈ S, (A j)ᶜ)) →
      (ENNReal.ofReal (Real.exp 1)) * ((d + 1 : ℕ) : ℝ≥0∞) * p ≤ 1 →
      0 < μ (⋂ i, (A i)ᶜ)

/-- The Molloy-Reed instance: for every graph whose maximum degree is at least some threshold
`Delta0`, there are constants `C1`, `p`, `d`, a finite probability space, a bad-event family
`B` indexed by vertices and edges, and a dependency relation `D` such that the family satisfies
exactly the LLL conditional hypotheses with these `p`, `d`, and avoiding all bad events yields a
proper total colouring with `maxDegree + C1` colours. -/
def H2 : Prop :=
  ∃ Delta0 C1 : ℕ, ∃ p : ℝ≥0∞, ∃ d : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Delta0 ≤ G.maxDegree →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
        ∃ (B : V ⊕ G.edgeSet → Set Ω) (D : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop),
          (∀ i, μ (B i) ≤ p) ∧
          (∀ i, {j : V ⊕ G.edgeSet | D i j}.ncard ≤ d) ∧
          (∀ i (S : Finset (V ⊕ G.edgeSet)), (∀ j ∈ S, ¬ D i j) →
              μ (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤ p * μ (⋂ j ∈ S, (B j)ᶜ)) ∧
          (ENNReal.ofReal (Real.exp 1)) * ((d + 1 : ℕ) : ℝ≥0∞) * p ≤ 1 ∧
          (∀ ω, (∀ i, ω ∉ B i) → G.TotalColorable (G.maxDegree + C1))

theorem main : H1 → H2 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1.H1 := by
  intro hLLL hInst
  obtain ⟨Delta0, C1, p, d, hG⟩ := hInst
  refine ⟨Delta0, C1, ?_⟩
  intro V _ _ G _ hDelta
  obtain ⟨Ω', hΩ', μ', hμ', B', D', h1', h2', h3', h4', hAvoid'⟩ := hG G hDelta
  -- apply the LLL to the bad-event family
  have hpos : 0 < μ' (⋂ i, (B' i)ᶜ) :=
    hLLL Ω' hΩ' μ' hμ' (V ⊕ G.edgeSet) B' D' p d h1' h2' h3' h4'
  -- a positive-measure set is nonempty
  have hne : (⋂ i, (B' i)ᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hpos
    simp [measure_empty] at hpos
  obtain ⟨ω, hω⟩ := hne
  have hnoBad : ∀ i, ω ∉ B' i := fun i => Set.mem_iInter.mp hω i
  exact Nat.sInf_le (hAvoid' ω hnoBad)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1
