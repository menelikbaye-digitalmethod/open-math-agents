import OMAStatements.S_wp_hilbert_arnold_problem

-- Reduction wp-hilbert-arnold-problem.R1 of Hilbert–Arnold problem
-- Credit: @perturbedmuffin

namespace OMA.R_wp_hilbert_arnold_problem_R1

open Set TopologicalSpace
open OMA.S_wp_hilbert_arnold_problem
open scoped BigOperators

private theorem periodicOrbit_support {v : Point → Point} {C : Set Point}
    (hC : IsPeriodicOrbit v C) :
    ∃ K : NonemptyCompacts Point, (K : Set Point) = C ∧
      (K : Set Point) ⊆ Metric.sphere 0 1 := by
  obtain ⟨γ, T, hT, hperiod, _, rfl, hγ⟩ := hC
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    (hγ t).2.continuousAt
  have hcompact : IsCompact (range γ) := by
    rw [← hperiod.image_Icc hT 0]
    exact isCompact_Icc.image hcont
  refine ⟨⟨⟨range γ, hcompact⟩, range_nonempty γ⟩, rfl, ?_⟩
  rintro _ ⟨t, rfl⟩
  simpa [Metric.mem_sphere, dist_zero_right] using (hγ t).1

/-- Local cyclicity at compact supports away from equilibria, in the Vietoris topology. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

/-- Local cyclicity at compact supports containing an equilibrium, including polycycles. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → type_of% @OMA.S_wp_hilbert_arnold_problem.main := by
  classical
  intro h₁ h₂ n U B hU hB hBU
  letI := smoothTopology n U
  obtain ⟨O₁, hO₁, hF₁⟩ := h₁ n U B hU hB hBU
  obtain ⟨O₂, hO₂, hF₂⟩ := h₂ n U B hU hB hBU
  refine ⟨fun i => O₁ i ∩ O₂ i, fun i => ⟨(hO₁ i).1.inter (hO₂ i).1,
    (hO₁ i).2.inter_of_isOpen_left (hO₂ i).2 (hO₁ i).1⟩, ?_⟩
  intro F hF
  let S : Set (NonemptyCompacts Point) :=
    {K | (K : Set Point) ⊆ Metric.sphere 0 1}
  have hS : IsCompact S :=
    NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_sphere 0 1)
  have hlocal (p : B ×ˢ S) :
      ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
        IsOpen V ∧ p.val ∈ V ∧
        ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
          ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N := by
    by_cases heq : ∃ x ∈ (p.val.2 : Set Point), F.field (p.val.1, x) = 0
    · exact hF₂ F (fun i => (hF i).2) _ p.property.1 _ p.property.2 heq
    · exact hF₁ F (fun i => (hF i).1) _ p.property.1 _ p.property.2
        (fun x hx hz => heq ⟨x, hx, hz⟩)
  choose V N hVopen hVmem hVbound using hlocal
  have hcover : B ×ˢ S ⊆ ⋃ p, V p := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, hVmem ⟨p, hp⟩⟩
  obtain ⟨J, hJ⟩ := (hB.prod hS).elim_finite_subcover V hVopen hcover
  refine ⟨∑ p ∈ J, N p, ?_⟩
  intro b hb
  let cycles (p : B ×ˢ S) : Set (Set Point) :=
    {C | IsLimitCycle (fun x => F.field (b, x)) C ∧
      ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V p}
  have hsub : {C | IsLimitCycle (fun x => F.field (b, x)) C} ⊆ ⋃ p ∈ J, cycles p := by
    intro C hC
    obtain ⟨D, hDC, hDS⟩ := periodicOrbit_support hC.1
    obtain ⟨p, hp, hpV⟩ := mem_iUnion₂.mp (hJ (show (b, D) ∈ B ×ˢ S from ⟨hb, hDS⟩))
    exact mem_iUnion₂.mpr ⟨p, hp, hC, D, hDC, hpV⟩
  calc
    _ ≤ (⋃ p ∈ J, cycles p).encard := encard_mono hsub
    _ ≤ ∑ p ∈ J, (cycles p).encard := J.set_encard_biUnion_le cycles
    _ ≤ ∑ p ∈ J, (N p : ℕ∞) := Finset.sum_le_sum fun p _ => hVbound p b hb
    _ = _ := by simp

end OMA.R_wp_hilbert_arnold_problem_R1
