import OMAReductions.R_wp_hilbert_arnold_problem_R1

namespace OMA.R_wp_hilbert_arnold_problem_R1_H1_R1

open Set TopologicalSpace
open OMA.S_wp_hilbert_arnold_problem

/-- A nonperiodic regular support has a product neighborhood containing no periodic support. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U → ∀ (F : Family n U) (a : Parameters n),
    a ∈ U → ∀ K : NonemptyCompacts Point, (K : Set Point) ⊆ Metric.sphere 0 1 →
    (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
    ¬ IsPeriodicOrbit (fun x => F.field (a, x)) (K : Set Point) →
    ∃ δ > 0, ∀ (b : Parameters n) (D : NonemptyCompacts Point),
      (b, D) ∈ Metric.ball (a, K) δ →
      ¬ IsPeriodicOrbit (fun x => F.field (b, x)) (D : Set Point)

/-- Generic finite-order return displacement on a section through a regular periodic orbit.
Distinct nearby limit cycles give distinct zeros on the section. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) → ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
        (K : Set Point) ⊆ Metric.sphere 0 1 →
        (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
        IsPeriodicOrbit (fun x => F.field (a, x)) (K : Set Point) →
        ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (m : ℕ) (l u : ℝ),
          IsOpen V ∧ (a, K) ∈ V ∧ l < u ∧ ∀ b ∈ B,
          ∃ (g : ℝ → ℝ) (hit : Set Point → ℝ),
            let cycles := {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}
            ContDiffOn ℝ m g (Ioo l u) ∧ (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) ∧
            MapsTo hit cycles {t ∈ Ioo l u | g t = 0} ∧ InjOn hit cycles

/-- Repeated Rolle's theorem bounds the number of zeros by the derivative order. -/
def H3 : Prop :=
  ∀ (m : ℕ) (l u : ℝ) (g : ℝ → ℝ), ContDiffOn ℝ m g (Ioo l u) →
    (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) → {t ∈ Ioo l u | g t = 0}.encard ≤ m

theorem main : H1 → H2 → H3 → OMA.R_wp_hilbert_arnold_problem_R1.H1 := by
  intro hn hp hz n U B hU hB hBU
  letI := smoothTopology n U
  obtain ⟨O, hO, hgen⟩ := hp n U B hU hB hBU
  refine ⟨O, hO, ?_⟩
  intro F hF a ha K hK hreg
  by_cases hper : IsPeriodicOrbit (fun x => F.field (a, x)) (K : Set Point)
  · obtain ⟨V, m, l, u, hopen, hmem, _, hchart⟩ := hgen F hF a ha K hK hreg hper
    refine ⟨V, m, hopen, hmem, ?_⟩
    intro b hb
    obtain ⟨g, hit, hg, hd, hmap, hinj⟩ := hchart b hb
    exact (encard_le_encard_of_injOn hmap hinj).trans (hz m l u g hg hd)
  · obtain ⟨δ, hδ, hnone⟩ := hn n U hU F a (hBU ha) K hK hreg hper
    refine ⟨Metric.ball (a, K) δ, 0, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    intro b hb
    have hempty : {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
        ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ Metric.ball (a, K) δ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro C ⟨hcycle, D, rfl, hD⟩
      exact hnone b D hD hcycle.1
    rw [hempty, encard_empty]
    exact le_rfl

end OMA.R_wp_hilbert_arnold_problem_R1_H1_R1
