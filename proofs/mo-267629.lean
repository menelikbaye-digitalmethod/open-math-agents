import OMAStatements.S_mo_267629
import Mathlib

namespace OMA.P_mo_267629

open Metric

universe u

/-- An open ball is a countable union of closed balls. -/
theorem ball_eq (E : Type u) [NormedAddCommGroup E] (x : E) (r : ℝ) :
    ball x r = ⋃ n : ℕ, closedBall x (r - 1 / ((n : ℝ) + 1)) := by
  ext y
  simp only [mem_ball, Set.mem_iUnion, mem_closedBall]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end OMA.P_mo_267629

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_267629.main := by
  intro E _ _ _ _
  apply le_antisymm
  · rw [borel]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    have hball : ∀ (x : E) (r : ℝ), @MeasurableSet E (MeasurableSpace.generateFrom
        {s : Set E | IsClosed s ∧ Convex ℝ s}) (ball x r) := by
      intro x r
      rw [OMA.P_mo_267629.ball_eq E x r]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨isClosed_closedBall, convex_closedBall _ _⟩
    have hU' : ∀ x : U, ∃ ε > 0, ball (x : E) ε ⊆ U := fun x =>
      Metric.isOpen_iff.mp hU x x.2
    choose ε hε hsub using hU'
    have heq : U = ⋃ x : U, ball (x : E) (ε x) := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, mem_ball_self (hε _)⟩
      · rintro ⟨x, hx⟩
        exact hsub x hx
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U => ball (x : E) (ε x)) (fun _ => isOpen_ball)
    rw [heq, ← hTU]
    exact MeasurableSet.biUnion hT fun x _ => hball _ _
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨hs, -⟩
    rw [borel]
    exact (MeasurableSpace.measurableSet_generateFrom hs.isOpen_compl).of_compl
