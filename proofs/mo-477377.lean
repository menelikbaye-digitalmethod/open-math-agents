import OMAStatements.S_mo_477377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_477377.main := by
  intro n hn H
  obtain ⟨h', _, hnice, δ, hδ, hb⟩ := H (fun _ => (1 : ℝ)) contDiff_const 1 one_pos
  obtain ⟨_, k, _, hk, _⟩ := hnice
  have hmem : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp
  have hz := hk hmem
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  have hb' := hb (k (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)))
  rw [hz] at hb'
  simp only [sub_zero, abs_one] at hb'
  linarith
