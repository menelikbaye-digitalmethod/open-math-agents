import OMAStatements.S_mo_221806
import Mathlib

-- Disproof with α = 14 and balls at 0, 1, 2: after every collision exactly one adjacent pair
-- approaches, with relative speed 2 (4 ^ (k + 1) - (7 / 2) ^ (k + 1)) > 0, so collisions never stop.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_221806
open OMA.S_mo_221806

/-- One adjacent pair approaches with relative velocity `p`, the other recedes with `14 u`. -/
def Inv (s : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Prop :=
  ∃ p u : ℝ, 0 ≤ u ∧ 7 * u < 2 * p ∧
    ((s.2 0 - s.2 1 = p ∧ s.2 1 - s.2 2 = -14 * u) ∨
      (s.2 1 - s.2 2 = p ∧ s.2 0 - s.2 1 = -14 * u))

lemma step_inv (s : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (hs : Inv s) :
    ∃ s', step 14 s = some s' ∧ Inv s' := by
  obtain ⟨x, v⟩ := s
  obtain ⟨p, u, hu, hpu, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := hs
  · simp only at ha hb
    have h1 : v 1 < v 0 := by linarith
    have h2 : v 1 ≤ v 2 := by linarith
    refine ⟨(fun j => x j + (x 1 - x 0) / (v 0 - v 1) * v j, bounce01 14 v), ?_, ?_⟩
    · simp [step, h1, h2]
    · refine ⟨15 / 2 * p - 14 * u, p, by linarith, by linarith, Or.inr ⟨?_, ?_⟩⟩
      · simp [bounce01]; linarith
      · simp [bounce01]; linarith
  · simp only at ha hb
    have h1 : ¬ v 1 < v 0 := by intro h; linarith
    have h2 : v 2 < v 1 := by linarith
    refine ⟨(fun j => x j + (x 2 - x 1) / (v 1 - v 2) * v j, bounce12 14 v), ?_, ?_⟩
    · simp [step, h1, h2]
    · refine ⟨15 / 2 * p - 14 * u, p, by linarith, by linarith, Or.inl ⟨?_, ?_⟩⟩
      · simp [bounce12]; linarith
      · simp [bounce12]; linarith

lemma after_inv (k : ℕ) :
    ∃ s, after 14 (![0, 1, 2], ![1, 0, 0]) k = some s ∧ Inv s := by
  induction k with
  | zero => exact ⟨_, rfl, 1, 0, le_refl 0, by norm_num, Or.inl ⟨by simp, by simp⟩⟩
  | succ k ih =>
    obtain ⟨s, hs, hinv⟩ := ih
    obtain ⟨s2, hs2, hinv2⟩ := step_inv s hinv
    exact ⟨s2, by simp [after, hs, hs2], hinv2⟩

theorem solution : ¬ (∀ α : ℝ, 1 < α → ∀ x : Fin 3 → ℝ, x 0 < x 1 → x 1 < x 2 →
    ∃ k, after α (x, ![1, 0, 0]) k = none) := by
  intro h
  obtain ⟨k, hk⟩ :=
    h 14 (by norm_num) ![0, 1, 2] (by norm_num) (by change (1 : ℝ) < 2; norm_num)
  obtain ⟨s, hs, -⟩ := after_inv k
  rw [hs] at hk
  exact Option.some_ne_none s hk

end OMA.P_mo_221806

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221806.main) := OMA.P_mo_221806.solution
