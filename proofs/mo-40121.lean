import OMAStatements.S_mo_40121
import Mathlib

-- Problem mo-40121: for elements(n) = {0, ..., n - 1}, membership is transitive, irreflexive and asymmetric.
-- Upstream: statements/mo-40121.lean (declaration OMA.S_mo_40121.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. By induction, a is in elements(b) exactly when a < b; the three claims are then facts about <.

open OMA.S_mo_40121

private theorem mem_el (a : ℕ) : ∀ b : ℕ, a ∈ elements b ↔ a < b := by
  intro b
  induction b with
  | zero => simp [elements]
  | succ n ih =>
    show a ∈ insert n (elements n) ↔ a < n + 1
    rw [Finset.mem_insert, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_40121.main := by
  refine ⟨fun a b c hab hbc => ?_, fun a ha => ?_, fun a b hab hba => ?_⟩
  · simp only [mem_el] at *
    omega
  · simp only [mem_el] at ha
    omega
  · simp only [mem_el] at *
    omega
