import OMAStatements.S_mo_198982
import Mathlib

lemma OMA.aux198982 (n : ℕ) :
    (∀ i : ℤ, (n : ℤ) < i → OMA.S_mo_198982.rule90^[n] OMA.S_mo_198982.single i = false) ∧
    OMA.S_mo_198982.rule90^[n] OMA.S_mo_198982.single n = true := by
  induction n with
  | zero =>
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Function.iterate_zero, id, OMA.S_mo_198982.single]
      simp only [decide_eq_false_iff_not]
      push_cast at hi
      omega
    · simp [OMA.S_mo_198982.single]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      simp only [OMA.S_mo_198982.rule90]
      rw [h1 (i - 1) (by push_cast at hi; omega), h1 (i + 1) (by push_cast at hi; omega)]
      rfl
    · rw [Function.iterate_succ_apply']
      simp only [OMA.S_mo_198982.rule90]
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [e1, h2, h1 _ (by push_cast; omega)]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have := (OMA.aux198982 n).2
  rw [h] at this
  simp [OMA.S_mo_198982.single] at this
  omega
