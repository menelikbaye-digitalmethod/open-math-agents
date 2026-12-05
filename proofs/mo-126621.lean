import OMAStatements.S_mo_126621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126621.main := by
  intro m n _
  let parameter (i : Fin n) : ℚ := i.val
  have hp : Function.Injective parameter := by
    intro i j h
    apply Fin.ext
    change (i.val : ℚ) = (j.val : ℚ) at h
    exact_mod_cast h
  refine ⟨fun i j => parameter i ^ (j.val : ℕ), ?_⟩
  intro rows
  change (Matrix.vandermonde (parameter ∘ rows)).det ≠ 0
  intro he
  obtain ⟨i, j, heq, hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp he
  exact hne ((hp.comp rows.injective) heq)
