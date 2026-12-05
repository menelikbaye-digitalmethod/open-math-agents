import OMAStatements.S_oeis_a399793
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a399793.main) := by
  intro h
  have h13 := h 13 (le_refl _)
  have hmem : (7 : ℕ) ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 13 ∧ OMA.S_oeis_a399793.Bad s ∧ s.card = k} := by
    refine ⟨{1, 2, 9, 10, 11, 12, 13}, by decide, ?_, by decide⟩
    rintro ⟨f, hf, hsum⟩
    have h1 := hf 1 (by decide)
    have h2 := hf 2 (by decide)
    have h9 := hf 9 (by decide)
    have h10 := hf 10 (by decide)
    have h11 := hf 11 (by decide)
    have h12 := hf 12 (by decide)
    have h13' := hf 13 (by decide)
    rw [abs_le] at hsum
    simp at hsum
    omega
  have hle := h13.2 hmem
  revert hle
  decide
