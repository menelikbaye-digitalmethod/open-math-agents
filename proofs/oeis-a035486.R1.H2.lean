import OMAReductions.R_oeis_a035486_R1

-- The original Lean proof of injectivity is by @ehsanmok.
open OMA.S_oeis_a035486

private def col (i c : ℕ) := nextRow i id c

private theorem advance (i c : ℕ) : row (i + 2) c = row (i + 1) (col (i + 1) c) := by
  simp only [row, col, nextRow, id_eq]
  grind

private theorem injects : ∀ i a b, row i a = row i b → a = b
  | 0, a, b, h | 1, a, b, h => by change a + 1 = b + 1 at h; omega
  | i + 2, a, b, h => by
    rw [advance, advance] at h
    have hcol := injects (i + 1) _ _ h
    simp only [col, nextRow, id_eq] at hcol
    grind

private theorem absent : ∀ j i c, 0 < i → i < j → row j c ≠ diag i
  | 0, _, _, _, _ | 1, _, _, _, _ => by omega
  | j + 2, i, c, hi, hij => by
    rw [advance]
    by_cases h : i = j + 1
    · subst i
      intro he
      have hcol := injects (j + 1) _ _ he
      simp only [col, nextRow, id_eq] at hcol
      grind
    · exact absent (j + 1) i _ hi (by omega)

theorem OMA.solution : OMA.R_oeis_a035486_R1.H2 := by
  intro a ha b hb h
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  by_cases hab : a < b
  · exact False.elim (absent b a _ ha hab h.symm)
  by_cases hba : b < a
  · exact False.elim (absent a b _ hb hba h)
  omega
