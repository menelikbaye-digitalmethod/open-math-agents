import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2
import Mathlib

-- READY step Erdos366.erdos_366.variants.weaker.R4.H2.R2.H1 | PR 125299 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3p.pell_w : ∀ (A B X Y W : ℕ) (ε : Pell.Solution₁ ((A * B : ℕ) : ℤ)) (k : ℕ),
    (ε ^ k).x = (W : ℤ) → (ε ^ k).y = ((2 * A * B * X * Y : ℕ) : ℤ) →
    W ^ 2 = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 := by
  intro A B X Y W ε k hx hy
  have h := Pell.Solution₁.prop (ε ^ k)
  rw [hx, hy] at h
  have h2 : ((W : ℤ)) ^ 2 = ((A * B : ℕ) : ℤ) * ((2 * A * B * X * Y : ℕ) : ℤ) ^ 2 + 1 := by
    linear_combination h
  exact_mod_cast h2


theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2.H1 := LB3p.pell_w
