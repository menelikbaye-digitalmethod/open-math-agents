import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1

-- Reduction Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1 of step Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Explicit Shifted-Index Reduction of the Lower Oppermann Interval (`Andrica`)

Eliminates `∀ᶠ`, `Filter.atTop`, `Finset.Ioo`, and truncated `ℕ`-subtraction `x - 1` from
`OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1.H1`: shifting `x = m + 1` rewrites
`(x * (x - 1), x ^ 2)` cleanly as `(m * (m + 1), (m + 1) ^ 2)` for all `m ≥ N`.
-/

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ p : ℕ, m * (m + 1) < p ∧ p < (m + 1) ^ 2 ∧ p.Prime) →
  (∀ᶠ x : ℕ in Filter.atTop,
    ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime)

def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ p : ℕ, m * (m + 1) < p ∧ p < (m + 1) ^ 2 ∧ p.Prime

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
