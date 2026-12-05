import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1

-- Reduction opg-strange-series.R1.H2.R1.H1.R1.H2.R1 of step opg-strange-series.R1.H2.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Exact 10-Step Affine Collatz Acceleration for Mod-1024 Classes `327`, `359`, `487`

Eliminates the redundant hypotheses `1 < n` and `n % 32 = 7` and the list membership check
`n % 1024 ∈ [327, 359, 487]` by writing `n = 1024 * q + r` and advancing `f` deterministically
through all ten mod-1024 accelerated steps: `f^[18] (1024 * q + 327) = 6561 * q + 2105`,
`f^[18] (1024 * q + 359) = 6561 * q + 2308`, and `f^[17] (1024 * q + 487) = 2187 * q + 1043`.
-/

namespace OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

open OMA.S_opg_strange_series

def H1 : Prop :=
  ((∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2105) < 1024 * q + 327) ∧
   (∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2308) < 1024 * q + 359) ∧
   (∀ q : ℕ, ∃ k : ℕ, f^[k] (2187 * q + 1043) < 1024 * q + 487)) →
  (∀ n : ℕ, 1 < n → n % 32 = 7 → n % 1024 ∈ ([327, 359, 487] : List ℕ) → ∃ k : ℕ, f^[k] n < n)

def H2 : Prop :=
  (∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2105) < 1024 * q + 327) ∧
  (∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2308) < 1024 * q + 359) ∧
  (∀ q : ℕ, ∃ k : ℕ, f^[k] (2187 * q + 1043) < 1024 * q + 487)

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1
