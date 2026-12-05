import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1

-- Reduction PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1 of step PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free Ordered Cubic Diophantine Form of Salzer–Levine (`PollocksConjecture`)

Unfolds `PollocksConjecture.NotSumOfFourTetrahedral`, `Fin 4 → ℕ`, and
`PollocksConjecture.tetrahedral` (`n * (n + 1) * (n + 2) / 6`), takes the contrapositive
`343867 < N`, and clears the exact denominator `6` using `6 ∣ n * (n + 1) * (n + 2)`, reducing
`OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H2` equivalently to ordered
representations `a(a+1)(a+2) + b(b+1)(b+2) + c(c+1)(c+2) + d(d+1)(d+2) = 6 * N`.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1

def H1 : Prop :=
  (∀ N : ℕ, 343867 < N →
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) +
        c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N) →
  (∀ N ∈ PollocksConjecture.NotSumOfFourTetrahedral, N ≤ 343867)

def H2 : Prop :=
  ∀ N : ℕ, 343867 < N →
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) +
        c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N

theorem main :
    H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1
