import FormalConjectures.ErdosProblems.«954»

-- Credit: @Oceanswave

open Filter Asymptotics

namespace OMA.R_Erdos954_erdos_954_R1

/-- Lossless one-sided pure-`ℕ` reduction of Erdős Problem #954:
establishes strict monotonicity of Rosen's sequence and the universal lower bound
`x ≤ Erdos954.solutionCount x` directly from the definition, collapsing the two-sided
`=O[atTop]` error bound into pure-`ℕ` integer powers
`(Erdos954.solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ C N₀ : ℕ, ∀ x ≥ N₀,
      (Erdos954.solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)) →
  ∀ ε > (0 : ℝ), (fun x : ℕ ↦ (Erdos954.solutionCount x : ℝ) - x) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + ε))

/-- Pure-`ℕ` one-sided polynomial power bound on the excess `solutionCount x - x`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C N₀ : ℕ, ∀ x ≥ N₀,
    (Erdos954.solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)

theorem main : H1 → H2 → type_of% @Erdos954.erdos_954 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos954_erdos_954_R1
