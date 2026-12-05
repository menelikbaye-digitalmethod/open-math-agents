import FormalConjectures.ErdosProblems.«1013»

/-!
# Erdős 1013 (ii): an integer core for `h₃(k+1)/h₃(k) → 1`

The target asks that `h₃(k+1)/h₃(k) → 1`. `H2` is the integer core: for every natural `m` there is `N` with
`(m+1)·|h₃(j+1) - h₃(j)| < h₃(j)` for all `j ≥ N`. `H1` is the bridge:
`|h₃(j+1)/h₃(j) - 1| = |h₃(j+1) - h₃(j)|/h₃(j) < 1/(m+1)`, and every `ε > 0` exceeds some `1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R3

open Filter Asymptotics

/-- Bridge: the integer bounds `(m+1)|h₃(j+1) - h₃(j)| < h₃(j)` give `h₃(j+1)/h₃(j) → 1`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
      ((k : ℤ) + 1) * |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - 1 * ((Erdos1013.h3 j : ℕ) : ℤ)| < 1 * ((Erdos1013.h3 j : ℕ) : ℤ)) →
    Filter.Tendsto (fun k : ℕ ↦ (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) Filter.atTop (nhds 1)

/-- Integer core: for each `m`, eventually `(m+1)|h₃(j+1) - h₃(j)| < h₃(j)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
      ((k : ℤ) + 1) * |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - 1 * ((Erdos1013.h3 j : ℕ) : ℤ)| < 1 * ((Erdos1013.h3 j : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @Erdos1013.erdos_1013.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos1013_erdos_1013_parts_ii_R3
