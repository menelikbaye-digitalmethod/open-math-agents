import FormalConjectures.ErdosProblems.«340»

/-!
# Erdős Problem 340: an integer core for `√n / n^ε ≪ |A ∩ [1, n]|` (greedy Sidon sequence)

The target quantifies over real `ε > 0` with real powers. `H2` is the integer core over the
exponents `1/2 - 1/(2j+2)`: for every `j` there are naturals `C ≥ 1` and `N₀` with
`n^j ≤ C · c(n)^{2j+2}` for `n ≥ N₀`, where `c(n) = |A ∩ [1, n]|`. `H1` is the bridge: real
`(2j+2)`-th roots give `n^{j/(2j+2)} ≤ C c(n)`, and for `ε > 1/(2j+2)` (and `n ≥ 1`) we have
`√n / n^ε = n^{1/2 - ε} ≤ n^{j/(2j+2)}`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos340_erdos_340_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `n^j ≤ C c(n)^{2j+2}` for every `j` give the `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
      n ^ j ≤ C * (Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard ^ (2 * j + 2)) →
    ∀ (ε : ℝ) (_ : ε > 0),
      (fun n : ℕ ↦ √n / n ^ ε) =O[atTop]
        fun n : ℕ ↦ ((Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard : ℝ)

/-- Integer core: `c(n)^{2j+2} ≫ n^j` for every `j`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
    n ^ j ≤ C * (Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard ^ (2 * j + 2)

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340 := fun h1 h2 => h1 h2

end OMA.R_Erdos340_erdos_340_R1
