import FormalConjectures.ErdosProblems.«552»

/-!
# Erdős Problem 552 (ii): an integer core

The target asks, for every real `c > 0`, for infinitely many `n` with
`R(C_4, K_{1,n}) ≤ n + √n - c` (a real inequality with a real square root). `H2` is the integer core:
for every integer `k`, infinitely many `n` satisfy `(R(C_4, K_{1,n}) + k - n)^2 ≤ n` in `ℕ`
(truncated subtraction, so the condition also holds when `R + k ≤ n`). `H1` is the bridge: with
`k = ⌈c⌉`, the truncated difference `d` satisfies `R + k - n ≤ d ≤ √n`, hence `R ≤ n + √n - c`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3

/-- Bridge: the integer square-excess condition for every `k` gives the real `√n - c` statement. -/
def H1 : Prop :=
  (∀ k : ℕ, Set.Infinite {n : ℕ |
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
        + k - n) ^ 2 ≤ n}) →
    ∀ (c : ℝ), 0 < c →
      Set.Infinite {n : ℕ |
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤ (n : ℝ) + Real.sqrt n - c}

/-- Integer core: for every `k`, infinitely many `n` have `(R(C_4, K_{1,n}) + k - n)^2 ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, Set.Infinite {n : ℕ |
    (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
      + k - n) ^ 2 ≤ n}

theorem main : H1 → H2 → type_of% @Erdos552.erdos_552.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos552_erdos_552_parts_ii_R3
