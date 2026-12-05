import FormalConjectures.ErdosProblems.«1035»

/-!
# Erdős Problem 1035: an integer core for the minimum-degree threshold

The target asks for a real `c > 0` such that every graph on `2^n` vertices with minimum degree
greater than `(1 - c) 2^n` contains the hypercube `Q_n`. `H2` is the integer core: a natural `m`
such that minimum degree `d(v)` with `m · 2^n < (m + 1) d(v)` forces `Q_n`. `H1` is the bridge:
take `c = 1/(m + 1)`, since `(1 - 1/(m+1)) 2^n < d(v)` is exactly `m 2^n < (m + 1) d(v)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1035_erdos_1035_R2

open SimpleGraph

/-- Bridge: the integer threshold `m 2^n < (m+1) d(v)` gives the real threshold with `c = 1/(m+1)`. -/
def H1 : Prop :=
  (∃ m : ℕ, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, m * 2 ^ n < (m + 1) * G.degree v) → (SimpleGraph.hypercube n).IsContained G) →
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G

/-- Integer core: some natural `m` such that `m 2^n < (m+1) d(v)` for all `v` forces `Q_n ⊆ G`. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (∀ v, m * 2 ^ n < (m + 1) * G.degree v) → (SimpleGraph.hypercube n).IsContained G

theorem main : H1 → H2 → type_of% @Erdos1035.erdos_1035 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1035_erdos_1035_R2
