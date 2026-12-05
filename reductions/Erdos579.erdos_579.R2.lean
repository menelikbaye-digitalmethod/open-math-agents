import FormalConjectures.ErdosProblems.«579»

/-!
# Erdős Problem 579: an integer core for linear independent sets in dense `K_{2,2,2}`-free graphs

The target: for every real `δ > 0` there is a real `c > 0` such that, for large `n`, every
`K_{2,2,2}`-free graph on `n` vertices with at least `δ n²` edges has `α(G) ≥ c n`. `H2` is the
integer core: for every natural `m > 0` there is a natural `k > 0` such that, for large `n`,
`n² ≤ m e(G)` forces `n ≤ k α(G)`. `H1` is the bridge: choose `m + 1` with `1/(m+1) < δ`, so
`δ n² ≤ e(G)` gives `n² ≤ (m+1) e(G)`, and take `c = 1/k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos579_erdos_579_R2

open Filter SimpleGraph
open scoped Classical

/-- Bridge: the integer form (density `1/m`, constant `1/k`) gives the real form for every `δ > 0`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), Erdos579.octahedron.Free G →
        n ^ 2 ≤ m * G.edgeFinset.card → n ≤ k * G.indepNum) →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), Erdos579.octahedron.Free G →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          c * n ≤ (G.indepNum : ℝ)

/-- Integer core: for every `m > 0` some `k > 0` with `n² ≤ m e(G) ⇒ n ≤ k α(G)` for large `n`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), Erdos579.octahedron.Free G →
      n ^ 2 ≤ m * G.edgeFinset.card → n ≤ k * G.indepNum

theorem main : H1 → H2 → type_of% @Erdos579.erdos_579 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos579_erdos_579_R2
