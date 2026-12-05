import FormalConjectures.ErdosProblems.«455»

/-!
# Erdős Problem 455: an integer core for `q(n) / n² → ∞`

The target asks that `q(n) / n² → ∞` over the reals for every admissible prime sequence `q`. `H2` is
the integer core, keeping every hypothesis: for each such `q` and every `K`, eventually `K n² ≤ q(n)`.
`H1` is the bridge: given a real bound `b`, take `K = ⌈b⌉`; then `b ≤ K ≤ q(n) / n²` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos455_erdos_455_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `K n² ≤ q(n)` for every `K` give `q(n) / n² → ∞`. -/
def H1 : Prop :=
  (∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ^ 2 ≤ q n) →
    ∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      Tendsto (fun n : ℕ => (q n : ℝ) / n ^ 2) atTop atTop

/-- Integer core: for every admissible `q` and every `K`, eventually `K n² ≤ q(n)`. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ^ 2 ≤ q n

theorem main : H1 → H2 → type_of% @Erdos455.erdos_455 := fun h1 h2 => h1 h2

end OMA.R_Erdos455_erdos_455_R2
