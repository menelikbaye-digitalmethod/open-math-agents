import OMAStatements.S_erdos_529

/-!
# Erdős Problem 529: a square-root-free core

The target asks for `d₂(n)/√n → ∞` and `d_k(n) = O(√n)` for `k ≥ 3`, where `d_k(n)` is the mean
endpoint distance of a self-avoiding walk. `H2` is the core without square roots: for every real
`M`, eventually `M n ≤ d₂(n)²`; and for `k ≥ 3` a real `C` with `d_k(n)² ≤ C n` eventually. `H1` is
the bridge: `d_k(n) ≥ 0` (a mean of distances), so square roots give `|M|^(1/2) √n ≤ d₂(n)` and
`d_k(n) ≤ |C|^(1/2) √n`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_529_R2

open Filter OMA.S_erdos_529

/-- Bridge: the squared bounds give the square-root growth statements. -/
def H1 : Prop :=
  ((∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * n ≤ d 2 n ^ 2) ∧
      ∀ k ≥ 3, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, d k n ^ 2 ≤ C * n) →
    Tendsto (fun n : ℕ ↦ d 2 n / Real.sqrt n) atTop atTop ∧
      ∀ k ≥ 3, (fun n : ℕ ↦ d k n) =O[atTop] (fun n : ℕ ↦ Real.sqrt n)

/-- Core: `M n ≤ d₂(n)²` eventually for every `M`, and `d_k(n)² ≤ C n` eventually for `k ≥ 3`. -/
def H2 : Prop :=
  (∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * n ≤ d 2 n ^ 2) ∧
    ∀ k ≥ 3, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, d k n ^ 2 ≤ C * n

theorem main : H1 → H2 → type_of% @OMA.S_erdos_529.main :=
  fun h1 h2 => h1 h2

end OMA.R_erdos_529_R2
