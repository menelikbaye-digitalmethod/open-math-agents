import FormalConjectures.ErdosProblems.«126»

/-!
# Erdős Problem 126 (little-o form): an integer core for `f(n) = o(n / log n)`

The target asks, for the extremal function `f` of the problem, that `f(n) = o(n / log n)` over the
reals. `H2` is the integer core, keeping the hypothesis: for every `m ≥ 1`, eventually `n ^ (m f(n)) ≤ 2 ^ n`.
`H1` is the bridge: taking logarithms, `m f(n) log n ≤ n log 2 ≤ n`; given `c > 0`, pick `m` with `1/m < c`,
so `f(n) ≤ n / (m log n) ≤ c n / log n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `n ^ (m f(n)) ≤ 2 ^ n` for every `m ≥ 1` give `f(n) = o(n / log n)`. -/
def H1 : Prop :=
  (∀ f : ℕ → ℕ, Erdos126.IsMaximalAddFactorsCard f →
      ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ (m * f n) ≤ 2 ^ n) →
    ∀ (f : ℕ → ℕ), Erdos126.IsMaximalAddFactorsCard f →
      (fun (n : ℕ) => (f n : ℝ)) =o[atTop] (fun (n : ℕ) => n / Real.log n)

/-- Integer core: for every such `f` and every `m ≥ 1`, eventually `n ^ (m f(n)) ≤ 2 ^ n`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Erdos126.IsMaximalAddFactorsCard f →
      ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ (m * f n) ≤ 2 ^ n

theorem main : H1 → H2 → type_of% @Erdos126.erdos_126.variants.isLittleO := fun h1 h2 => h1 h2

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R2
