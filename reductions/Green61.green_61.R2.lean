import FormalConjectures.GreensOpenProblems.«61»

/-!
# Green Problem 61: an integer core for `|A| ≥ n^{1 - o(1)}` when `A + A ⊇ {1², …, n²}`

The target asks for an error function `f → 0` with `n^{1 - f(n)} ≤ |A|` for every `n ≥ 1` and
every `A` whose sumset contains the first `n` squares. `H2` is the integer core: for every `j`,
eventually every such `A` has `n^j ≤ |A|^{j+1}`. `H1` is the bridge: let `m(n)` be the least size of
such an `A` (attained, as `{0} ∪ {1², …, n²}` works) and `f(n) = max(0, 1 - log m(n) / log n)`;
then `n^{1 - f(n)} ≤ n^{log m(n) / log n} = m(n) ≤ |A|` for `n ≥ 2` (and `1 ≤ |A|` for `n = 1`),
while the core gives `0 ≤ f(n) ≤ 1/(j+1)` eventually for every `j`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green61_green_61_R2

open scoped Pointwise Topology
open Filter

/-- Bridge: integer bounds `n^j ≤ |A|^{j+1}` for every `j` give `|A| ≥ n^{1 - o(1)}`. -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ A : Finset ℕ,
      (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ j ≤ A.card ^ (j + 1)) →
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, n ≥ 1 → ∀ (A : Finset ℕ),
        (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A →
          (n : ℝ) ^ (1 - f n) ≤ A.card

/-- Integer core: `|A|^{j+1} ≥ n^j` eventually for every `j`, whenever `A + A ⊇ {1², …, n²}`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ A : Finset ℕ,
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ j ≤ A.card ^ (j + 1)

theorem main : H1 → H2 → type_of% @Green61.green_61 := fun h1 h2 => h1 h2

end OMA.R_Green61_green_61_R2
