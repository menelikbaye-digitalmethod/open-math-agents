import FormalConjectures.ErdosProblems.«420»

/-!
# Erdős Problem 420 (ii): an integer core for density of `F(n) = τ((n + ⌊log n⌋)!)/τ(n!)` in `(1, ∞)`

The target is that the values `F(n)` are dense in `(1, ∞)`. `H2` is the integer core: for all
naturals `0 < b < a` and every `k`, some `n` has `(k + 1) |τ((n + ⌊log n⌋)!) b - a τ(n!)| < b τ(n!)`,
i.e. `F(n)` lies within `1/(k+1)` of the rational `a/b > 1`. `H1` is the bridge: rationals are dense,
so for `x > 1` and `ε > 0` pick a rational `q ∈ (max 1 (x - ε/2), x)`, write `q = a/b` in lowest
terms and choose `k` with `1/(k+1) < ε/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos420_erdos_420_parts_ii_R2

open Filter
open scoped ArithmeticFunction.sigma

/-- Bridge: approximability of every rational `a/b > 1` (integer form) gives density in `(1, ∞)`. -/
def H1 : Prop :=
  (∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
      ((k : ℤ) + 1) * |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| <
        b * ((σ 0 n.factorial : ℕ) : ℤ)) →
    Set.Ioi (1 : ℝ) ⊆ closure (Set.range (Erdos420.F fun m ↦ Real.log m))

/-- Integer core: every rational `a/b > 1` is approximated by `F(n)` to within `1/(k+1)`, in cross-multiplied integer form. -/
def H2 : Prop :=
  ∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
    ((k : ℤ) + 1) * |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| <
      b * ((σ 0 n.factorial : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos420_erdos_420_parts_ii_R2
