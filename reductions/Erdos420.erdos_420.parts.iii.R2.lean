import FormalConjectures.ErdosProblems.«420»

/-!
# Erdős Problem 420 (iii): an integer core for density of `F_f(n) = τ((n + ⌊f n⌋)!)/τ(n!)` in `(1, ∞)`

For monotone `f → ∞` with `f(n) ≤ log n`, the target is that the values `F_f(n)` are dense in
`(1, ∞)`. `H2` is the integer core: for every such `f`, all naturals `0 < b < a` and every `k`, some
`n` has `(k + 1) |τ((n + ⌊f n⌋)!) b - a τ(n!)| < b τ(n!)`. `H1` is the bridge: rationals are dense,
so for `x > 1` and `ε > 0` pick a rational `q ∈ (max 1 (x - ε/2), x)`, write `q = a/b` in lowest
terms and choose `k` with `1/(k+1) < ε/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos420_erdos_420_parts_iii_R2

open Filter
open scoped ArithmeticFunction.sigma

/-- Bridge: approximability of every rational `a/b > 1` (integer form) gives density in `(1, ∞)`. -/
def H1 : Prop :=
  (∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
      ∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
        ((k : ℤ) + 1) * |((σ 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| <
          b * ((σ 0 n.factorial : ℕ) : ℤ)) →
    ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
      Set.Ioi (1 : ℝ) ⊆ closure (Set.range (Erdos420.F f))

/-- Integer core: for each admissible `f`, every rational `a/b > 1` is approximated by `F_f(n)` to within `1/(k+1)`, in integer form. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
    ∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
      ((k : ℤ) + 1) * |((σ 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| <
        b * ((σ 0 n.factorial : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos420_erdos_420_parts_iii_R2
