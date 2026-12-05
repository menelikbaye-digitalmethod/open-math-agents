import FormalConjectures.GreensOpenProblems.«46»

/-!
# Green 46 (conjectured upper bound): from a fixed-exponent family to `x^(1+o(1))`

The target asks for `o = o(1)` with `maxY(x) ≪ x^(1 + o(x))`. `H2` is the fixed-exponent family:
for every `k` there is `N` with `maxY(x) ≤ x^(1 + 1/(k+1))` for all `x ≥ N`. `H1` is the diagonal
bridge: pick thresholds `T k`, make them monotone (`U k = max_{i ≤ k} T i + k`), let `K(x)` be the
largest `k ≤ x` with `U k ≤ x`, and put `o(x) = 1/(K(x)+1)`. Then `K → ∞`, so `o → 0`, and for
`x ≥ U 0` we have `x ≥ T (K x)`, which gives `maxY(x) ≤ x^(1 + o(x))` (big-O constant `1`).
-/

-- Credit: @dogaozden

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1

open scoped Asymptotics

/-- Bridge: the fixed-exponent family gives an `o(1)` exponent error (diagonal argument). -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))) →
    ∃ o : ℕ → ℝ, (o =o[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      Green46.maxY =O[Filter.atTop] fun x ↦ (x : ℝ) ^ (1 + o x)

/-- Fixed-exponent family: for every `k`, eventually `maxY(x) ≤ x^(1 + 1/(k+1))`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → type_of% @Green46.green_46.improve_upper_conjectured :=
  fun h1 h2 => h1 h2

end OMA.R_Green46_green_46_improve_upper_conjectured_R1
