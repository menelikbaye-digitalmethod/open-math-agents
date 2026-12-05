import OMAStatements.S_erdos_451

/-!
# Erdős 451: natural-exponent core for the growth of `n_k`

The target asks for the least-good function `f` with `f k < exp(εk)` eventually for every real `ε > 0` and
`k^d < f k` eventually for every real `d > 0`. `H2` keeps the least-good clause and states both growth claims with
natural exponents: `f(k)^m < 2^k` eventually for every natural `m ≥ 1`, and `k^d < f(k)` eventually for every
natural `d`. `H1` is the bridge: pick `m > log 2 / ε`, so `f(k)^m < 2^k ≤ exp(εk)^m`; and bound a real `d` by a
natural `n ≥ d`, using `k ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_451_R2

open Filter Asymptotics

/-- Bridge: natural-exponent growth bounds give the real `exp(εk)` and `k^d` bounds. -/
def H1 : Prop :=
  (∃ f : ℕ → ℕ,
    (∀ k ≥ 1, OMA.S_erdos_451.leastGood k (f k)) ∧
    (∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in Filter.atTop, f k ^ m < 2 ^ k) ∧
    (∀ d : ℕ, ∀ᶠ k : ℕ in Filter.atTop, k ^ d < f k)) →
    ∃ f : ℕ → ℕ,
    (∀ k ≥ 1, OMA.S_erdos_451.leastGood k (f k)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop, (f k : ℝ) < Real.exp (ε*k)) ∧
    (∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ)^d < f k)

/-- Integer core: least-good `f` with `f(k)^m < 2^k` eventually (each `m ≥ 1`) and `k^d < f(k)` eventually (each natural `d`). -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ k ≥ 1, OMA.S_erdos_451.leastGood k (f k)) ∧
    (∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in Filter.atTop, f k ^ m < 2 ^ k) ∧
    (∀ d : ℕ, ∀ᶠ k : ℕ in Filter.atTop, k ^ d < f k)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_451.main := fun h1 h2 => h1 h2

end OMA.R_erdos_451_R2
