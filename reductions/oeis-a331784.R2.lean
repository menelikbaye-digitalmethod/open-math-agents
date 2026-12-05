import OMAStatements.S_oeis_a331784

/-!
# A331784 vs A331912: an integer core for `b(n)/a(n) → 1`

The target is a real limit of a quotient. `H2` is the integer core: for every `m ≥ 1` there is
`N₀` such that every `n ≥ N₀` has `a(n) ≥ 1`, `m b(n) ≤ (m+1) a(n)` and `m a(n) ≤ (m+1) b(n)`.
`H1` is the bridge: dividing by `m a(n)` gives `1 - 1/m ≤ b(n)/a(n) ≤ 1 + 1/m`, and taking
`m > 1/ε` gives convergence to `1`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a331784_R2

/-- Bridge: two-sided integer ratio bounds for every `m` give `b(n)/a(n) → 1`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ OMA.S_oeis_a331784.a n ∧
      m * OMA.S_oeis_a331784.b n ≤ (m + 1) * OMA.S_oeis_a331784.a n ∧
      m * OMA.S_oeis_a331784.a n ≤ (m + 1) * OMA.S_oeis_a331784.b n) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a331784.b n : ℝ) / (OMA.S_oeis_a331784.a n : ℝ))
      Filter.atTop (nhds 1)

/-- Integer core: `b(n)/a(n) ∈ [m/(m+1), (m+1)/m]` eventually, cleared to `ℕ`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ OMA.S_oeis_a331784.a n ∧
    m * OMA.S_oeis_a331784.b n ≤ (m + 1) * OMA.S_oeis_a331784.a n ∧
    m * OMA.S_oeis_a331784.a n ≤ (m + 1) * OMA.S_oeis_a331784.b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331784.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a331784_R2
