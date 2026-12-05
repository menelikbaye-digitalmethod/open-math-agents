import FormalConjectures.ErdosProblems.«935»

/-!
# Erdős Problem 935 (iii): an integer core for the ratio limit

With `Q_ℓ(n) = B₂(n(n+1)⋯(n+ℓ))` (the powerful part), the target is `Q_ℓ(n) / n^{ℓ+1} → 0` for
`ℓ ≥ 2`. `H2` is the integer core: for every natural `M`, for all large `n`,
`M · Q_ℓ(n) ≤ n^{ℓ+1}`. `H1` is the bridge: the ratio is nonnegative and at most `1/M`
eventually, and `M` is chosen with `1/M < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos935_erdos_935_parts_iii_R2

open Filter

/-- Bridge: `M Q_ℓ(n) ≤ n^{ℓ+1}` eventually for every `M` gives `Q_ℓ(n)/n^{ℓ+1} → 0`. -/
def H1 : Prop :=
  (∀ ℓ : ℕ, 2 ≤ ℓ → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M * Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤ n ^ (ℓ + 1)) →
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)

/-- Integer core: for every `M`, eventually `M · B₂(n⋯(n+ℓ)) ≤ n^{ℓ+1}`. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    M * Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤ n ^ (ℓ + 1)

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos935_erdos_935_parts_iii_R2
