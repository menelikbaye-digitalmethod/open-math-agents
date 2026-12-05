import FormalConjectures.ErdosProblems.«950»

/-!
# Erdős Problem 950 (ii): a rational core for `limsup f(n) = ∞`

`f(n) = ∑_{p<n} 1/(n-p)` is a sum of rationals. `H2` is the rational core: for all naturals
`M, N` there is `n ≥ N` with `M ≤ ∑_{p<n} 1/(n-p)` computed in `ℚ`. `H1` is the bridge in
`EReal`: the rational sum casts to `f(n)`, so `M ≤ f(n)` frequently, hence `M ≤ limsup f` for every
`M`; every real `y` is below some natural `M`, so the `limsup` is `⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos950_erdos_950_parts_ii_R2

open Filter
open scoped Asymptotics Nat.Prime

/-- Bridge: frequent rational lower bounds for every `M` give `limsup f = ⊤` in `EReal`. -/
def H1 : Prop :=
  (∀ M N : ℕ, ∃ n ≥ N,
      (M : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Prime, (1 : ℚ) / ((n : ℚ) - p)) →
    atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) = ⊤

/-- Rational core: for every `M`, `M ≤ ∑_{p<n} 1/(n-p)` for arbitrarily large `n`. -/
def H2 : Prop :=
  ∀ M N : ℕ, ∃ n ≥ N,
    (M : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Prime, (1 : ℚ) / ((n : ℚ) - p)

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_ii_R2
