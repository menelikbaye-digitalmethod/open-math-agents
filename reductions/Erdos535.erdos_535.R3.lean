import FormalConjectures.ErdosProblems.«535»

/-!
# Erdős Problem 535: an integer core for `f_r(N) ≤ N^(c / log log N)`

The target uses the real exponent `c / log log N`. `H2` is the integer core: for every `r ≥ 3` a
natural `C` with eventually `f_r(N)^M ≤ N^C`, where `M = log₂ log₂ N` (`log₂ = Nat.log 2`).
`H1` is the bridge: for `N ≥ 16`, `log N < log₂ N + 1` and `log log N < log₂ log₂ N + 1 ≤ 2M`,
so `M log f_r(N) ≤ C log N` gives `log f_r(N) ≤ (2C + 1) log N / log log N`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos535_erdos_535_R3

open Filter Real

/-- Bridge: the iterated binary-logarithm integer bound gives the real `N^(c / log log N)` bound. -/
def H1 : Prop :=
  (∀ r ≥ 3, ∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop,
      Erdos535.f r N ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C) →
    ∀ r ≥ 3, ∃ c > (0 : ℝ),
      ∀ᶠ (N : ℕ) in atTop,
        (Erdos535.f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))

/-- Integer core: eventually `f_r(N)^(log₂ log₂ N) ≤ N^C`, for every `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r ≥ 3, ∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop,
    Erdos535.f r N ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C

theorem main : H1 → H2 → type_of% @Erdos535.erdos_535 := fun h1 h2 => h1 h2

end OMA.R_Erdos535_erdos_535_R3
