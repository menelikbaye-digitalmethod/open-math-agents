import FormalConjectures.ErdosProblems.«535»

/-!
# Erdős Problem 535 (first open case `r = 3`): an integer core for `f_3(N) ≤ N^(c / log log N)`

The target uses the real exponent `c / log log N`. `H2` is the integer core: a natural `C` with
eventually `f_3(N)^M ≤ N^C`, where `M = log₂ log₂ N` (`log₂ = Nat.log 2`). `H1` is the bridge:
for `N ≥ 16`, `log N < log₂ N + 1` and `log log N < log₂ log₂ N + 1 ≤ 2M`, so
`M log f_3(N) ≤ C log N` gives `log f_3(N) ≤ (2C + 1) log N / log log N`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos535_erdos_535_variants_first_open_case_R2

open Filter Real

/-- Bridge: the iterated binary-logarithm integer bound gives the real `N^(c / log log N)` bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop, Erdos535.f 3 N ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C) →
    ∃ c > (0 : ℝ),
      ∀ᶠ (N : ℕ) in atTop,
        (Erdos535.f 3 N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))

/-- Integer core: eventually `f_3(N)^(log₂ log₂ N) ≤ N^C`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop, Erdos535.f 3 N ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C

theorem main : H1 → H2 → type_of% @Erdos535.erdos_535.variants.first_open_case :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos535_erdos_535_variants_first_open_case_R2
