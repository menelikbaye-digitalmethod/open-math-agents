import FormalConjectures.ErdosProblems.«3»

/-!
# Erdős Problem 3 (Gowers form): an integer core for `r_k(N) ≪ N (log log N)^(-c)`

The target asks for a real `c > 0` with a real power of `log log N`. `H2` is the integer core with
`c = 1/j`: naturals `j ≥ 1`, `C`, `N₀` with `r_k(N)^j M ≤ C^j N^j` for `N ≥ N₀`, where
`M = log₂ log₂ N` (`log₂ = Nat.log 2`). `H1` is the bridge: for `N ≥ 16`, `log N < log₂ N + 1`
and `log log N < log₂ log₂ N + 1 ≤ 2M`, so `(r_k(N) (log log N)^(1/j))^j ≤ (2 C N)^j`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2

open Asymptotics Filter

/-- Bridge: the iterated binary-logarithm integer bound gives the real `(log log N)^(-c)` bound. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ j C N₀ : ℕ, 0 < j ∧ ∀ N : ℕ, N₀ ≤ N →
      Erdos3.r k N ^ j * Nat.log 2 (Nat.log 2 N) ≤ C ^ j * N ^ j) →
    ∀ (k : ℕ) (_ : 3 ≤ k), ∃ c > (0 : ℝ),
      (fun N ↦ (Erdos3.r k N : ℝ)) ≪ fun N : ℕ ↦ (N : ℝ) * Real.log (Real.log N) ^ (-c)

/-- Integer core: `r_k(N)^j log₂ log₂ N ≤ C^j N^j` for large `N`, for some `j ≥ 1`, each `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ j C N₀ : ℕ, 0 < j ∧ ∀ N : ℕ, N₀ ≤ N →
    Erdos3.r k N ^ j * Nat.log 2 (Nat.log 2 N) ≤ C ^ j * N ^ j

theorem main : H1 → H2 → type_of% @Erdos3.erdos_3.variants.gowers := fun h1 h2 => h1 h2

end OMA.R_Erdos3_erdos_3_variants_gowers_R2
