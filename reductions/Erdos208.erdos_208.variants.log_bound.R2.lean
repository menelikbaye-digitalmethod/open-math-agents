import FormalConjectures.ErdosProblems.«208»

/-!
# Erdős 208 (log bound): an integer core with binary logarithms

The target is the real big-O bound `s_{n+1} - s_n = O(log s_n)` for the squarefree numbers
`s_n`. `H2` is the integer core: natural numbers `C, N` with `s_{n+1} ≤ s_n + C log₂ s_n` for
`n ≥ N` (`log₂ = Nat.log 2`). `H1` is the bridge: the squarefree numbers are infinite (every prime
is squarefree), so `s` is monotone and the gap is nonnegative; `2^(log₂ m) ≤ m` gives
`log₂ m · log 2 ≤ log m`, and `log 2 > 1/2` gives `log₂ m ≤ 2 log m`, so `2C` works.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R2

open scoped Asymptotics

/-- Bridge: the binary-logarithm integer gap bound gives the real big-O bound. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      Erdos208.erdos208.s (n + 1) ≤ Erdos208.erdos208.s n + C * Nat.log 2 (Erdos208.erdos208.s n)) →
    (fun n : ℕ => (Erdos208.erdos208.s (n + 1) - Erdos208.erdos208.s n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Erdos208.erdos208.s n))

/-- Integer core: `s_{n+1} ≤ s_n + C log₂ s_n` for large `n`. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
    Erdos208.erdos208.s (n + 1) ≤ Erdos208.erdos208.s n + C * Nat.log 2 (Erdos208.erdos208.s n)

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.variants.log_bound := fun h1 h2 => h1 h2

end OMA.R_Erdos208_erdos_208_variants_log_bound_R2
