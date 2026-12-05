import FormalConjectures.OEIS.«34693»

/-!
# OEIS A034693, `a_unbounded`: an integer core with binary logarithms

The statement says that `a(n) / (log n · log log n)` is unbounded above. `H2` is the integer
core: for every natural `C` some `n ≥ 16` with `C (L + 1)(L' + 1) < a(n)`, where `L = log₂ n` and
`L' = log₂ (L + 1)` are `Nat.log 2`. `H1` is the bridge: `n < 2^(L+1)` and `log 2 < 1` give
`log n < L + 1`, the same argument once more gives `log log n < L' + 1`, and `log log n > 0` for
`n ≥ 16`; so the real ratio exceeds `C`, for every `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA34693_a_unbounded_R1

open OeisA34693

/-- Integer core: for every `C` some `n ≥ 16` with `C (log₂ n + 1)(log₂ (log₂ n + 1) + 1) < a(n)`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ n : ℕ, 16 ≤ n ∧
    C * ((Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 1) + 1)) < a n

/-- Bridge: the binary-logarithm core gives unboundedness of `a(n) / (log n · log log n)`. -/
def H1 : Prop :=
  (∀ C : ℕ, ∃ n : ℕ, 16 ≤ n ∧
    C * ((Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 1) + 1)) < a n) →
  ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n)))

theorem main : H1 → H2 → type_of% @OeisA34693.a_unbounded := fun h1 h2 => h1 h2

end OMA.R_OeisA34693_a_unbounded_R1
