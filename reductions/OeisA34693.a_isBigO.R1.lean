import FormalConjectures.OEIS.«34693»

/-!
# OEIS A034693 (`a(n) = O(log n · log log n)`): an integer core with binary logarithms

`a(n)` is the least `k` with `kn + 1` prime. `H2` is the integer core: naturals `C, N` with
`a(n) ≤ C · L(n) · L(L(n))` for `n ≥ N`, where `L = Nat.log 2`. `H1` is the bridge:
`L(n) log 2 ≤ log n` gives `L(n) ≤ 2 log n`, and `L(L(n)) log 2 ≤ log L(n) ≤ log log n - log log 2
≤ log log n + 1 ≤ 2 log log n` (once `log log n > 1`) gives `L(L(n)) ≤ 3 log log n`, so
`a(n) ≤ 6C · log n · log log n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA34693_a_isBigO_R1

open Filter

/-- Bridge: the binary-logarithm bound gives the real `O(log n · log log n)`. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n ≥ N, OeisA34693.a n ≤ C * Nat.log 2 n * Nat.log 2 (Nat.log 2 n)) →
    (fun n ↦ (OeisA34693.a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n))

/-- Integer core: `a(n) ≤ C ⌊log₂ n⌋ ⌊log₂ ⌊log₂ n⌋⌋` for all large `n`. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, OeisA34693.a n ≤ C * Nat.log 2 n * Nat.log 2 (Nat.log 2 n)

theorem main : H1 → H2 → type_of% @OeisA34693.a_isBigO :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA34693_a_isBigO_R1
