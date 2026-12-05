import FormalConjectures.ErdosProblems.«30»

/-!
# Erdős Problem 30 (`O(1)` variant): an integer core

The target is the real asymptotic statement `h(N) - √N = O(1)`. `H2` is the integer core:
a single integer `C` with `h(N) ≤ ⌊√N⌋ + C` and `⌊√N⌋ ≤ h(N) + C` for every `N` (integer square
root `Nat.sqrt`). `H1` is the bridge: `⌊√N⌋ ≤ √N < ⌊√N⌋ + 1` gives `|h(N) - √N| ≤ C + 1`, which is
the big-O bound against the constant function `1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R3

open Filter
open scoped Asymptotics

/-- Bridge: a uniform two-sided integer-square-root bound implies `h(N) - √N = O(1)`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ N : ℕ, Erdos30.h N ≤ Nat.sqrt N + C ∧ Nat.sqrt N ≤ Erdos30.h N + C) →
    (fun N => (Erdos30.h N : ℝ) - (N : ℝ).sqrt) =O[atTop] fun _ => (1 : ℝ)

/-- Integer core: `h(N)` stays within a fixed integer distance of `⌊√N⌋`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, Erdos30.h N ≤ Nat.sqrt N + C ∧ Nat.sqrt N ≤ Erdos30.h N + C

theorem main : H1 → H2 → type_of% @Erdos30.erdos_30.variants.O_one := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_variants_O_one_R3
