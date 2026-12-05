import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Dist

/-!
# Three asymptotic lines for the Slater–Vélez permutation

Source: https://oeis.org/A308009, with the greedy rule in A081145.
Here “roughly straight lines” means that the ratios a(n)/n have exactly
three limiting values, each approached at arbitrarily large indices.
The decimal slopes in the source are estimates, not prescribed constants.
This is separate from the permutation property of the absolute differences.
Credit: @OriRune
-/

namespace OMA.S_oeis_a308009

open Filter
open scoped Topology

def Greedy (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    IsLeast {v : ℕ | 0 < v ∧
      (∀ i : ℕ, 1 ≤ i → i < n → v ≠ a i) ∧
      ∀ i : ℕ, 2 ≤ i → i < n → Nat.dist v (a (n - 1)) ≠ Nat.dist (a i) (a (i - 1))}
      (a n)

theorem main :
    ∀ a : ℕ → ℕ, Greedy a →
      ∃ slopes : Fin 3 → ℝ, StrictMono slopes ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          ∃ i, |(a n : ℝ) / n - slopes i| < ε) ∧
        (∀ (i : Fin 3) (ε : ℝ), 0 < ε → ∀ N : ℕ,
          ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ |(a n : ℝ) / n - slopes i| < ε) := by
  sorry

end OMA.S_oeis_a308009
