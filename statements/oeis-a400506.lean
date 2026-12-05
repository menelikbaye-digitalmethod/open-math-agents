import Mathlib

/-!
# OEIS A400506

Sources: https://oeis.org/A400506 and https://oeis.org/A295741

Here `a n` is the least divisor giving a prime difference, with the
source's special value `a 1 = 1`. The auxiliary sequence `b` is
A295741, defined using the prime sum. The arithmetic mean is expressed
by the equivalent inequality with both sides multiplied by two.
-/

open Filter Finset
open scoped Topology

namespace OMA.S_oeis_a400506

noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ i ∈ range n, Nat.nth Nat.Prime i

theorem main :
    ∃ a b : ℕ → ℕ, a 1 = 1 ∧
      (∀ n > 1, IsLeast
        {d : ℕ | 0 < d ∧ d ∣ primorial n ∧ Nat.Prime (primorial n / d - d)}
        (a n)) ∧
      (∀ n > 0, IsLeast
        {d : ℕ | 0 < d ∧ d ∣ primorial n ∧ Nat.Prime (primorial n / d + d)}
        (b n) ∧ a n + b n < 2 * Nat.nth Nat.Prime (n - 1)) ∧
      Tendsto (fun N : ℕ =>
        (∑ i ∈ range N, (a (i + 1) : ℝ)) /
          (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a400506
