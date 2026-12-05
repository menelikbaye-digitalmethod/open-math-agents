import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2

import Mathlib.Tactic

/-!
First reduction of the window step `R1.H1.R2.H2`,
`2 * sum_{2^(m-1) < n < 2^m} g n <= sum_{k < m} g (2^k)` eventually.

The open dyadic window is cut by divisibility by `2^(m-3)`. For large `m` the
divisible part is exactly the three dominant orders

`3 * 2^(m-2)`, `5 * 2^(m-3)`, `7 * 2^(m-3)`,

so `H1` isolates the bounded-odd-cofactor crux, while `H2` collects everything
else in the window (orders whose 2-part is at most `2^(m-4)`). Each part is asked
to carry at most a quarter of the cumulative 2-group count, so the two together
give the window bound. Both are eventual statements; with the real values of `g`
(OEIS A000001) the two quarter-bounds hold for `m = 10, 11` with growing margin
(they first hold at `m = 10`), and neither alone gives the step. The main proof is
only the filter split of the sum together with the arithmetic.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1

open Erdos1160

/-- The window orders divisible by `2^(m-3)`: the three dominant orders for large `m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    4 * (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The remaining window orders, whose 2-part is at most `2^(m-4)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    4 * (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => ¬ (2 ^ (m - 3) ∣ n)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The window splits into the orders divisible by `2^(m-3)` and the rest. -/
lemma window_split (m : ℕ) :
    (∑ n ∈ Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m), g n)
      = (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n), g n)
        + (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
            (fun n => ¬ (2 ^ (m - 3) ∣ n)), g n) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m))
    (fun n => 2 ^ (m - 3) ∣ n) (fun n => g n)]

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2.H2
  filter_upwards [h1, h2] with m hm1 hm2
  rw [window_split m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1
