import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2

import Mathlib.Tactic

/-!
First reduction of the lower-tail step `R1.H1.R2.H1`,
`2 * sum_{n < 2^(m-1)} g n <= sum_{k < m} g (2^k)` eventually.

The lower half `[1, 2^(m-1))` is cut at `2^(m-2)`:

* `H1`: the orders below `2^(m-2)` carry at most a quarter of the cumulative
  2-group count;
* `H2`: the orders in `[2^(m-2), 2^(m-1))` carry at most a quarter of it.

The two quarter-bounds give the step by additivity of the sum (proved in main).
Both are eventual statements; with the real values of `g` (OEIS A000001) both hold
for `m = 9, 10, 11` with growing margin (they first hold at `m = 9`), and neither
alone gives the step.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1

open Erdos1160

/-- Orders below `2^(m-2)` carry at most a quarter of the cumulative 2-group count. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    4 * (∑ n ∈ Finset.Ico 1 (2 ^ (m - 2)), g n) ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- Orders in `[2^(m-2), 2^(m-1))` carry at most a quarter of the cumulative count. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    4 * (∑ n ∈ Finset.Ico (2 ^ (m - 2)) (2 ^ (m - 1)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The lower half splits at `2^(m-2)`. -/
lemma lower_split (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 ^ (m - 1)), g n)
      = (∑ n ∈ Finset.Ico 1 (2 ^ (m - 2)), g n)
        + (∑ n ∈ Finset.Ico (2 ^ (m - 2)) (2 ^ (m - 1)), g n) := by
  have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have h2 : 2 ^ (m - 2) ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← Finset.sum_Ico_consecutive (fun n => g n) h1 h2]

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2.H1
  filter_upwards [h1, h2] with m hm1 hm2
  rw [lower_split m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1
