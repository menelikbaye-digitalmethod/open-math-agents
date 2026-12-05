import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1

import Mathlib.Tactic

/-!
First reduction of the remainder step `R1.H1.R2.H2.R1.H2`,
`4 * sum_{n in the rest of the dyadic window} g n <= A(m)` eventually.

The rest of the window (orders in `(2^(m-1), 2^m)` not divisible by `2^(m-3)`)
is cut by divisibility by `2^(m-4)`:

* `H1`: the orders with 2-part exactly `2^(m-4)` (`9, 11, 13, 15` times `2^(m-4)`)
  carry at most an eighth of the cumulative 2-group count;
* `H2`: the remaining ones (2-part at most `2^(m-5)`) carry at most an eighth.

Two eighth-bounds give the step by the filter split and `4 * (a + b) <= A(m)`
(proved in main). Numerics with OEIS A000001 (n <= 2047): both hold for
`m = 9, 10, 11` with growing margin; they fail below, so both are genuinely
eventual. Neither alone gives the step.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1

open Erdos1160

/-- The window orders whose 2-part is exactly `2^(m-4)`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
        (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => 2 ^ (m - 4) ∣ n), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The remaining window orders, whose 2-part is at most `2^(m-5)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
        (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => ¬ (2 ^ (m - 4) ∣ n)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The rest of the window splits by divisibility by `2^(m-4)`. -/
lemma rest_split (m : ℕ) :
    (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => ¬ (2 ^ (m - 3) ∣ n)), g n)
      = (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
          (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => 2 ^ (m - 4) ∣ n), g n)
        + (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
            (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => ¬ (2 ^ (m - 4) ∣ n)), g n) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => ¬ (2 ^ (m - 3) ∣ n)))
    (fun n => 2 ^ (m - 4) ∣ n) (fun n => g n)]

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1.H2
  filter_upwards [h1, h2] with m hm1 hm2
  rw [rest_split m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1
