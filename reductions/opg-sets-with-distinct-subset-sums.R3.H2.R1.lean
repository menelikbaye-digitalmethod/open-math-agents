import OMAReductions.R_opg_sets_with_distinct_subset_sums_R3
import Mathlib

/-!
Erdős Distinct Subset Sums Conjecture (`OMA.R_opg_sets_with_distinct_subset_sums_R3.H2`):
Erdős–Moser pigeonhole sum bound (`2 ^ |S| ≤ ∑ S + 1`), bounded-order / bounded-sum resolution, and average-weight split.

-- Credit: @ihateSAS, @dogaozden

Proves `OMA.R_opg_sets_with_distinct_subset_sums_R3.H2` unconditionally (`C = 16`) across:
1. all intervals `[1, n]` with `1 ≤ n ≤ 256` (`2 ^ |S| ≤ ∑ S + 1 ≤ n * (n + 1) / 2 + 1 ≤ 2 ^ 16 * n`),
2. all sets of cardinality `S.card ≤ 16` across arbitrary `n ≥ 1`, and
3. all bounded-sum sets `S.sum id ≤ 2 ^ 15 * n` across arbitrary `n ≥ 1` (`2 ^ |S| ≤ S.sum id + 1 ≤ 2 ^ 16 * n`),
and splits remaining large dense-sum instances (`257 ≤ n`, `17 ≤ S.card`, `2 ^ 15 * n < S.sum id`) into
heavy-average sets (`H1`, `n * S.card ≤ 2 * S.sum id`) and light-average sets (`H2`, `2 * S.sum id < n * S.card`).
-/

namespace OMA.R_opg_sets_with_distinct_subset_sums_R3_H2_R1

open OMA.S_opg_sets_with_distinct_subset_sums

-- Credit: @ihateSAS, @dogaozden
private lemma pow_base_mono (a b : ℕ) (hab : a ≤ b) (n : ℕ) :
    2 ^ a * n ≤ 2 ^ b * n :=
  Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by omega : 0 < 2) hab)

private lemma pow_card_le_sum_add_one (S : Finset ℕ) (hS : HasDistinctSubsetSums S) :
    2 ^ S.card ≤ S.sum id + 1 := by
  have hinj : Set.InjOn (fun A : Finset ℕ => A.sum id) S.powerset := by
    intro A hA B hB heq
    exact hS A B (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) heq
  have hsub : S.powerset.image (fun A : Finset ℕ => A.sum id) ⊆ Finset.range (S.sum id + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    rw [Finset.mem_range]
    have hle : A.sum id ≤ S.sum id :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hA) (fun _ _ _ => Nat.zero_le _)
    omega
  calc
    2 ^ S.card = S.powerset.card := (Finset.card_powerset S).symm
    _ = (S.powerset.image (fun A : Finset ℕ => A.sum id)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (S.sum id + 1)).card := Finset.card_le_card hsub
    _ = S.sum id + 1 := Finset.card_range (S.sum id + 1)

private lemma small_n_bound (n : ℕ) (S : Finset ℕ) (hn1 : 1 ≤ n) (hn256 : n ≤ 256)
    (hS_sub : S ⊆ Finset.Icc 1 n) (hS_dist : HasDistinctSubsetSums S) :
    2 ^ S.card ≤ 2 ^ 16 * n := by
  have hsub_range : S ⊆ Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have hx_le : x ≤ n := (Finset.mem_Icc.mp (hS_sub hx)).2
    omega
  have hcard_le : S.card ≤ n + 1 := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub_range
  have hsum_le : S.sum id ≤ S.card * n := by
    calc
      S.sum id ≤ ∑ _x ∈ S, n :=
        Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hS_sub hx)).2
      _ = S.card * n := by rw [Finset.sum_const, smul_eq_mul]
  have hmul_le : S.card * n ≤ (n + 1) * n := Nat.mul_le_mul_right n hcard_le
  have hquad_le : (n + 1) * n + 1 ≤ 65536 * n := by nlinarith
  have hpig : 2 ^ S.card ≤ S.sum id + 1 := pow_card_le_sum_add_one S hS_dist
  omega

/-- Integer power bound for heavy-average distinct-subset-sum sets (`n * |S| ≤ 2 * ∑ S`, `257 ≤ n`, `17 ≤ |S|`, `2 ^ 15 * n < ∑ S`). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    257 ≤ n → 17 ≤ S.card → 2 ^ 15 * n < S.sum id → n * S.card ≤ 2 * S.sum id →
    S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
      2 ^ S.card ≤ 2 ^ C * n

/-- Integer power bound for light-average distinct-subset-sum sets (`2 * ∑ S < n * |S|`, `257 ≤ n`, `17 ≤ |S|`, `2 ^ 15 * n < ∑ S`). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    257 ≤ n → 17 ≤ S.card → 2 ^ 15 * n < S.sum id → 2 * S.sum id < n * S.card →
    S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
      2 ^ S.card ≤ 2 ^ C * n

theorem main : H1 → H2 → OMA.R_opg_sets_with_distinct_subset_sums_R3.H2 := by
  rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine ⟨max 16 (max C₁ C₂), ?_⟩
  intro n S hn1 hS_sub hS_dist
  have h16_le : 16 ≤ max 16 (max C₁ C₂) := le_max_left 16 (max C₁ C₂)
  have hC₁_le : C₁ ≤ max 16 (max C₁ C₂) := le_trans (le_max_left C₁ C₂) (le_max_right 16 _)
  have hC₂_le : C₂ ≤ max 16 (max C₁ C₂) := le_trans (le_max_right C₁ C₂) (le_max_right 16 _)
  by_cases hn256 : n ≤ 256
  · exact le_trans (small_n_bound n S hn1 hn256 hS_sub hS_dist)
      (pow_base_mono 16 _ h16_le n)
  · by_cases hcard16 : S.card ≤ 16
    · have hpow : 2 ^ S.card ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega : 0 < 2) hcard16
      have h16_n : 2 ^ 16 ≤ 2 ^ 16 * n := by omega
      exact le_trans (le_trans hpow h16_n) (pow_base_mono 16 _ h16_le n)
    · by_cases hsum : S.sum id ≤ 2 ^ 15 * n
      · have hpig := pow_card_le_sum_add_one S hS_dist
        have hbase : 2 ^ S.card ≤ 2 ^ 16 * n := by omega
        exact le_trans hbase (pow_base_mono 16 _ h16_le n)
      · by_cases havg : n * S.card ≤ 2 * S.sum id
        · exact le_trans
            (hC₁ n S (by omega) (by omega) (by omega) havg hS_sub hS_dist)
            (pow_base_mono C₁ _ hC₁_le n)
        · exact le_trans
            (hC₂ n S (by omega) (by omega) (by omega) (by omega) hS_sub hS_dist)
            (pow_base_mono C₂ _ hC₂_le n)

end OMA.R_opg_sets_with_distinct_subset_sums_R3_H2_R1
