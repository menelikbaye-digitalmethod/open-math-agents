import OMAReductions.R_Erdos101_erdos_101_R18_H2_R2
import Mathlib

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma dcov {D0 x : ℕ} : ∀ K, D0 ≤ x → x < 2 ^ K * D0 →
    ∃ j ∈ range K, 2 ^ j * D0 ≤ x ∧ x < 2 ^ (j + 1) * D0
  | 0, h1, h2 => by simp at h2; omega
  | m + 1, h1, h2 => if h : x < 2 ^ m * D0 then
      let ⟨j, hj, hlo, hhi⟩ := dcov m h1 h
      ⟨j, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)), hlo, hhi⟩
    else ⟨m, mem_range.mpr (Nat.lt_succ_self m), by omega, h2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R2.H1 := fun η hη0 _ => by
  let K : ℕ := ⌈1 / η⌉₊ + 2
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  refine ⟨η / K, by positivity, ⌈2 / η⌉₊ + 1, fun n S deg hN hSc hSd => ?_⟩
  have hn2 : 2 ≤ η * n := by
    have : 2 / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / η⌉₊ ≤ n))
    rw [mul_comm]; exact (div_le_iff₀ hη0).mp this
  have hnp : (0 : ℝ) < n := by nlinarith
  let D0 : ℕ := ⌊η * n⌋₊
  have hD0l : (D0 : ℝ) ≤ η * n := Nat.floor_le (by linarith)
  have hD0g : (η / 2) * n ≤ D0 := by linarith [Nat.sub_one_lt_floor (η * (n : ℝ))]
  have hpowK : (1 : ℝ) < (2 : ℝ) ^ K * η :=
    (div_lt_iff₀ hη0).mp ((Nat.le_ceil _).trans_lt (by exact_mod_cast lt_of_le_of_lt (by omega : ⌈1 / η⌉₊ ≤ K) (Nat.lt_two_pow_self (n := K))))
  have htop : n < 3 * (2 ^ K * D0) := by
    have : (n : ℝ) < 3 * ((2 ^ K * D0 : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) K]
    exact_mod_cast this
  let W : ℕ → Finset ℝ² := fun j => S.filter fun p => 2 ^ j * D0 ≤ deg p ∧ deg p < 2 ^ (j + 1) * D0
  have hcov : S ⊆ (range K).biUnion W := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hSd p hp
    obtain ⟨j, hj, h1, h2⟩ := dcov K (by exact_mod_cast hD0l.trans hlo) (by omega)
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hp, h1, h2⟩⟩
  obtain ⟨j, _, hmax⟩ := (range K).exists_max_image (fun i => (W i).card) ⟨0, mem_range.mpr (by omega)⟩
  have hsum : S.card ≤ K * (W j).card := by
    calc S.card ≤ ((range K).biUnion W).card := card_le_card hcov
      _ ≤ ∑ i ∈ range K, (W i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ range K, (W j).card := sum_le_sum hmax
      _ = K * (W j).card := by simp
  have hWc : (η / K) * n ≤ (W j).card := by
    have : η * n ≤ K * ((W j).card : ℝ) := hSc.trans (by exact_mod_cast hsum)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hDg : (η / K) * n ≤ (2 ^ j * D0 : ℕ) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη0.le (by norm_num) hKr) hnp.le).trans
      (hD0g.trans (by exact_mod_cast Nat.le_mul_of_pos_left D0 (Nat.two_pow_pos j)))
  obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < (W j).card by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (η / K) * n) hWc)
  obtain ⟨hp0S, hp0l, -⟩ := mem_filter.mp hp0
  refine ⟨W j, filter_subset _ _, 2 ^ j * D0, hWc, hDg, by have := (hSd p0 hp0S).2; omega, fun p hp => ?_⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
  exact ⟨h1, by rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc] at h2; exact h2⟩
