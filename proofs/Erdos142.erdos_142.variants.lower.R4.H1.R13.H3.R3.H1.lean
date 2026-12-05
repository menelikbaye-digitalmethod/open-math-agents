import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3
-- Credit: @Dolcruz

/-!
# Weighted Cauchy Condensation for Nonnegative Antitone Sequences

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3.H1`: for any nonnegative antitone
sequence `a : ℕ → ℝ` and `ε ≥ 0`, grouping `range (2 ^ M)` into dyadic blocks `[2 ^ m, 2 ^ (m + 1))`
bounds every partial sum `∑_{j < 2 ^ M} j ^ ε * a j` by
`0 ^ ε * a 0 + 2 ^ ε * ∑_{m < M} 2 ^ ((1 + ε) * m) * a (2 ^ m)`.
Hence summability of the condensed series implies summability of `j ^ ε * a j`.
-/

open Finset Real

private lemma block_bound (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hnn : ∀ j, 0 ≤ a j) (hanti : Antitone a) (m : ℕ) :
    ∑ j ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (j : ℝ) ^ ε * a j ≤
      (2 : ℝ) ^ ε * ((2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)) := by
  have hterm : ∀ j ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
      (j : ℝ) ^ ε * a j ≤ (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) * a (2 ^ m) := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have haj : a j ≤ a (2 ^ m) := hanti hlo
    have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hhi.le
    have hj_pow : (j : ℝ) ^ ε ≤ ((2 : ℝ) ^ (m + 1)) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg j) hj_le hε
    have h2pow : ((2 : ℝ) ^ (m + 1)) ^ ε = (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) := by
      have h2pos : (0 : ℝ) ≤ 2 := by norm_num
      rw [← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul h2pos, Nat.cast_succ,
        show ((m : ℝ) + 1) * ε = ε + ε * (m : ℝ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      (j : ℝ) ^ ε * a j ≤ ((2 : ℝ) ^ (m + 1)) ^ ε * a (2 ^ m) :=
        mul_le_mul hj_pow haj (hnn j) (Real.rpow_nonneg (by positivity) ε)
      _ = (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) * a (2 ^ m) := by rw [h2pow]
  have hcard : (Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
    rw [Nat.card_Ico, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Nat.add_sub_cancel]
  have hpow_comb : (2 : ℝ) ^ m * ((2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ))) =
      (2 : ℝ) ^ ε * (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [← Real.rpow_natCast (2 : ℝ) m]
    have hmul : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (ε * (m : ℝ)) = (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) := by
      rw [← Real.rpow_add h2pos]
      congr 1
      ring
    calc
      (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)))
          = (2 : ℝ) ^ ε * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (ε * (m : ℝ))) := by ring
      _ = (2 : ℝ) ^ ε * (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) := by rw [hmul]
  calc
    ∑ j ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (j : ℝ) ^ ε * a j
        ≤ ∑ _j ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
            (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) * a (2 ^ m) :=
      Finset.sum_le_sum hterm
    _ = ((Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card : ℝ) *
          ((2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) * a (2 ^ m)) := by
      simp
    _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)) * a (2 ^ m)) := by
      rw [hcard]
      push_cast
      rfl
    _ = ((2 : ℝ) ^ m * ((2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (m : ℝ)))) * a (2 ^ m) := by ring
    _ = (2 : ℝ) ^ ε * ((2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)) := by
      rw [hpow_comb]
      ring

private lemma dyadic_partial_sum_le (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hnn : ∀ j, 0 ≤ a j) (hanti : Antitone a) (M : ℕ) :
    ∑ j ∈ range (2 ^ M), (j : ℝ) ^ ε * a j ≤
      (0 : ℝ) ^ ε * a 0 +
        (2 : ℝ) ^ ε * ∑ m ∈ range M, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hle : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ M)
    rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ, mul_add]
    have hblk := block_bound a ε hε hnn hanti M
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3.H1 := by
  intro a ε hε hnn hanti hsum
  refine summable_of_sum_range_le (c := (0 : ℝ) ^ ε * a 0 +
      (2 : ℝ) ^ ε * ∑' m : ℕ, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)) ?_ ?_
  · intro j
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) ε) (hnn j)
  · intro N
    have hN_le : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
    have hsub : range N ⊆ range (2 ^ N) := Finset.range_mono hN_le
    have h1 : ∑ j ∈ range N, (j : ℝ) ^ ε * a j ≤ ∑ j ∈ range (2 ^ N), (j : ℝ) ^ ε * a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) ε) (hnn j)
    have h2 := dyadic_partial_sum_le a ε hε hnn hanti N
    have h3 : ∑ m ∈ range N, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) ≤
        ∑' m : ℕ, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) :=
      hsum.sum_le_tsum (range N) fun m _ =>
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hnn (2 ^ m))
    have h4 : (2 : ℝ) ^ ε * ∑ m ∈ range N, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) ≤
        (2 : ℝ) ^ ε * ∑' m : ℕ, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) ε)
    linarith
