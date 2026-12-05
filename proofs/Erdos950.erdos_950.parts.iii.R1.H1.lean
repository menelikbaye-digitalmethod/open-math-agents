import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1
open Finset Real

/-!
# Erdos 950 (iii), bridge step H1

We show that the rational prime-shift bound of `H2` implies the little-o statement
`f = o(log log n)`.

* Reindexing: `f n = sum over p < n prime of 1 / (n - p)` equals the sum over shifts
  `d = n - p` in `[1, n]` with `n - d` prime of `1 / d` (bijection `p ↦ n - p`).
* Logarithm comparison: for `n ≥ 16`, with `k = Nat.log 2 n` and `L = Nat.log 2 k`, we have
  `2 ^ k ≤ n` and `2 ^ L ≤ k`, so `k ≤ log n / log 2 ≤ 2 log n`, hence
  `log k ≤ log 2 + log log n ≤ 2 log log n` (as `log n ≥ 2`), and
  `L ≤ log k / log 2 ≤ 4 log log n`.
* Given `c > 0`, choose `m > 4 / c`; then eventually `m f n ≤ L ≤ 4 log log n ≤ m c log log n`,
  so `f n ≤ c log log n`, with both sides nonnegative.
-/

open Filter Asymptotics

namespace OMAProof.E950iii

theorem f_eq (n : ℕ) :
    Erdos950.f n =
      ∑ d ∈ (Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
  unfold Erdos950.f
  apply sum_nbij' (fun p => n - p) (fun d => n - d)
  · intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_sub_self hp.1.le]
    exact Nat.prime_iff.mpr hp.2
  · intro d hd
    rw [mem_filter, mem_Icc] at hd
    rw [mem_filter, mem_range]
    exact ⟨by omega, Nat.prime_iff.mp hd.2⟩
  · intro p hp
    rw [mem_filter, mem_range] at hp
    show n - (n - p) = p
    omega
  · intro d hd
    rw [mem_filter, mem_Icc] at hd
    show n - (n - d) = d
    omega
  · intro p hp
    rw [mem_filter, mem_range] at hp
    show (1 : ℝ) / ((n : ℝ) - p) = 1 / ((n - p : ℕ) : ℝ)
    rw [Nat.cast_sub hp.1.le]

theorem loglog_bound (n : ℕ) (hn : 16 ≤ n) :
    ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) ≤ 4 * log (log n) := by
  have hl2 := log_two_gt_d9
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ log n := by
    have h1 : log 16 ≤ log n := log_le_log (by norm_num) hnR
    have h16 : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
      norm_num
    linarith
  have hll : log 2 ≤ log (log n) := log_le_log (by norm_num) hlogn
  have hk1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  have h2k : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hkR : ((Nat.log 2 n : ℕ) : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h2k)
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkle : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * log n := by
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hk0]
  have hk1R : (1 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hk1
  have hlogk : log ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * log (log n) := by
    have h1 : log ((Nat.log 2 n : ℕ) : ℝ) ≤ log (2 * log n) :=
      log_le_log (by linarith) hkle
    rw [log_mul (by norm_num) (by linarith)] at h1
    linarith
  have h2L : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have hLR : ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) * log 2 ≤
      log ((Nat.log 2 n : ℕ) : ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h2L)
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hL0]

end OMAProof.E950iii

open OMAProof.E950iii in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_iii_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN⟩ := h (⌈4 / c⌉₊ + 1) (by omega)
  have hmR : 4 / c < ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (4 / c)]
  have hmc : 4 < ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) * c := by
    rwa [div_lt_iff₀ hc] at hmR
  have hm0 : (0 : ℝ) < ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 16, fun n hn => ?_⟩
  have hn1 : N₀ ≤ n := le_of_max_le_left hn
  have hn2 : 16 ≤ n := le_of_max_le_right hn
  have key := hN n hn1
  have keyR : ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) *
      (∑ d ∈ (Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ)) ≤
      ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr key
    push_cast at h1 ⊢
    exact h1
  rw [← f_eq] at keyR
  have hb := loglog_bound n hn2
  have hf0 : 0 ≤ Erdos950.f n := by
    rw [f_eq]
    apply sum_nonneg
    intro d _
    positivity
  have hll0 : 0 ≤ log (log n) := by
    have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.log 2 n))
    linarith
  rw [norm_of_nonneg hf0, norm_of_nonneg hll0]
  have h1 : ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) * Erdos950.f n ≤
      ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) * (c * log (log n)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmc.le) hll0]
  exact le_of_mul_le_mul_left h1 hm0
