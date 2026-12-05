import OMAStatements.S_arxiv_1911_03190
import Mathlib

/-!
First equality: the pairs with `k₁ + k₂ = N` are `(k, N - k)` and `sin((N - k)π/N) = sin(π - kπ/N)`.
Second: `1/(k(N-k)) = (1/N)(1/k + 1/(N-k))`, the reflection `k ↦ N - k` maps the second part to the
first (as `sin(π - x) = sin x`), and the extra term `k = N` vanishes since `sin π = 0`.
-/

open Real Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsub : ∀ k ∈ Icc 1 (N - 1), ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by
    intro k hk
    rw [mem_Icc] at hk
    rw [Nat.cast_sub (by omega)]
  have harg : ∀ k ∈ Icc 1 (N - 1), ((N - k : ℕ) : ℝ) * π / N = π - k * π / N := by
    intro k hk
    rw [hsub k hk]
    field_simp
  refine ⟨?_, ?_⟩
  · refine Finset.sum_bij' (fun p _ => p.1) (fun k _ => (k, N - k)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_product, mem_Icc] at hk ⊢
      omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      ext
      · rfl
      · simp only
        omega
    · intro k hk
      rfl
    · intro p hp
      have hp' := hp
      simp only [mem_filter, mem_product, mem_Icc] at hp'
      have hk : p.1 ∈ Icc 1 (N - 1) := by rw [mem_Icc]; omega
      have e2 : p.2 = N - p.1 := by omega
      rw [e2, harg _ hk, hsub _ hk]
  · have hs : ∀ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) *
        sin (π - k * π / N) = (1 / N) * (sin (k * π / N) ^ 2 / k) +
          (1 / N) * (sin (((N - k : ℕ) : ℝ) * π / N) ^ 2 / ((N - k : ℕ) : ℝ)) := by
      intro k hk
      have hk' := hk
      rw [mem_Icc] at hk'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hNk : (N : ℝ) - k ≠ 0 := by
        have : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
        linarith
      rw [harg k hk, hsub k hk, sin_pi_sub]
      field_simp
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib]
    have hrefl : ∑ k ∈ Icc 1 (N - 1),
        (1 / (N : ℝ)) * (sin (((N - k : ℕ) : ℝ) * π / N) ^ 2 / ((N - k : ℕ) : ℝ)) =
        ∑ k ∈ Icc 1 (N - 1), (1 / (N : ℝ)) * (sin (k * π / N) ^ 2 / k) := by
      refine Finset.sum_bij' (fun k _ => N - k) (fun k _ => N - k) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [mem_Icc] at hk; omega
      · intro k hk; simp only [mem_Icc] at hk; omega
      · intro k hk; rfl
    rw [hrefl]
    have hlast : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [hlast, Finset.sum_insert (by simp only [mem_Icc]; omega), mul_add]
    have hz : sin ((N : ℝ) * π / N) = 0 := by
      rw [mul_div_cancel_left₀ π hN0, sin_pi]
    rw [hz, Finset.mul_sum]
    simp only [zero_pow two_ne_zero, zero_div, mul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
