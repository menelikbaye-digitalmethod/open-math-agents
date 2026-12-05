import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` `(2r)`-th power-lifting and excess-cardinality bridge
(`Erdos425.erdos_425.parts.ii.R1.H1`). -/

open Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1.H1 := by
  intro h2 r hr
  obtain ⟨K, N, hmain⟩ := h2 r hr
  set K' : ℕ := max K 1
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  set C : ℝ := (K' : ℝ) ^ (1 / (2 * (r : ℝ)))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hK'_pos _
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro A hA hdist
  by_cases hle : A.card ≤ Nat.primeCounting n
  · have h1 : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hle
    have hnn : 0 ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
      mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith
  · push_neg at hle
    have hnat : (A.card - Nat.primeCounting n) ^ (2 * r) ≤ K' * n ^ (r + 1) :=
      (hmain n hn A hA hdist).trans (Nat.mul_le_mul_right _ (le_max_left K 1))
    have hreal : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ (2 * r : ℕ) ≤
        (K' : ℝ) * (n : ℝ) ^ (r + 1 : ℕ) := by exact_mod_cast hnat
    have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : 0 ≤ 1 / (2 * (r : ℝ)))
    have hlhs : (((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ (2 * r : ℕ)) ^ (1 / (2 * (r : ℝ))) =
        ((A.card - Nat.primeCounting n : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hexp : ((2 * r : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_one]
    have hrhs : ((K' : ℝ) * (n : ℝ) ^ (r + 1 : ℕ)) ^ (1 / (2 * (r : ℝ))) =
        C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
      rw [Real.mul_rpow hK'_pos.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 2
      push_cast
      ring
    rw [hlhs, hrhs] at hrpow
    have hsub : ((A.card - Nat.primeCounting n : ℕ) : ℝ) =
        (A.card : ℝ) - (Nat.primeCounting n : ℝ) := Nat.cast_sub hle.le
    linarith
