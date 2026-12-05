import OMAReductions.R_Irrational_irrational_e_to_e_R1
import Mathlib

-- Step Irrational.irrational_e_to_e.R1.H1: hypothesis H1 of reduction Irrational.irrational_e_to_e.R1

/-!
Fourier's proof that `e` is irrational. If `e = p / q` with `q ≥ 1`, put `N = q + 1` and
`S = ∑_{m ≤ N} 1 / m!`. Then `N! (e - S)` is an integer, since `q ∣ N!` and `m! ∣ N!` for
`m ≤ N`. It is positive because the next term `1 / (N + 1)!` of the series is still below `e`,
and by `Real.exp_bound` it is at most `N! (N + 2) / ((N + 1)! (N + 1)) = (N + 2) / (N + 1) ^ 2 < 1`.
-/

theorem OMA.solution : OMA.R_Irrational_irrational_e_to_e_R1.H1 := by
  unfold OMA.R_Irrational_irrational_e_to_e_R1.H1
  rintro ⟨r, hr⟩
  have hq0 : 0 < r.den := r.den_pos
  have he : Real.exp 1 = (r.num : ℝ) / (r.den : ℝ) := by rw [← hr, Rat.cast_def]
  obtain ⟨N, hN⟩ : ∃ N, N = r.den + 1 := ⟨_, rfl⟩
  have hqN : r.den ∣ Nat.factorial N := Nat.dvd_factorial hq0 (by omega)
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := N + 1) (by omega)
  rw [abs_one, one_pow, one_mul] at hb
  have hlow := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (N + 1 + 1)
  rw [Finset.sum_range_succ] at hlow
  set S : ℝ := ∑ m ∈ Finset.range (N + 1), (1 : ℝ) ^ m / (Nat.factorial m : ℝ) with hS
  have hpos : 0 < Real.exp 1 - S := by
    have : (0 : ℝ) < 1 ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by positivity
    linarith
  have hup : Real.exp 1 - S ≤
      ((N + 1).succ : ℝ) / ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ)) :=
    (abs_le.mp hb).2
  have hNf : (0 : ℝ) < Nat.factorial N := by positivity
  have hfac : (Nat.factorial (N + 1) : ℝ) = ((N : ℝ) + 1) * Nat.factorial N := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hX : (Nat.factorial N : ℝ) * (Real.exp 1 - S) < 1 := by
    calc (Nat.factorial N : ℝ) * (Real.exp 1 - S)
        ≤ (Nat.factorial N : ℝ) *
          (((N + 1).succ : ℝ) / ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = ((N : ℝ) + 2) / (((N : ℝ) + 1) * ((N : ℝ) + 1)) := by
          rw [hfac]; push_cast; field_simp; ring
      _ < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
  set z : ℤ := ((Nat.factorial N / r.den : ℕ) : ℤ) * r.num -
    ((∑ m ∈ Finset.range (N + 1), Nat.factorial N / Nat.factorial m : ℕ) : ℤ) with hz
  have hzX : (z : ℝ) = (Nat.factorial N : ℝ) * (Real.exp 1 - S) := by
    have h1 : ((Nat.factorial N / r.den : ℕ) : ℝ) = (Nat.factorial N : ℝ) / r.den :=
      Nat.cast_div hqN (by positivity)
    have h2 : ∀ m ∈ Finset.range (N + 1), ((Nat.factorial N / Nat.factorial m : ℕ) : ℝ) =
        (Nat.factorial N : ℝ) * ((1 : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]
      ring
    rw [hz, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum,
      Finset.sum_congr rfl h2, ← Finset.mul_sum, h1, he]
    field_simp
    ring
  have hz0 : (0 : ℝ) < z := by rw [hzX]; positivity
  have hz1 : (z : ℝ) < 1 := by rw [hzX]; exact hX
  have a1 : 0 < z := by exact_mod_cast hz0
  have a2 : z < 1 := by exact_mod_cast hz1
  omega
