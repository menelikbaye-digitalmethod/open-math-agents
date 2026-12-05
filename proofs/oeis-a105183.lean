import OMAStatements.S_oeis_a105183

open OMA.S_oeis_a105183 Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105183.main) := by
  rintro ⟨c, hlo, hhi, _, hlimit⟩
  have ha (n : ℕ) : 2 ^ 2 ^ n ≤ a n := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [pow_succ 2 n, pow_mul, pow_two]
        _ ≤ a n * a n := Nat.mul_le_mul ih ih
        _ ≤ a (n + 1) := by change _ ≤ 1 + a n * (a n + 1); nlinarith
  have hz : Tendsto (fun n => (a n : ℝ) - (scale c n - 1 / 2)) atTop (𝓝 0) := by
    simpa [truncation] using hlimit 0
  have he : ∀ᶠ n in atTop, (a n : ℝ) - (scale c n - 1 / 2) < 1 / 4 :=
    hz (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨n, hn⟩ := he.exists
  have h1 : (0 : ℝ) ≤ c := le_trans (by norm_num [decimalDigits]) hlo
  have h2 : c ≤ 2 := le_of_lt (lt_trans hhi (by norm_num [decimalDigits]))
  have hs : scale c n ≤ a n := (pow_le_pow_left₀ h1 h2 (2 ^ n)).trans (by exact_mod_cast ha n)
  linarith
