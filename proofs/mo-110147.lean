import OMAStatements.S_mo_110147

/-!
# mo-110147: `∑_{n ≥ 1} 1/((4n-1)(4n)(4n+1)) = (3/4) log 2 - 1/2`

Partial fractions give `1/((m-1)m(m+1)) = (1/(m-1) - 2/m + 1/(m+1))/2`, so the partial sums are
`S_N = (H_{4N+1} - H_{2N}/2 - 1 - H_N/2)/2` (an induction with `harmonic_succ`). Since
`H_n - log n → γ` (`Real.tendsto_harmonic_sub_log`) the `γ`'s cancel, leaving
`(log ((4N+1)/N) - (log 2)/2 - 1)/2 → ((3/2) log 2 - 1)/2`. The terms are positive, so the partial
sums determine the sum.
-/

-- Problem: MathOverflow 110147 (series for the deltoid of area bisectors)
-- Credit: @SulkBash

open Filter Topology Finset

namespace MO110147

noncomputable def f (n : ℕ) : ℝ :=
  1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1))

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  unfold f
  apply div_nonneg zero_le_one
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) < 4 * ((n : ℝ) + 1) - 1 := by linarith
  positivity

lemma H_succ (n : ℕ) : ((harmonic (n + 1) : ℚ) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  ring

lemma partial_sum (N : ℕ) :
    ∑ n ∈ range N, f n =
      ((harmonic (4 * N + 1) : ℝ) - (harmonic (2 * N) : ℝ) / 2 - 1 - (harmonic N : ℝ) / 2) / 2 := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h4 : ((harmonic (4 * (N + 1) + 1) : ℚ) : ℝ) = (harmonic (4 * N + 1) : ℝ) +
        1 / (4 * (N : ℝ) + 2) + 1 / (4 * (N : ℝ) + 3) + 1 / (4 * (N : ℝ) + 4) +
        1 / (4 * (N : ℝ) + 5) := by
      rw [show 4 * (N + 1) + 1 = 4 * N + 1 + 1 + 1 + 1 + 1 by ring, H_succ, H_succ, H_succ, H_succ]
      push_cast
      ring
    have h2 : ((harmonic (2 * (N + 1)) : ℚ) : ℝ) = (harmonic (2 * N) : ℝ) +
        1 / (2 * (N : ℝ) + 1) + 1 / (2 * (N : ℝ) + 2) := by
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, H_succ, H_succ]
      push_cast
      ring
    have h1 : ((harmonic (N + 1) : ℚ) : ℝ) = (harmonic N : ℝ) + 1 / ((N : ℝ) + 1) := H_succ N
    rw [h4, h2, h1]
    unfold f
    have h : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have a1 : (4 * (N : ℝ) + 2) ≠ 0 := by linarith
    have a2 : (4 * (N : ℝ) + 3) ≠ 0 := by linarith
    have a3 : (4 * (N : ℝ) + 4) ≠ 0 := by linarith
    have a4 : (4 * (N : ℝ) + 5) ≠ 0 := by linarith
    have a5 : (2 * (N : ℝ) + 1) ≠ 0 := by linarith
    have a6 : (2 * (N : ℝ) + 2) ≠ 0 := by linarith
    have a7 : ((N : ℝ) + 1) ≠ 0 := by linarith
    have a8 : (4 * ((N : ℝ) + 1) - 1) ≠ 0 := by linarith
    have a9 : (4 * ((N : ℝ) + 1)) ≠ 0 := by linarith
    have a10 : (4 * ((N : ℝ) + 1) + 1) ≠ 0 := by linarith
    field_simp
    ring

end MO110147

open MO110147 in
theorem OMA.solution : type_of% @OMA.S_mo_110147.main := by
  show HasSum f (3 / 4 * Real.log 2 - 1 / 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg f_nonneg]
  simp_rw [partial_sum]
  have hγ := Real.tendsto_harmonic_sub_log
  have hA : Tendsto (fun N : ℕ => (harmonic (4 * N + 1) : ℝ) - Real.log ((4 * N + 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    hγ.comp (tendsto_atTop_mono (fun N => by show N ≤ 4 * N + 1; omega) tendsto_id)
  have hB : Tendsto (fun N : ℕ => (harmonic (2 * N) : ℝ) - Real.log ((2 * N : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    hγ.comp (tendsto_atTop_mono (fun N => by show N ≤ 2 * N; omega) tendsto_id)
  have hD : Tendsto (fun N : ℕ => Real.log ((4 * (N : ℝ) + 1) / N)) atTop (𝓝 (Real.log 4)) := by
    have h1 : Tendsto (fun N : ℕ => (4 * (N : ℝ) + 1) / N) atTop (𝓝 4) := by
      have h2 : Tendsto (fun N : ℕ => (4 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (4 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      field_simp
    exact (Real.continuousAt_log (by norm_num)).tendsto.comp h1
  have hlim := ((((hA.sub (hB.div_const 2)).sub (hγ.div_const 2)).add
    (hD.sub (tendsto_const_nhds (x := Real.log 2 / 2)))).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  have hval : ((Real.eulerMascheroniConstant - Real.eulerMascheroniConstant / 2 -
      Real.eulerMascheroniConstant / 2 + (Real.log 4 - Real.log 2 / 2)) - 1) / 2 =
      3 / 4 * Real.log 2 - 1 / 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [this]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hlog : Real.log ((4 * (N : ℝ) + 1) / N) =
      Real.log ((4 * N + 1 : ℕ) : ℝ) - Real.log N := by
    rw [Real.log_div (by positivity) hN']
    push_cast
    ring
  have hlog2 : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) hN']
  rw [hlog, hlog2]
  ring
