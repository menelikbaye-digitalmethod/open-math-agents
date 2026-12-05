import OMAStatements.S_oeis_a002391

-- Mats Granvik, OEIS A002391; statement @luciusacarr.
-- First formalization @SSmurf (#41944); statement still under review.
-- Direct integral comparison of a harmonic tail, without Euler's constant.
-- Finite recurrence for the harmonic difference follows the incumbent
-- e19a24b6dcbc97128957514e5b559082ab4d3e66.
open Finset Filter Real OMA.S_oeis_a002391
open scoped Topology

private theorem hid (n : ℕ) : ∑ k ∈ Icc 1 n, (T 3 k:ℝ)/k=∑ i ∈ Ico (n/3) n, ((i:ℝ)+1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    by_cases h : 3 ∣ n+1
    · rw [show (n+1)/3=n/3+1 by omega,sum_Ico_succ_top (by omega),sum_eq_sum_Ico_succ_bot (show n/3<n by omega)]
      simp [T,h]
      have e : (n:ℝ)+1=3*((n/3:ℕ):ℝ)+3 := by
        exact_mod_cast (show n+1=3*(n/3)+3 by omega)
      rw [e]
      field_simp
      ring
    · rw [show (n+1)/3=n/3 by omega,sum_Ico_succ_top (by omega)]
      simp [T,h,one_div]

private theorem bd (q n : ℕ) (hq : 0<q) (h : q≤n) :
    log ((n:ℝ)/q)-(q:ℝ)⁻¹ ≤ ∑ i ∈ Ico q n, ((i:ℝ)+1)⁻¹ ∧
    (∑ i ∈ Ico q n, ((i:ℝ)+1)⁻¹) ≤ log ((n:ℝ)/q) := by
  have hp : 0<(q:ℝ) := by exact_mod_cast hq
  have hm := inv_antitoneOn_Icc_right (b:=(n:ℝ)) hp
  have a := hm.integral_le_sum_Ico h
  have b := hm.sum_le_integral_Ico h
  rw [integral_inv_of_pos hp (by exact_mod_cast hq.trans_le h)] at a b
  have e := sum_Ico_succ_top h (fun i : ℕ => (i:ℝ)⁻¹)
  rw [sum_eq_sum_Ico_succ_bot (show q<n+1 by omega),← sum_Ico_add' (fun i : ℕ => (i:ℝ)⁻¹) q n (c:=1)] at e
  push_cast at e
  exact ⟨by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n)],by simpa only [Nat.cast_succ] using b⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a002391.main := by
  have qr : Tendsto (fun n : ℕ => ((n/3:ℕ):ℝ)/n) atTop (𝓝 (3:ℝ)⁻¹) := by
    simpa [Function.comp_def,inv_mul_eq_div,Nat.floor_div_ofNat,Nat.floor_natCast] using (tendsto_nat_floor_mul_div_atTop (a:=(3:ℝ)⁻¹) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have L : Tendsto (fun n : ℕ => log ((n:ℝ)/((n/3:ℕ):ℝ))) atTop (𝓝 (log 3)) := by
    simpa [inv_div] using (qr.inv₀ (by norm_num)).log (by norm_num)
  have E := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (Nat.tendsto_div_const_atTop (by decide : 3≠0))
  simp_rw [hid]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using L.sub E) L ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 3] with n hn <;>
    have h := bd (n/3) n (by omega) (by omega) <;>
    first | exact h.1 | exact h.2
