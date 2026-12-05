import OMAStatements.S_mo_202896
import Mathlib

open OMA.S_mo_202896

theorem OMA.solution : type_of% @OMA.S_mo_202896.main := by
  intro a l k r μ ha hm hsum
  let N := (a : ℝ)^k
  let W : ℝ := (l+1-k : ℕ)
  let p := @occurrence a l k μ
  change (∑ w, (1 - (1-p w)^r)) ≤ N * (1 - (max 0 (1-W/N))^r)
  have hN : 0 < N := by dsimp [N]; positivity
  have h1 (w) : p w ≤ 1 := hsum ▸ Finset.sum_le_sum fun s _ => by split <;> simp [hm]
  have hmass : ∑ w, p w ≤ W := by
    simp only [p, occurrence]
    rw [Finset.sum_comm]
    calc
      _ = ∑ s, ((windows k s).card : ℝ) * μ s := by
        congr 1; ext s
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ s, W * μ s := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (by
        dsimp [W]
        exact_mod_cast (show (windows k s).card ≤ l+1-k by
          simpa [windows] using (Finset.card_image_le (s := Finset.univ)
            (f := fun (j : Fin (l+1-k)) (i : Fin k) =>
              s ⟨j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩)))) (hm s)
      _ = W := by rw [← Finset.mul_sum, hsum, mul_one]
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ : Fin k → Fin a => N⁻¹) (fun w => 1-p w)
    (fun _ _ => inv_nonneg.mpr hN.le)
    (by simp [N, ha.ne']) (fun w _ => sub_nonneg.mpr (h1 w)) r
  simp only [← Finset.mul_sum] at hj
  have hsum1 : (∑ w : Fin k → Fin a, (1 : ℝ)) = N  := by simp [N]
  have hz : 0 ≤ ∑ w, (1-p w) := Finset.sum_nonneg fun w _ => sub_nonneg.mpr (h1 w)
  have hbase : max 0 (1-W/N) ≤ N⁻¹ * ∑ w, (1-p w) := by
    apply max_le (mul_nonneg (inv_nonneg.mpr hN.le) hz)
    rw [Finset.sum_sub_distrib, hsum1, sub_le_iff_le_add]
    field_simp
    nlinarith
  have hpow := (pow_le_pow_left₀ (le_max_left _ _) hbase r).trans hj
  rw [Finset.sum_sub_distrib, hsum1]
  have he : (max 0 (1-W/N))^r * N ≤ ∑ w, (1-p w)^r :=
    (le_div_iff₀ hN).mp (by simpa [div_eq_inv_mul] using hpow)
  linarith
