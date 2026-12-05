import OMAStatements.S_oeis_a236401
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a236401
open OMA.S_oeis_a236401 Finset Filter Matrix
noncomputable section

private def q (r : ℕ) : ℝ := ∑ j ∈ range (r + 3), (-1 : ℝ) ^ j / j.factorial

private lemma balance (r : ℕ) : ((r : ℝ) + 2) * q r = 1 + ∑ j ∈ range (r - 1), q j := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [q, sum_range_succ, Nat.factorial]
  | one => norm_num [q, sum_range_succ, Nat.factorial]
  | more r _ ih =>
    have ha : ((r : ℝ) + 4) * ((-1 : ℝ) ^ (r + 4) / (r + 4).factorial) = -((-1 : ℝ) ^ (r + 3) / (r + 3).factorial) := by
      rw [show r + 4 = (r + 3) + 1 by omega, pow_succ, Nat.factorial_succ]; push_cast
      have : (r : ℝ) + 3 + 1 ≠ 0 := by positivity
      field_simp; ring
    have he : ((r : ℝ) + 4) * (q (r + 2) - q (r + 1)) = q r - q (r + 1) := by
      simp only [q, show r + 2 + 3 = (r + 4) + 1 by omega, show r + 1 + 3 = (r + 3) + 1 by omega, sum_range_succ]
      ring_nf at ha ⊢; exact ha
    rw [show r + 2 - 1 = r + 1 by omega, sum_range_succ]
    simp only [Nat.add_sub_cancel] at ih; push_cast at ih ⊢; linear_combination he + ih

private def flag {k : ℕ} (i : Fin (k + 2)) : ℝ := if 0 < i.val ∧ i.val < k + 1 then 1 else 0
private def reduced (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  fun i j => ((original (k + 2) i j : ℤ) : ℝ) - flag i * ((original (k + 2) 0 j : ℤ) : ℝ)
private def weight {k : ℕ} (j : Fin (k + 2)) : ℝ :=
  if j.val < k then q j.val else if j.val = k then 4 else 1
private def column (k : ℕ) (i : Fin (k + 2)) : ℝ := ∑ j, weight j * reduced k i j

private lemma reduced_top (k : ℕ) (j : Fin (k + 2)) : reduced k 0 j = if j.val = k + 1 then 3 else 1 := by
  simp [reduced, flag, original, entry, show j.val + 1 = k + 2 ↔ j.val = k + 1 by omega]

private lemma reduced_bottom (k : ℕ) (j : Fin (k + 2)) :
    reduced k (Fin.last (k + 1)) j = if j.val = k + 1 then -4 else if j.val = k then 1 else 0 := by
  simp [reduced, flag, original, entry]

private lemma reduced_mid {k : ℕ} (i : Fin k) (j : Fin (k + 2)) :
    reduced k i.succ.castSucc j = if j.val = k + 1 then -1 else if j.val = i.val then
      (i.val : ℝ) + 2 else if j.val + 1 < i.val then -1 else 0 := by
  have hi := i.isLt
  simp [reduced, flag, original, entry, Fin.val_succ, show i.val + 1 < k + 1 by omega,
    show j.val + 2 < i.val + 1 ↔ j.val + 1 < i.val by omega]
  split_ifs <;> first | omega | ring

private lemma exact_value (k : ℕ) : (kurepa (k + 6) : ℝ) =
    (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * (6 + ((k : ℝ) + 3) * q (k + 1)) := by
  have hred_det : (reduced k).det = (kurepa (k + 6) : ℝ) := by
    let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun i j => (if j = i then 1 else 0) - (if j = 0 then flag i else 0)
    have hL : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · refine prod_eq_one fun i _ => ?_
        by_cases h : i = 0
        · subst i; simp [L, flag]
        · simp [L, h]
      · intro i j h
        have hij : j ≠ i := fun e => lt_irrefl _ (e ▸ h)
        have hj : j ≠ 0 := fun e => not_lt_of_ge (Fin.zero_le i) (e ▸ h)
        simp [L, hij, hj]
    have hmul : reduced k = L * (original (k + 2)).map (Int.castRingHom ℝ) := by
      ext i j; rw [Matrix.mul_apply]; simp [reduced, L, sub_mul, sum_sub_distrib, ite_mul]
    rw [hmul, Matrix.det_mul, hL, one_mul, kurepa, show k + 6 - 4 = k + 2 by omega]
    exact ((Int.castRingHom ℝ).map_det _).symm
  let E := (reduced k).updateCol (Fin.last (k + 1)) (column k)
  have hE_det : E.det = (kurepa (k + 6) : ℝ) := by
    dsimp [E]; unfold column
    rw [show (fun i => ∑ j, weight j * reduced k i j) = (fun i => ∑ j, weight j • reduced k i j) from rfl,
      Matrix.det_updateCol_sum]
    simpa [weight] using hred_det
  have hsplit : ∀ i : Fin (k + 2), column k i = (∑ j : Fin k, q j.val * reduced k i j.castSucc.castSucc) +
      4 * reduced k i (Fin.last k).castSucc + reduced k i (Fin.last (k + 1)) := fun i => by
    unfold column; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [weight, Fin.is_lt]
  have hcol_top : column k 0 = 6 + ((k : ℝ) + 3) * q (k + 1) := by
    rw [hsplit]; simp only [reduced_top, Fin.val_castSucc, Fin.val_last, show k ≠ k + 1 by omega, if_false, if_true, mul_one]
    have hs : (∑ j : Fin k, q j.val * (if j.val = k + 1 then (3 : ℝ) else 1)) = ∑ j ∈ range k, q j := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by simp [show j.val ≠ k + 1 by have := j.isLt; omega]
    have hb := balance (k + 1); simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hb
    rw [hs]; linarith
  have hcol_nz : ∀ i : Fin (k + 2), i ≠ 0 → column k i = 0 := fun i hi => by
    refine Fin.cases (by simp) (fun j _ => Fin.lastCases ?_ (fun a => ?_) j) i hi
    · rw [Fin.succ_last, hsplit]; simp only [reduced_bottom, Fin.val_castSucc, Fin.val_last]
      have h (j : Fin k) : j.val ≠ k ∧ j.val ≠ k + 1 := by have := j.isLt; omega
      simp [h, show k ≠ k + 1 by omega]
    · have ha := a.isLt; rw [Fin.succ_castSucc, hsplit]
      simp only [reduced_mid, Fin.val_castSucc, Fin.val_last, show k ≠ k + 1 by omega, show k ≠ a.val by omega,
        show ¬ k + 1 < a.val by omega, if_false, if_true, mul_zero, add_zero]
      have he : ∀ j : Fin k, q j.val * (if j.val = k + 1 then -1 else if j.val = a.val then (a.val : ℝ) + 2 else
          if j.val + 1 < a.val then -1 else 0) =
          (if j = a then q a.val * ((a.val : ℝ) + 2) else 0) - (if j.val + 1 < a.val then q j.val else 0) := fun j => by
        have hj := j.isLt
        by_cases hja : j = a
        · subst j; simp [show a.val ≠ k + 1 by omega]
        · simp [hja, show j.val ≠ a.val from fun e => hja (Fin.ext e), show j.val ≠ k + 1 by omega]; split_ifs <;> ring
      have htr : (∑ j : Fin k, if j.val + 1 < a.val then q j.val else 0) = ∑ j ∈ range (a.val - 1), q j := by
        rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 < a.val then q j else 0), ← sum_filter]
        congr 1; ext j; simp only [mem_filter, mem_range]; omega
      simp_rw [he]; rw [sum_sub_distrib, htr, sum_ite_eq']; simp only [mem_univ, if_true]
      linarith [balance a.val]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := E.submatrix Fin.succ Fin.castSucc
  have hM_ent : ∀ i j : Fin (k + 1), M i j = reduced k i.succ j.castSucc := fun _ j =>
    Matrix.updateCol_ne (Fin.castSucc_ne_last j)
  have hM_low : M.IsLowerTriangular := fun i j h => by
    rw [hM_ent]; have hj := j.isLt
    refine Fin.lastCases (fun ha => by change k < j.val at ha; omega) (fun a ha => ?_) i h
    change a.val < j.val at ha; rw [Fin.succ_castSucc, reduced_mid]
    simp [show j.val ≠ k + 1 by omega, show j.val ≠ a.val by omega, show ¬ j.val + 1 < a.val by omega]
  have hM_det : M.det = ((k + 1).factorial : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M hM_low, Fin.prod_univ_castSucc]
    have ha (j : Fin k) : M j.castSucc j.castSucc = (j.val : ℝ) + 2 := by
      rw [hM_ent, Fin.succ_castSucc, reduced_mid]; simp [show j.val ≠ k + 1 by have := j.isLt; omega]
    have hb : M (Fin.last k) (Fin.last k) = 1 := by
      rw [hM_ent]; change reduced k (Fin.last (k + 1)) (Fin.last k).castSucc = 1; simp [reduced_bottom]
    have hps : ∀ m : ℕ, (∏ j : Fin m, ((j.val : ℝ) + 2)) = ((m + 1).factorial : ℝ) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Fin.prod_univ_castSucc, Nat.factorial_succ (m + 1)]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_mul, Nat.cast_succ]; ring
    simp only [ha, hb, mul_one, hps]
  rw [← hE_det, Matrix.det_succ_column _ (Fin.last (k + 1)), sum_eq_single (0 : Fin (k + 2))]
  · simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_last]
    have : E.submatrix (0 : Fin (k + 2)).succAbove Fin.castSucc = M := rfl
    rw [this, hM_det]; dsimp [E]; rw [Matrix.updateCol_self, hcol_top]; ring
  · intro i _ hi; simp [E, Matrix.updateCol_self, hcol_nz i hi]
  · simp

theorem main_proof : type_of% @OMA.S_oeis_a236401.main := by
  have hsmall : ∀ (a : ℝ) (b : ℕ), Tendsto (fun k : ℕ => a / ((k : ℝ) + b)) atTop (nhds 0) := fun a b => by
    simpa only [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat b)
  let rat (a b k : ℕ) : ℝ := ((k : ℝ) + a) / ((k : ℝ) + b)
  have hrat : ∀ a b : ℕ, 0 < b → Tendsto (rat a b) atTop (nhds 1) := fun a b hb => by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add (hsmall ((a : ℝ) - b) b)
    simp only [add_zero] at h
    exact h.congr fun k => by
      dsimp [rat]
      have hp : (k : ℝ) + b ≠ 0 := by positivity
      field_simp [hp]; ring
  have hq : Tendsto (fun k => q (k + 1)) atTop (nhds (Real.exp (-1))) := by
    have h : HasSum (fun j : ℕ => (-1 : ℝ) ^ j / j.factorial) (Real.exp (-1)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; exact (NormedSpace.expSeries_div_summable (-1 : ℝ)).hasSum
    exact (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)).comp (tendsto_add_atTop_nat 1)
  apply (tendsto_add_atTop_iff_nat 6).mp
  have hnorm : ∀ k : ℕ, (kurepa (k + 6) : ℝ) / equivalent (k + 6) =
      rat 6 2 k * rat 6 3 k * rat 6 4 k * rat 6 5 k * (6 / ((k : ℝ) + 6) + rat 3 6 k * q (k + 1)) / Real.exp (-1) := fun k => by
    rw [exact_value]; unfold equivalent; dsimp [rat]
    have hf : ((k + 6).factorial : ℝ) = ((k + 1).factorial : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6) := by
      simp only [Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3),
        Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_succ]; ring
    rw [hf, pow_add (-1 : ℝ) k 6, pow_succ]; push_cast
    have : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have := Real.exp_ne_zero (-1)
    field_simp
  simp_rw [hnorm]
  have h1 := (((hrat 6 2 (by decide)).mul (hrat 6 3 (by decide))).mul (hrat 6 4 (by decide))).mul (hrat 6 5 (by decide))
  have h2 := (hsmall 6 6).add ((hrat 3 6 (by decide)).mul hq)
  simpa [Function.comp_def, Real.exp_ne_zero] using (h1.mul h2).div_const (Real.exp (-1))

end
end OMA.P_oeis_a236401

theorem OMA.solution : type_of% @OMA.S_oeis_a236401.main := OMA.P_oeis_a236401.main_proof
