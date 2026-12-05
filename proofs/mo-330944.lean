import OMAStatements.S_mo_330944
import Mathlib

namespace OMA.P_mo_330944

open OMA.S_mo_330944 Finset

private theorem telescopeSum (g : ℕ → ℝ) (j : ℕ) :
    (∑ s ∈ range j, (g (s + 1) - g s)) = g j - g 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; ring

private theorem chain (g : ℕ → ℝ) {m i : ℕ} (hi : i < m) :
    (m : ℝ) * (g i) ^ 2 ≤ 2 * (∑ j ∈ range m, (g j) ^ 2) +
      8 * (m : ℝ) ^ 2 * ∑ s ∈ range (m - 1), (g (s + 1) - g s) ^ 2 := by
  let D := ∑ s ∈ range (m - 1), (g (s + 1) - g s) ^ 2
  have hp (j : ℕ) (hj : j < m) : (g j - g 0) ^ 2 ≤ (m : ℝ) * D := by
    rw [← telescopeSum g j]
    have hcs := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1 : ℝ)) (fun s => g (s + 1) - g s)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
    have hs : (∑ s ∈ range j, (g (s + 1) - g s) ^ 2) ≤ D :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    exact hcs.trans (mul_le_mul (by exact_mod_cast hj.le) hs (by positivity) (by positivity))
  have hpair (j : ℕ) (hj : j ∈ range m) : g i ^ 2 ≤ 2 * g j ^ 2 + 8 * (m : ℝ) * D := by
    have hi' := hp i hi
    have hj' := hp j (mem_range.mp hj)
    nlinarith only [hi', hj', sq_nonneg (g i - 2 * g j), sq_nonneg (g i + g j - 2 * g 0)]
  have hsum := sum_le_sum hpair
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  change (m : ℝ) * (g i) ^ 2 ≤ 2 * (∑ j ∈ range m, (g j) ^ 2) + 8 * (m : ℝ) ^ 2 * D
  nlinarith only [hsum]

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), i < n →
      |f i| ≤ C * Real.sqrt (discreteNormSq n f) := by
  refine ⟨10, by norm_num, ?_⟩
  intro n f i hi
  let r := i % 2
  let m := (n + 1 - r) / 2
  let j := i / 2
  let g := fun s : ℕ => f (2 * s + r)
  have hj : j < m := by dsimp [j, m, r]; omega
  have hg : g j = f i := by
    have he : 2 * (i / 2) + i % 2 = i := by omega
    simpa [g, j, r] using congrArg f he
  have h₀ : (∑ s ∈ range m, (g s) ^ 2) ≤ ∑ s ∈ range n, (f s) ^ 2 := by
    calc
      (∑ s ∈ range m, (g s) ^ 2) =
          ∑ s ∈ (range m).image (fun s => 2 * s + r), (f s) ^ 2 := by
        rw [sum_image (by intro a _ b _ hab; change 2 * a + r = 2 * b + r at hab; omega)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by
          intro a ha
          obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
          have hs' := mem_range.mp hs
          dsimp [m, r] at *
          exact mem_range.mpr (by omega))
        (fun _ _ _ => sq_nonneg _)
  have h₁ : (∑ s ∈ range (m - 1), (g (s + 1) - g s) ^ 2) ≤
      ∑ s ∈ range (n - 2), (f (s + 2) - f s) ^ 2 := by
    calc
      _ = ∑ s ∈ (range (m - 1)).image (fun s => 2 * s + r), (f (s + 2) - f s) ^ 2 := by
        rw [sum_image (by intro a _ b _ hab; change 2 * a + r = 2 * b + r at hab; omega)]
        apply sum_congr rfl
        intro s _
        have he : 2 * (s + 1) + r = 2 * s + r + 2 := by omega
        simp [g, he]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by
          intro a ha
          obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
          have hs' := mem_range.mp hs
          dsimp [m, r] at *
          exact mem_range.mpr (by omega))
        (fun _ _ _ => sq_nonneg _)
  let S := ∑ s ∈ range n, (f s) ^ 2
  let T := ∑ s ∈ range (n - 2), (f (s + 2) - f s) ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by dsimp [m, r]; omega)
  have hnm : (n : ℝ) ≤ 3 * m := by
    exact_mod_cast (show n ≤ 3 * m by dsimp [m, r, j] at hj ⊢; omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcalc := chain g hj
  rw [hg] at hcalc
  have hds := mul_le_mul (pow_le_pow_left₀ (by positivity) hmn 2) h₁ (by positivity) (by positivity)
  have hscaled : (n : ℝ) * (f i) ^ 2 ≤ 100 * (S + (n : ℝ) ^ 2 / 4 * T) := by
    have hstep := mul_le_mul_of_nonneg_right hnm (sq_nonneg (f i))
    have hT' : 0 ≤ (n : ℝ) ^ 2 * T := by positivity
    nlinarith only [hcalc, hstep, h₀, hds, hS, hT']
  have hbound : (f i) ^ 2 ≤ 100 * discreteNormSq n f := by
    unfold discreteNormSq
    calc
      _ ≤ (100 * (S + (n : ℝ) ^ 2 / 4 * T)) / n := (le_div_iff₀ hn).2 (by simpa [mul_comm] using hscaled)
      _ = _ := by dsimp [S, T]; ring
  have hnonneg : 0 ≤ discreteNormSq n f := by unfold discreteNormSq; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hnonneg]
  norm_num
  exact hbound

end OMA.P_mo_330944

theorem OMA.solution : type_of% @OMA.S_mo_330944.main := OMA.P_mo_330944.main
