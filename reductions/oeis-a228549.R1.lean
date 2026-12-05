import OMAStatements.S_oeis_a228549

-- Reduction oeis-a228549.R1 of A228549: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as i + j is squarefree or not.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a228549_R1

open Filter
open OMA.S_oeis_a228549

open scoped BigOperators

/-- Each Hankel matrix has a nonsingular reduction over some prime field. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, q.Prime ∧ (a n : ZMod q) ≠ 0

/-- For any fixed threshold, at least half of the log pivot increments
in a sufficiently long prefix exceed that threshold. -/
def H2 : Prop := by
  classical
  exact ∀ B : ℝ, ∀ᶠ n : ℕ in atTop,
    n ≤ 2 * ((Finset.range n).filter fun k =>
      B ≤ Real.log |(a (k + 1) : ℝ)| - Real.log |(a k : ℝ)|).card

/-- Negative log pivot increments have at most linear cumulative magnitude. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    -(C * (n : ℝ)) ≤ ∑ k ∈ Finset.range n,
      min 0 (Real.log |(a (k + 1) : ℝ)| - Real.log |(a k : ℝ)|)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228549.main := by
  classical
  intro hMod hLarge hLoss
  have hNonzero : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
    intro n hn h0
    obtain ⟨q, _, hq⟩ := hMod n hn
    exact hq (by simp only [h0, Int.cast_zero])
  refine ⟨hNonzero, ?_⟩
  let L (n : ℕ) := Real.log |(a n : ℝ)|
  let d (k : ℕ) := L (k + 1) - L k
  have ha0 : a 0 = 1 := Matrix.det_isEmpty
  have hL0 : L 0 = 0 := by simp [L, ha0]
  have hTelescoping (n : ℕ) : ∑ k ∈ Finset.range n, d k = L n := by
    simpa only [d, hL0, sub_zero] using Finset.sum_range_sub L n
  obtain ⟨C, hC, hLoss⟩ := hLoss
  have hLog : Tendsto (fun n : ℕ => L n / (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    let scale := max b 0 + C + 1
    let B := 2 * scale
    have hscale : 0 ≤ scale := by dsimp [scale]; positivity
    filter_upwards [hLarge B, hLoss, eventually_ge_atTop (1 : ℕ)] with n hnLarge hnLoss hn
    let s := (Finset.range n).filter fun k => B ≤ d k
    have hCardNat : n ≤ 2 * s.card := hnLarge
    have hCard : (n : ℝ) ≤ 2 * (s.card : ℝ) := by
      exact_mod_cast hCardNat
    have hLower : B * (s.card : ℝ) ≤ ∑ k ∈ Finset.range n, max 0 (d k) := calc
      B * (s.card : ℝ) = ∑ _ ∈ s, B := by simp [mul_comm]
      _ ≤ ∑ k ∈ s, max 0 (d k) := by
        apply Finset.sum_le_sum
        intro k hk
        exact (Finset.mem_filter.mp hk).2.trans (le_max_right _ _)
      _ ≤ ∑ k ∈ Finset.range n, max 0 (d k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro k _ _
          exact le_max_left _ _)
    have hSplit :
        L n = (∑ k ∈ Finset.range n, min 0 (d k)) +
          ∑ k ∈ Finset.range n, max 0 (d k) := by
      rw [← hTelescoping n, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simpa only [zero_add] using (min_add_max (0 : ℝ) (d k)).symm
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb := mul_le_mul_of_nonneg_right (le_max_left b 0) hnpos.le
    have hMul := mul_le_mul_of_nonneg_left hCard hscale
    change -(C * (n : ℝ)) ≤ ∑ k ∈ Finset.range n, min 0 (d k) at hnLoss
    apply (le_div_iff₀ hnpos).2
    dsimp only [B, scale] at hLower hMul
    nlinarith
  refine (Real.tendsto_exp_atTop.comp hLog).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hPos : (0 : ℝ) < |(a n : ℝ)| := abs_pos.mpr (by exact_mod_cast hNonzero n hn)
  simp only [Function.comp_apply, Real.rpow_def_of_pos hPos, L, div_eq_mul_inv, one_mul]

end OMA.R_oeis_a228549_R1
