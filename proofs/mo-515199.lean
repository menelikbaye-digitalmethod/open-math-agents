import OMAStatements.S_mo_515199
/-!
Dattier's irrationally bounded sums.
Original Lean proof by @Genbox.
A finite prefix dominates each nonnegative deficit sequence using
either a maximal term or two terms above half the supremum.
-/
open Finset
private theorem term_le_prefix (v : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (bound : ∀ i, v i ≤ 2) :
    ∃ K : ℕ, ∀ N j : ℕ, K ≤ N → v j ≤ ∑ i ∈ range N, v i := by
  have bdd : BddAbove (Set.range v) := ⟨2, by rintro _ ⟨i, rfl⟩; exact bound i⟩
  have sup (j : ℕ) : v j ≤ sSup (Set.range v) := le_csSup bdd ⟨j, rfl⟩
  by_cases hz : sSup (Set.range v) ≤ 0
  · exact ⟨0, fun _ j _ => ((sup j).trans hz).trans (sum_nonneg fun i _ => nonneg i)⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty v)
    (show sSup (Set.range v) / 2 < sSup (Set.range v) by linarith)
  by_cases h : ∀ b, v b ≤ v a
  · exact ⟨a+1, fun _ j hN => (h j).trans
      (single_le_sum (fun i _ => nonneg i) (mem_range.mpr (by omega)))⟩
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hab : a ≠ b := fun e => hb.ne (congrArg v e)
  refine ⟨max a b + 1, fun N j hN => ?_⟩
  have hsub : ({a,b} : Finset ℕ) ⊆ range N := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_range]; omega
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => nonneg i)
  rw [sum_pair hab] at hsum
  linarith [sup j]
theorem OMA.solution : type_of% @OMA.S_mo_515199.main := by
  intro u hu
  have minus_nonneg (k : ℕ) : 0 ≤ 1 - u (k+1) := by linarith [(abs_le.mp (hu (k+1))).2]
  have plus_nonneg (k : ℕ) : 0 ≤ 1 + u (k+1) := by linarith [(abs_le.mp (hu (k+1))).1]
  obtain ⟨a, ha⟩ := term_le_prefix (fun k => 1 - u (k+1)) minus_nonneg
    (fun k => by linarith [(abs_le.mp (hu (k+1))).1])
  obtain ⟨b, hb⟩ := term_le_prefix (fun k => 1 + u (k+1)) plus_nonneg
    (fun k => by linarith [(abs_le.mp (hu (k+1))).2])
  let K := max a b
  let t := (K : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨x, hxi, hx, hxt⟩ := exists_irrational_btwn
    (show (1 : ℝ) < 1 + 1/t by linarith [div_pos one_pos ht])
  refine ⟨x, hxi, ⟨hx.le, by linarith [(show 1/t ≤ 1 from (div_le_iff₀ ht).mpr (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) K]))]⟩, fun n => ?_⟩
  let N := 10^n
  have hcast : (10 : ℝ)^n = (N : ℝ) := by simp [N]
  rw [hcast]
  have hN : 0 < N := by simp [N]
  let j := ⌊x * (N : ℝ)⌋₊
  have hlow : (N : ℝ) ≤ x * (N : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) N) hx.le
  have hj : N ≤ j := Nat.le_floor hlow
  have same (h : ¬ K ≤ N) : j = N := by
    have hn : (N : ℝ) ≤ t := by
      dsimp [t]
      exact_mod_cast (show N ≤ K+1 by omega)
    have h₁ := (lt_div_iff₀ ht).mp (show x-1 < 1/t by linarith)
    have h₂ := (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hx.le)).trans_lt h₁
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlow, by linarith⟩
  have key (v : ℕ → ℝ) (nn : ∀ k, 0 ≤ v k) (c : ℕ) (hc : c ≤ K)
      (h : ∀ N j, c ≤ N → v j ≤ ∑ i ∈ range N, v i) : v (j-1) ≤ ∑ i ∈ range N, v i := by
    by_cases hk : K ≤ N
    · exact h N (j-1) (hc.trans hk)
    · rw [same hk]
      exact single_le_sum (fun k _ => nn k) (mem_range.mpr (by omega))
  have down := key _ minus_nonneg a (le_max_left _ _) ha
  have up := key _ plus_nonneg b (le_max_right _ _) hb
  simp only [Nat.sub_add_cancel (show 1 ≤ j by omega), sum_sub_distrib, sum_add_distrib,
    sum_const, nsmul_eq_mul, mul_one, card_range] at down up
  change |(∑ i ∈ range N, u (i+1)) - u j| ≤ (N : ℝ) - 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩
