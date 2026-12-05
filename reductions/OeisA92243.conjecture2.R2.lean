import FormalConjectures.OEIS.«92243»

-- Credit: @perturbedmuffin

/-!
Split comparisons at gap length 4. When both gaps are short, the
nonzero changes come from the reflected prime triplets with gaps
(2,4) and (4,2), apart from the initial gap 1. When both gaps exceed 4,
the comparison remains in the large-gap score. Comparisons across the
cut telescope to the difference of two indicators.
-/

namespace OMA.R_OeisA92243_conjecture2_R2

open OeisA92243 Finset

private def turn (a b : ℕ) : ℤ := ((b : ℤ) - a).sign

private def above (T a : ℕ) : ℤ := if T < a then 1 else 0

private def smallTurn (T a b : ℕ) : ℤ := if a ≤ T ∧ b ≤ T then turn a b else 0

private def largeTurn (T a b : ℕ) : ℤ := if T < a ∧ T < b then turn a b else 0

private theorem split_turn (T a b : ℕ) :
    turn a b = smallTurn T a b + largeTurn T a b + above T b - above T a := by
  by_cases ha : T < a <;> by_cases hb : T < b
  · simp [smallTurn, largeTurn, above, ha, hb, not_le.mpr ha]
  · have hab : (b : ℤ) - a < 0 := by omega
    simp [smallTurn, largeTurn, above, ha, hb, not_le.mpr ha, turn, Int.sign_eq_neg_one_of_neg hab]
  · have hab : 0 < (b : ℤ) - a := by omega
    simp [smallTurn, largeTurn, above, ha, hb, not_le.mpr hb, turn, Int.sign_eq_one_of_pos hab]
  · simp [smallTurn, largeTurn, above, ha, hb, le_of_not_gt ha, le_of_not_gt hb]

private noncomputable def shortScore (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 2 n, smallTurn 4 (OeisA92243.primeGap (k - 1)) (OeisA92243.primeGap k)

private noncomputable def largeScore (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 2 n, largeTurn 4 (OeisA92243.primeGap (k - 1)) (OeisA92243.primeGap k)

private theorem exact_split (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 2 n, turn (OeisA92243.primeGap (k - 1)) (OeisA92243.primeGap k)) =
      shortScore n + largeScore n + above 4 (OeisA92243.primeGap n) - above 4 (OeisA92243.primeGap 1) := by
  unfold shortScore largeScore
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · simp only [sum_Icc_succ_top (show 2 ≤ n + 1 by omega), Nat.add_sub_cancel]
      rw [ih hn', split_turn 4 (OeisA92243.primeGap n) (OeisA92243.primeGap (n + 1))]
      ring
    · have hz : n = 0 := by omega
      subst n
      simp

/-- Floor for the short-gap race, including the single initial contribution. -/
def H1 : Prop := ∃ B : ℤ, ∀ n : ℕ, B ≤ shortScore n

/-- Floor for the score from comparisons whose two gaps both exceed four. -/
def H2 : Prop := ∃ C : ℤ, ∀ n : ℕ, C ≤ largeScore n

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture2 := by
  intro hShort hLarge
  obtain ⟨B, hB⟩ := hShort
  obtain ⟨C, hC⟩ := hLarge
  refine ⟨min 0 (B + C - 1), fun n => ?_⟩
  by_cases hsmall : n ≤ 1
  · rw [a, if_pos hsmall]
    exact min_le_left _ _
  have hbig : 1 ≤ n := by omega
  have hs := exact_split n hbig
  have hm : a n = shortScore n + largeScore n + above 4 (OeisA92243.primeGap n) - above 4 (OeisA92243.primeGap 1) := by
    rw [a, if_neg hsmall]
    exact hs
  have hnonneg (j : ℕ) : 0 ≤ above 4 j := by
    unfold above
    split <;> norm_num
  have hone (j : ℕ) : above 4 j ≤ 1 := by
    unfold above
    split <;> norm_num
  have hfloor : B + C - 1 ≤ a n := by linarith [hB n, hC n, hnonneg (OeisA92243.primeGap n), hone (OeisA92243.primeGap 1)]
  exact (min_le_right _ _).trans hfloor

end OMA.R_OeisA92243_conjecture2_R2
