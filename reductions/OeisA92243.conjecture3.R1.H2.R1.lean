import OMAReductions.R_OeisA92243_conjecture3_R1

-- Reduction OeisA92243.conjecture3.R1.H2.R1 of step OeisA92243.conjecture3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA92243_conjecture3_R1_H2_R1

open OeisA92243

/-- The score returns to or below some fixed nonnegative level arbitrarily late. -/
def H1 : Prop :=
  ∃ L : ℤ, 0 ≤ L ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n ≤ L

/-- At each nonnegative level, completed excursions strictly above it have bounded peaks. -/
def H2 : Prop :=
  ∀ L : ℤ, 0 ≤ L → ∃ C : ℤ, ∀ i j k : ℕ,
    i < j → j < k → a i = L → a k = L →
    (∀ m : ℕ, i < m → m < k → L < a m) → a j ≤ C

private theorem score_step (n : ℕ) :
    a (n + 1) ≤ a n + 1 ∧ a n ≤ a (n + 1) + 1 := by
  by_cases hn : 2 ≤ n
  · let z : ℤ := (OeisA92243.primeGap (n + 1) : ℤ) - (OeisA92243.primeGap n : ℤ)
    have hsum : a (n + 1) = a n + z.sign := by
      simp only [a, if_neg (show ¬ n + 1 ≤ 1 by omega),
        if_neg (show ¬ n ≤ 1 by omega)]
      simpa only [z, Nat.add_sub_cancel] using
        (Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)
          (fun k => ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign))
    have hsign (x : ℤ) : -1 ≤ x.sign ∧ x.sign ≤ 1 := by
      cases x with
      | ofNat m => cases m <;> simp [Int.sign]
      | negSucc m => simp [Int.sign]
    obtain ⟨hlo, hhi⟩ := hsign z
    omega
  · interval_cases n <;> norm_num [a_0, a_1, a_2]

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture3_R1.H2 := by
  classical
  intro hreturns hexcursions
  obtain ⟨L, hL, hreturn⟩ := hreturns
  obtain ⟨C, hC⟩ := hexcursions L hL
  refine ⟨max L C, ?_⟩
  intro n _
  by_cases hn : a n ≤ L
  · exact hn.trans (le_max_left _ _)
  · have hstart : a 0 ≤ L := by simpa only [a_0] using hL
    let i := Nat.findGreatest (fun m => a m ≤ L) n
    have hin : i ≤ n := Nat.findGreatest_le (P := fun m => a m ≤ L) n
    have hi : a i ≤ L :=
      Nat.findGreatest_spec (P := fun m => a m ≤ L) (Nat.zero_le n) hstart
    have hin' : i < n := by
      apply lt_of_le_of_ne hin
      intro heq
      exact hn (heq ▸ hi)
    have hleft (m : ℕ) (him : i < m) (hmn : m ≤ n) : L < a m := by
      apply lt_of_not_ge
      intro hm
      exact (not_le_of_gt him) (Nat.le_findGreatest (P := fun r => a r ≤ L) hmn hm)
    have hentry : a i = L := by
      have h := hleft (i + 1) (by omega) (by omega)
      have hs := (score_step i).1
      omega
    have hfound : ∃ m : ℕ, n ≤ m ∧ a m ≤ L := hreturn n
    let k := Nat.find hfound
    have hk : n ≤ k ∧ a k ≤ L := Nat.find_spec hfound
    have hnk : n < k := by
      apply lt_of_le_of_ne hk.1
      intro heq
      exact hn (heq.symm ▸ hk.2)
    have hright (m : ℕ) (hnm : n ≤ m) (hmk : m < k) : L < a m := by
      apply lt_of_not_ge
      intro hm
      exact Nat.find_min hfound hmk ⟨hnm, hm⟩
    have hexit : a k = L := by
      have h := hright (k - 1) (by omega) (by omega)
      have hs := (score_step (k - 1)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hs
      omega
    have hpeak := hC i n k hin' hnk hentry hexit (by
      intro m him hmk
      by_cases hmn : m ≤ n
      · exact hleft m him hmn
      · exact hright m (by omega) hmk)
    exact hpeak.trans (le_max_right _ _)

end OMA.R_OeisA92243_conjecture3_R1_H2_R1
