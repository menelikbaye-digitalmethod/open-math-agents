import OMAReductions.R_OeisA92243_conjecture5_R1

-- Reduction OeisA92243.conjecture5.R1.H2.R1 of step OeisA92243.conjecture5.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA92243_conjecture5_R1_H2_R1

open OeisA92243 (a)

/-- The `k` consecutive gap comparisons after index `i` are strict decreases. -/
private def DecreasingRun (i k : ℕ) : Prop :=
  2 ≤ i ∧ ∀ j : ℕ, j < k → OeisA92243.primeGap (i + j + 1) < OeisA92243.primeGap (i + j)

/-- Strictly decreasing runs exist for every finite length. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, DecreasingRun i k

/-- The scores at the starts of the first runs of each length have a common upper bound. -/
def H2 : Prop :=
  ∃ B : ℤ, ∀ i k : ℕ, DecreasingRun i k →
    (∀ j : ℕ, j < i → ¬ DecreasingRun j k) → a i ≤ B

private theorem score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i +
      ((OeisA92243.primeGap (i + 1) : ℤ) - (OeisA92243.primeGap i : ℤ)).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1)]
  simp

private theorem score_run {i k : ℕ} (h : DecreasingRun i k) :
    a (i + k) = a i - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprefix : DecreasingRun i k := ⟨h.1, fun j hj => h.2 j (by omega)⟩
      have hgap :
          (OeisA92243.primeGap (i + k + 1) : ℤ) < (OeisA92243.primeGap (i + k) : ℤ) := by
        exact_mod_cast h.2 k (Nat.lt_succ_self k)
      have hi : 2 ≤ i := h.1
      have hik : 2 ≤ i + k := by omega
      rw [show i + k.succ = i + k + 1 by omega, score_succ hik,
        Int.sign_eq_neg_one_of_neg (sub_neg.mpr hgap), ih hprefix]
      omega

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture5_R1.H2 := by
  classical
  intro hruns hbound M _
  obtain ⟨B, hB⟩ := hbound
  let k := M + B.natAbs + 1
  let i := Nat.find (hruns k)
  have hrun : DecreasingRun i k := Nat.find_spec (hruns k)
  have hfirst : ∀ j : ℕ, j < i → ¬ DecreasingRun j k :=
    fun j hj => Nat.find_min (hruns k) hj
  have hstart := hB i k hrun hfirst
  have hend := score_run hrun
  refine ⟨i + k, ?_, ?_⟩ <;> dsimp [k] at hend ⊢ <;> omega

end OMA.R_OeisA92243_conjecture5_R1_H2_R1
