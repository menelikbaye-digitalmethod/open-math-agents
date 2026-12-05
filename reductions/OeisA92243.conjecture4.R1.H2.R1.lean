import OMAReductions.R_OeisA92243_conjecture4_R1

-- Reduction OeisA92243.conjecture4.R1.H2.R1 of step OeisA92243.conjecture4.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA92243_conjecture4_R1_H2_R1

open OeisA92243 (a)

/-- Starting at index `i`, the next `k` gap comparisons are strict increases. -/
private def IncreasingRun (i k : ℕ) : Prop :=
  2 ≤ i ∧ ∀ j : ℕ, j < k → OeisA92243.primeGap (i + j) < OeisA92243.primeGap (i + j + 1)

/-- The scores at the starts of the first runs of each length have a common lower bound. -/
def H1 : Prop :=
  ∃ B : ℤ, ∀ i k : ℕ, IncreasingRun i k →
    (∀ j : ℕ, j < i → ¬ IncreasingRun j k) → B ≤ a i

/-- There are runs of strictly increasing prime gaps of every finite length. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, IncreasingRun i k

private theorem score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i +
      ((OeisA92243.primeGap (i + 1) : ℤ) - (OeisA92243.primeGap i : ℤ)).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega),
    if_neg (show ¬ i ≤ 1 by omega)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1)]
  simp

private theorem score_run {i k : ℕ} (h : IncreasingRun i k) :
    a (i + k) = a i + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp : IncreasingRun i k :=
        ⟨h.1, fun j hj => h.2 j (by omega)⟩
      have hgap : (OeisA92243.primeGap (i + k) : ℤ) < (OeisA92243.primeGap (i + k + 1) : ℤ) := by
        exact_mod_cast h.2 k (Nat.lt_succ_self k)
      have hi : 2 ≤ i := h.1
      have hik : 2 ≤ i + k := by omega
      rw [show i + k.succ = i + k + 1 by omega, score_succ hik,
        Int.sign_eq_one_of_pos (sub_pos.mpr hgap), ih hp]
      omega

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture4_R1.H2 := by
  classical
  intro h1 h2 M _
  obtain ⟨B, hB⟩ := h1
  let k := M + B.natAbs + 1
  let i := Nat.find (h2 k)
  have hi : IncreasingRun i k := Nat.find_spec (h2 k)
  have hfirst : ∀ j : ℕ, j < i → ¬ IncreasingRun j k :=
    fun j hj => Nat.find_min (h2 k) hj
  have hbase := hB i k hi hfirst
  have hscore := score_run hi
  refine ⟨i + k, ?_, ?_⟩ <;> dsimp [k] at hscore ⊢ <;> omega

end OMA.R_OeisA92243_conjecture4_R1_H2_R1
