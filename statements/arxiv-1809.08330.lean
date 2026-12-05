import Mathlib

/-!
# Benjamini–Hochberg rejection after setting one p-value to zero

Alexandra Carpentier, Sylvain Delattre, Étienne Roquain, and Nicolas Verzelen,
*Estimating minimum effect with outlier selection*, Lemma C.1.
https://arxiv.org/abs/1809.08330

The three events in Lemma C.1 agree pointwise for each realized p-value vector.
The step-up rule uses counts at each threshold, equivalently the ranks in the
sorted p-value vector, with the sample size fixed when one p-value is set to zero.
-/

namespace OMA.S_arxiv_1809_08330

open scoped Classical

noncomputable def threshold (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  α * k / n

noncomputable def below {n : ℕ} (p : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => p j ≤ t

noncomputable def eligible {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k ≤ (below p (threshold n α k)).card

noncomputable def rejectionCount {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : ℕ :=
  (eligible p α).max' ⟨0, by simp [eligible]⟩

theorem main :
    ∀ {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
      (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (i : Fin n),
      let r := rejectionCount p α
      let rZero := rejectionCount (Function.update p i 0) α
      (p i ≤ threshold n α r ↔ p i ≤ threshold n α rZero) ∧
      (p i ≤ threshold n α rZero ↔ rZero = r) := by
  sorry

end OMA.S_arxiv_1809_08330
