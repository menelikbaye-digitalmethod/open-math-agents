import Mathlib

/-!
# Partial fractions with prescribed real parts

Source: https://mathoverflow.net/questions/178616/a-question-on-partial-fraction-decompositions

For Dunham's question, the first (2m) entries are conjugate pairs, with
the positive imaginary entry first. Every pair and every remaining real
entry has its own negative real part.

We use the updated formulation of the question. A constant numerator after
substituting the second set of parameters would give a common nonzero
real ratio between the reciprocal coefficients.
-/

namespace OMA.S_mo_178616

/-- The index of the real-part block containing entry i. -/
def realPartBlock (m i : ℕ) : ℕ :=
  if i < 2 * m then i / 2 else i - m

def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartBlock m i.val = realPartBlock m j.val) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    0 < (s i).im ∧ s j = star (s i))

/-- The reciprocal of the coefficient multiplying s i in the source's expansion. -/
noncomputable def inverseCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)

theorem main : ∀ p m : ℕ, 0 < p → 2 * m ≤ p →
    ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
    (∀ i, (s i).re = (t i).re) → s ≠ t →
    ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  sorry

end OMA.S_mo_178616
