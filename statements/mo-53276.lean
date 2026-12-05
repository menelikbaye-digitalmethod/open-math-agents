import Mathlib

/-!
# entropy preserving finitary factor maps of Bernoulli schemes

Source: https://mathoverflow.net/questions/53276
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- X = {0,1}^ℤ is ℤ → Bool, with false standing for 0 and true for 1.
- The measure (p,1-p)^ℤ is the product measure Measure.infinitePi of the coin measure giving mass p to 0 (false) and 1-p to 1 (true); 0 ≤ p ≤ 1 and p ≠ 1/2.
- x* flips every coordinate: (flip x) i = !(x i).
- A factor map ψ : (X,μ) → (X,μ) is measurable, commutes with the left shift (shift x) i = x (i+1), and preserves μ (map ψ μ = μ), as the asker confirms in the comments.
- Finitary: for μ-a.e. x there are integers m ≤ n such that for μ-a.e. x' agreeing with x on [m,n], the zero coordinates of ψ x' and ψ x agree.
- The asked property is ψ x = ψ (flip x) for μ-a.e. x; the question asks whether such ψ exists, stated as an existence claim.
-/

namespace OMA.S_mo_53276

open MeasureTheory

/-- The coin measure: mass `p` on `0 = false`, mass `1 - p` on `1 = true`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true

/-- The Bernoulli scheme `(p, 1 - p)^ℤ`. -/
noncomputable def bern (p : ℝ) : Measure (ℤ → Bool) := Measure.infinitePi fun _ => coin p

/-- The left shift. -/
def shift (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + 1)

/-- The map `x ↦ x*` flipping every coordinate. -/
def flip (x : ℤ → Bool) : ℤ → Bool := fun i => !(x i)

/-- The exact claim of the source, same quantifiers, ranges and conventions. -/
theorem main : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≠ 1/2 →
    ∃ ψ : (ℤ → Bool) → (ℤ → Bool), Measurable ψ ∧ (∀ x, ψ (shift x) = shift (ψ x)) ∧
      Measure.map ψ (bern p) = bern p ∧
      (∀ᵐ x ∂bern p, ∃ m n : ℤ, m ≤ n ∧
        ∀ᵐ x' ∂bern p, (∀ i, m ≤ i → i ≤ n → x' i = x i) → ψ x' 0 = ψ x 0) ∧
      ∀ᵐ x ∂bern p, ψ x = ψ (flip x) := by
  sorry

end OMA.S_mo_53276
