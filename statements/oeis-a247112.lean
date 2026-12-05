import Mathlib

namespace OMA.S_oeis_a247112

/-- The open block between consecutive integer b-th powers, summed with exponent a/b. -/
noncomputable def block (a b n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioo (n^b) ((n+1)^b), (j:ℝ)^((a:ℝ)/(b:ℝ))

/-- Along any residue class, all three rounded sequences are eventually rational polynomials,
and the ordinary fractional part has a rational limit, allowing the one-sided limit 1. -/
def residueLaw (a b : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ r : Fin D, ∃ F C R : Polynomial ℚ, ∃ u : ℚ,
    0 ≤ u ∧ u ≤ 1 ∧
    (∀ᶠ t : ℕ in Filter.atTop, let n := D*t+r.val
      (⌊block a b n⌋ : ℚ)=F.eval (n:ℚ) ∧ (⌈block a b n⌉ : ℚ)=C.eval (n:ℚ) ∧
      (⌊block a b n+1/2⌋ : ℚ)=R.eval (n:ℚ)) ∧
    Filter.Tendsto (fun t : ℕ => Int.fract (block a b (D*t+r.val))) Filter.atTop (nhds (u:ℝ)) ∧
    ((∀ᶠ t : ℕ in Filter.atTop, (u:ℝ) < Int.fract (block a b (D*t+r.val))) ∨
     (∀ᶠ t : ℕ in Filter.atTop, Int.fract (block a b (D*t+r.val)) < (u:ℝ)))

/-- A monic homogeneous recurrence supported at multiples of D. -/
def integerRecurrence (f : ℕ → ℤ) : Prop := ∃ D k : ℕ, 0 < D ∧ 0 < k ∧
  ∀ᶠ n : ℕ in Filter.atTop,
    ∑ j ∈ Finset.range (k+1), (-1:ℤ)^(k-j)*(k.choose j:ℤ)*f (n+D*j)=0

def Statement : Prop := ∀ a b : ℕ, 0 < a → 0 < b → ¬b ∣ a → residueLaw a b ∧
  integerRecurrence (fun n => ⌊block a b n⌋) ∧ integerRecurrence (fun n => ⌈block a b n⌉) ∧
  integerRecurrence (fun n => ⌊block a b n+1/2⌋)

theorem main : Statement := by sorry

end OMA.S_oeis_a247112
