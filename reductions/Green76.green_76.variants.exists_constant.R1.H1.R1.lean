import OMAReductions.R_Green76_green_76_variants_exists_constant_R1

-- Reduction Green76.green_76.variants.exists_constant.R1.H1.R1 of step Green76.green_76.variants.exists_constant.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Rational-Fraction Reduction of Ben Green's Open Problem 76 (`Green76`)

Eliminates the real ratio `c : ℝ` (`c < 1`) and cardinality casts from
`OMA.R_Green76_green_76_variants_exists_constant_R1.H1`, reducing `(#A' : ℝ) ≤ c * #A`
equivalently to the pure natural-number inequality `(m + 1) * #A' ≤ m * #A` for some `m : ℕ`.
-/

namespace OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1

open scoped Finset

def H1 : Prop :=
  (∃ m k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
    (m + 1) * #A' ≤ m * #A ∧ Green76.HitsRichRectangles k A A') →
  (∃ c : ℝ, c < 1 ∧ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
    (#A' : ℝ) ≤ c * #A ∧ Green76.HitsRichRectangles k A A')

def H2 : Prop :=
  ∃ m k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
    (m + 1) * #A' ≤ m * #A ∧ Green76.HitsRichRectangles k A A'

theorem main : H1 → H2 → OMA.R_Green76_green_76_variants_exists_constant_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1
