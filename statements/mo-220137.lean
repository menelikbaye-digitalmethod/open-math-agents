import Mathlib

/-!
# Constructing an additive set function from on a non-additive one

Source: https://mathoverflow.net/questions/220137
Credit: @jaredwilder

The asker's conjecture: for `f` on the Borel subsets of `[0,1]` that is continuous (null sets get `0`),
monotone and non-trivial (`f [0,1] = 1`), an additive `g` with the None, Whole and Middle properties
exists only if `f` is an increasing monotone transformation of an additive function.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Borel subsets of `[0,1]` are measurable sets `A ⊆ Icc 0 1` of `ℝ`; Lebesgue measure is `volume`.
- Additive means finitely additive on disjoint such sets; `g` and the additive function are real valued.
- None, Whole and Middle are exactly the asker's three properties, Middle for `A ⊆ B ⊆ C`.
- An increasing monotone transformation is a strictly increasing `φ : ℝ → ℝ`, so `f A = φ (ν A)`.
-/

namespace OMA.S_mo_220137

open MeasureTheory Set

/-- `A` is a Borel subset of `[0,1]`. -/
def Adm (A : Set ℝ) : Prop := MeasurableSet A ∧ A ⊆ Icc 0 1

/-- `h` is finitely additive on Borel subsets of `[0,1]`. -/
def Additive (h : Set ℝ → ℝ) : Prop :=
  ∀ A B, Adm A → Adm B → Disjoint A B → h (A ∪ B) = h A + h B

theorem main :
    ∀ f : Set ℝ → ℝ,
      (∀ A, Adm A → volume A = 0 → f A = 0) →
      (∀ A B, Adm A → Adm B → A ⊆ B → f A ≤ f B) →
      f (Icc 0 1) = 1 →
      (∃ g : Set ℝ → ℝ, Additive g ∧
        (∀ A, Adm A → f A = 0 → g A = 0) ∧
        (∀ A, Adm A → f A = 1 → g A = 1) ∧
        (∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C → f (C \ B) = f (B \ A) →
          g B = (g C + g A) / 2)) →
      ∃ ν : Set ℝ → ℝ, Additive ν ∧ ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ A, Adm A → f A = φ (ν A) := by
  sorry

end OMA.S_mo_220137
