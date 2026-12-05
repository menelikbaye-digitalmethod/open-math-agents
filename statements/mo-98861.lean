import Mathlib

/-!
# Weak arithmetic progressions

Source: https://mathoverflow.net/questions/98861 (CC BY-SA 3.0).
Credit: @saphitv

We count the starts of monochromatic length-t segments in a finite prefix,
before a monochromatic weak arithmetic progression of length k has appeared.
Overlapping starts are counted separately. At t = 0 every positive starting
position in the prefix qualifies. A bound for this count also bounds any family
of disjoint occurrences.
-/

namespace OMA.S_mo_98861

/-- In a weak arithmetic progression, the positive gaps are either 1 or a
single common value d. -/
def HasMonoWAP (k N : ℕ) (color : ℕ → Bool) : Prop :=
  ∃ (x : Fin k → ℕ) (d : ℕ) (b : Bool),
    StrictMono x ∧ (∀ i, 1 ≤ x i ∧ x i ≤ N ∧ color (x i) = b) ∧
      ∀ i j : Fin k, j.val = i.val + 1 → x j - x i = 1 ∨ x j - x i = d

/-- Starting positions of length-t segments in the chosen color. -/
def starts (N t : ℕ) (color : ℕ → Bool) (b : Bool) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a =>
    ∀ i : Fin t, a + i.val ≤ N ∧ color (a + i.val) = b

theorem main : ∀ k t : ℕ, 1 ≤ k → t ≤ (k - 1) / 2 →
    ∃ B : ℕ, ∀ (N : ℕ) (color : ℕ → Bool) (b : Bool),
      ¬ HasMonoWAP k N color → (starts N t color b).card ≤ B := by
  sorry

end OMA.S_mo_98861
