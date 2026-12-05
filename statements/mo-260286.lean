import Mathlib

/-!
# Game theory of writing multiple choice tests

Source: https://mathoverflow.net/questions/260286/game-theory-of-writing-multiple-choice-tests
Credit: @GlobalARB

A true answer is uniform on binary words of length n. The instructor offers a truthful
unordered list of a alternatives. The student's n independently computed bits each match
the truth with probability p, as clarified by Speyer in comment 642503.
A joint distribution of truth and list represents a mixed instructor strategy: given
each possible truth, a corresponding list can be sampled before the exam, independently
across the finitely many possible truths.

The student chooses an answer of maximum posterior weight. On a positive-probability
observation such an answer belongs to the offered list. The source leaves posterior ties
unspecified. The stated infimum applies to each rule for selecting among these maximizers.
-/

namespace OMA.S_mo_260286
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Binary strings, with the next bit represented by the injection into a sum. -/
abbrev Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Sum (Word n) (Word n)

instance wordFinite : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    letI := wordFinite n
    exact inferInstanceAs (Fintype (Sum (Word n) (Word n)))

def zero : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => Sum.inl (zero n)

def channel (p : ℝ) : (n : ℕ) → Word n → Word n → ℝ
  | 0, _, _ => 1
  | n+1, .inl x, .inl y | n+1, .inr x, .inr y => p * channel p n x y
  | n+1, .inr x, .inl y | n+1, .inl x, .inr y => (1-p) * channel p n x y

abbrev MenuWeight (n : ℕ) := Finset (Word n) → Word n → ℝ
abbrev Decoder (n : ℕ) := Finset (Word n) → Word n → Word n

/-- Joint law of the actual displayed unordered menu and the uniform true answer. -/
structure IsMenuLaw {n : ℕ} (a : ℕ) (w : MenuWeight n) : Prop where
  nonneg : ∀ C t, 0 ≤ w C t
  support : ∀ C t, t ∉ C → w C t = 0
  size : ∀ C, C.card ≠ a → ∀ t, w C t = 0
  uniform : ∀ t, ∑ C, w C t = (Fintype.card (Word n) : ℝ)⁻¹

def MenuMAP {n : ℕ} (p : ℝ) (w : MenuWeight n) (g : Decoder n) : Prop :=
  ∀ C s t, w C t * channel p n t s ≤ w C (g C s) * channel p n (g C s) s

def menuMass {n} (p : ℝ) (H : Finset (Word n)) : ℝ := ∑ t ∈ H, channel p n (zero n) t

def Heaviest {n} (p : ℝ) (H : Finset (Word n)) : Prop :=
  ∀ B : Finset (Word n), B.card = H.card → menuMass p B ≤ menuMass p H

/-- Joint probability that exactly one of the independently computed answer and the
submitted multiple-choice answer agrees with the truth. -/
def gradingError {n} (p : ℝ) (w : MenuWeight n) (g : Decoder n) : ℝ :=
  ∑ C, ∑ s, ∑ t, if (s = t ∧ g C s ≠ t) ∨ (s ≠ t ∧ g C s = t)
    then w C t * channel p n t s else 0

/-- The denominator is the sum of the a largest masses of the independent biased
cube. They can be read in order of increasing Hamming weight, splitting a tied
layer when necessary. -/
theorem main :
    ∀ (n a : ℕ) (p : ℝ), 1 ≤ a → a ≤ 2^n → 1/2 < p → p ≤ 1 →
      ∃ H : Finset (Word n), H.card = a ∧ Heaviest p H ∧
        ∀ R : MenuWeight n → Decoder n,
          (∀ w, IsMenuLaw a w → MenuMAP p w (R w)) →
          IsGLB {x : ℝ | ∃ w : MenuWeight n, IsMenuLaw a w ∧ x = gradingError p w (R w)}
            (p^n / menuMass p H - p^n) := by
  sorry

end
end OMA.S_mo_260286
