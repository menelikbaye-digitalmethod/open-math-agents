import Mathlib

/-! In the update to MathOverflow question 59634 (ght, March 2011), the
questioner conjectures a specific lower bound for every partition. The
initial request for *some* lower bound is distinct. Indices are cyclic,
so the predecessor of the first index is the last index. A surjection
labels the blocks. Volume is Lebesgue measure in the chosen free
coordinate variables, as in the question's worked example, not the
induced Euclidean volume on the ambient solution subspace. -/
namespace OMA.S_mo_59634

open MeasureTheory

def balanced {n k : ℕ} [NeZero n] (b : Fin n → Fin k) (x : Fin n → ℝ) : Prop :=
  ∀ t, (∑ j : Fin n, if b j = t then x (j - 1) else 0) =
    ∑ j : Fin n, if b j = t then x j else 0

def freeCoordinates {n k d : ℕ} [NeZero n] (b : Fin n → Fin k)
    (c : Fin d → Fin n) : Prop :=
  Function.Injective c ∧ ∀ y : Fin d → ℝ, ∃! x : Fin n → ℝ,
    balanced b x ∧ (∀ i, x (c i) = y i)

def region {n k d : ℕ} [NeZero n] (b : Fin n → Fin k) (c : Fin d → Fin n) :
    Set (Fin d → ℝ) :=
  {y | ∃ x : Fin n → ℝ, x ∈ Set.Icc 0 1 ∧ balanced b x ∧ ∀ i, x (c i) = y i}

theorem main : ∀ (n k : ℕ) [NeZero n] [NeZero k] (b : Fin n → Fin k),
    Function.Surjective b → ∀ c : Fin (n + 1 - k) → Fin n, freeCoordinates b c →
      (6 * ((k : ℝ) - 1) / (Real.pi * n)) ^ (((k : ℝ) - 1) / 2) ≤
        volume.real (region b c) := by sorry

end OMA.S_mo_59634
