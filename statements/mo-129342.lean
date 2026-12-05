import Mathlib

/-!
# Pairing columns of a realified complex matrix

Source: https://mathoverflow.net/questions/129342.
The left and right copies are the real and imaginary coordinate columns.
-/
namespace OMA.S_mo_129342
open Matrix
abbrev V (n : ℕ) := Fin n ⊕ Fin n

def flip {n : ℕ} : V n → V n
  | .inl i => .inr i
  | .inr i => .inl i

def realify {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (V n) (V n) ℝ :=
  fromBlocks A (-B) B A

noncomputable def covariance {n : ℕ} (H : Matrix (V n) (V n) ℝ) (a : ℝ) :=
  1 - H.transpose * (H * H.transpose + a • 1)⁻¹ * H

def matching {n : ℕ} (m : V n → V n) := Function.Involutive m ∧ ∀ i, m i ≠ i

def paired {n : ℕ} (m : V n → V n) := ∀ i, m (flip i)=flip (m i)

def minor {n : ℕ} (C : Matrix (V n) (V n) ℝ) (i j : V n) :=
  C i i*C j j-C i j*C j i

/-- Each matched pair occurs twice, giving the square of the question's cost. -/
noncomputable def costSq {n : ℕ} (C : Matrix (V n) (V n) ℝ) (m : V n → V n) :=
  ∏ i, minor C i (m i)

theorem main :
    (∀ n (A B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n),
      covariance (realify A B) a (.inl i) (.inr i)=0) ∧
    (∃ A B : Matrix (Fin 6) (Fin 6) ℝ, let C := covariance (realify A B) 1
      (∀ i j, C i j=0 ↔ j=flip i) ∧
      (∀ i j, i ≠ j → 0 < minor C i j) ∧
      ∃ m, matching m ∧ (∀ m', matching m' → costSq C m ≤ costSq C m') ∧
        (∀ m', matching m' → paired m' → costSq C m < costSq C m')) := by
  sorry

end OMA.S_mo_129342
