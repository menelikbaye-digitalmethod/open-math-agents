import Mathlib

/-!
# Exact design condition for preserving Jacobian bounds in least squares

Source: https://mathoverflow.net/questions/430803
Credit: @thomasharvey94

An intercept is the first (none) column in the augmented design. We assume that
the augmented Gram matrix is nonsingular. Examine each slope and each response
component separately. Point k carries the one-norm, so its distance is the sum
of the coordinate distances. The derivative bounds are centered at c and have
half-width r. The right-hand side is a finite linear-program feasibility test
depending only on the observed coordinates and the two tolerances.
-/

open scoped NNReal
namespace OMA.S_mo_430803



abbrev Point (k : ℕ) := PiLp 1 (fun _ : Fin k => ℝ)

noncomputable def axis {k : ℕ} (j : Fin k) : Point k := PiLp.single 1 j 1

noncomputable def partialAt {k : ℕ} (f : Point k → ℝ) (x : Point k) (j : Fin k) :=
  (fderiv ℝ f x) (axis j)

noncomputable def trend {k : ℕ} : Point k →L[ℝ] ℝ :=
  ∑ j, PiLp.proj 1 (fun _ : Fin k => ℝ) j


def augmented {n k : ℕ} (X : Fin n → Point k) : Matrix (Fin n) (Option (Fin k)) ℝ :=
  fun i j => j.elim 1 (X i)

noncomputable def regression {n k : ℕ} (X : Fin n → Point k) :
    Matrix (Option (Fin k)) (Fin n) ℝ :=
  ((augmented X).transpose * augmented X)⁻¹ * (augmented X).transpose

def lin {n : ℕ} (w v : Fin n → ℝ) : ℝ := ∑ i, w i * v i

theorem main : ∀ {n k : ℕ} (X : Fin n → Point k)
    (hX : IsUnit ((augmented X).transpose * augmented X).det)
    (j : Fin k) (c : ℝ) (r : ℝ≥0) (ε : ℝ) (hε : 0 ≤ ε),
    (∀ f : Point k → ℝ, ContDiff ℝ 1 f →
      (∀ x l, |partialAt f x l-c| ≤ r) →
      |lin (regression X (some j)) (f ∘ X)-c| ≤ r+ε) ↔
    (∀ v : Fin n → ℝ, (∀ i l, |v i-v l| ≤ dist (X i) (X l)) →
      (r:ℝ)*|lin (regression X (some j)) v| ≤ r+ε) := by
  sorry

end OMA.S_mo_430803
