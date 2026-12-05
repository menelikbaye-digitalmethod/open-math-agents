import Mathlib

/-!
# Checking linear independence of algebraic numbers

Source: https://mathoverflow.net/questions/239976

Place the specified real roots in a common simple extension of the rationals.
Express them as rational coordinate rows in its power basis. The roots are
linearly independent exactly when the coordinate matrix has full row rank.
-/

namespace OMA.S_mo_239976

open Polynomial

def specifiedRoot (p : ℚ[X]) (lo hi : ℚ) (x : ℝ) : Prop :=
  Irreducible p ∧ (lo : ℝ) < x ∧ x < (hi : ℝ) ∧ aeval x p = 0 ∧
    ∀ y : ℝ, (lo : ℝ) < y → y < (hi : ℝ) → aeval y p = 0 → y = x

theorem main : ∀ (n : ℕ) (p : Fin n → ℚ[X]) (lo hi : Fin n → ℚ) (x : Fin n → ℝ),
    (∀ i, specifiedRoot (p i) (lo i) (hi i) (x i)) →
    ∃ (θ : ℝ) (d : ℕ) (C : Matrix (Fin n) (Fin d) ℚ),
      IsIntegral ℚ θ ∧ (minpoly ℚ θ).natDegree = d ∧
      (∀ i, x i = ∑ j : Fin d, (C i j : ℝ) * θ ^ j.val) ∧
      (LinearIndependent ℚ x ↔ C.rank = n) := by
  sorry

end OMA.S_mo_239976
