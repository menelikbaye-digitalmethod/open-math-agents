import Mathlib

/-!
# Quasiconvexity of an optimization value

Source: https://mathoverflow.net/questions/186678
Credit: @marcusbuffett

The square roots restrict each decision variable to the nonnegative reals.
The row minimum requires a nonempty set of columns. On a nonempty feasible
set the supremum is the stated maximum, since the feasible set is compact
and the objective continuous. The extended-real value also covers an empty
feasible set for a negative budget, with value minus infinity.
-/
namespace OMA.S_mo_186678

def rowMin {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (y : Fin (n + 1) → ℝ) (i : Fin m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => C i j - y j)

def feasible {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) ℝ) (d : ℝ)
    (y : Fin (n + 1) → ℝ) (x : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 ∧ (∑ i, x i * rowMin C y i) ≤ d

noncomputable def value {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (d : ℝ) (y : Fin (n + 1) → ℝ) : EReal :=
  sSup {v | ∃ x, feasible C d y x ∧ v = ((∑ i, Real.sqrt (x i) : ℝ) : EReal)}

theorem main : ∀ (m n : ℕ) (C : Matrix (Fin m) (Fin (n + 1)) ℝ),
    (∀ i j, 0 ≤ C i j) → ∀ d : ℝ, QuasiconvexOn ℝ Set.univ (value C d) := by sorry

end OMA.S_mo_186678
