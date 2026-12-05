import Mathlib

namespace OMA.S_mo_390802

abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def lanczosBasis {n m : ℕ} (A : Mat n n) (x : Fin n → ℝ) (V : Mat n m) : Prop :=
  (∑ a, x a ^ 2) = 1 ∧ V.transpose * V = 1 ∧
  (∀ j : Fin m, j.val = 0 → ∀ a, V a j = x a) ∧
  ∀ (j : Fin m) (hj : j.val + 1 < m),
    ∃ (coef : Fin m → ℝ) (β : ℝ), 0 < β ∧ ∀ a,
      A.mulVec (fun r => V r j) a =
        (∑ s ∈ Finset.Iic j, coef s * V a s) + β * V a ⟨j.val + 1, hj⟩

theorem main : ∀ (n m : ℕ) (x : Fin n → ℝ)
    (A : ℝ → Mat n n) (V : ℝ → Mat n m) (t : ℝ),
    (∀ᶠ s in nhds t, (A s).PosDef ∧ lanczosBasis (A s) x (V s)) →
    (∀ a b, DifferentiableAt ℝ (fun s => A s a b) t) →
    (∀ a j, DifferentiableAt ℝ (fun s => V s a j) t) →
    ∀ i j, deriv (fun s => ((V s).transpose * A s * V s) i j) t =
      ((V t).transpose * Matrix.of (fun a b => deriv (fun s => A s a b) t) * V t) i j := by
  sorry

end OMA.S_mo_390802
