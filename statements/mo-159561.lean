import Mathlib

namespace OMA.S_mo_159561

abbrev Rows (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def feasible {m n : ℕ} (A : Rows m n) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, b i ≤ ∑ j, A i j * x j

/-- Binary branch enumeration with the maximum possible row sum as a pruning bound. -/
noncomputable def points {m : ℕ} : (n : ℕ) → Rows m n → (Fin m → ℝ) → List (Fin n → ℤ)
  | 0, _, b => if ∀ i, b i ≤ 0 then [Fin.elim0] else []
  | n+1, A, b =>
    if ∀ i, b i ≤ ∑ j, max 0 (A i j) then
      let rest : Rows m n := fun i j => A i j.succ
      ((points n rest b).map (Fin.cons 0)) ++
        ((points n rest (fun i => b i - A i 0)).map (Fin.cons 1))
    else []

theorem main : ∀ (m n : ℕ) (A : Rows m n) (b : Fin m → ℝ),
    (∃ x, feasible A b x) →
    (∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1) →
    ¬ A.IsTotallyUnimodular →
    ∀ z : Fin n → ℤ, z ∈ points n A b ↔ feasible A b (fun j => (z j : ℝ)) := by
  sorry

end OMA.S_mo_159561
