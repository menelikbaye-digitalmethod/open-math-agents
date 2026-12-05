import Mathlib

/-!
# Worst-case LP value when only a nonnegative objective is perturbed

Milan Hladík, *Linear programming sensitivity measured by the optimal value
worst-case analysis*, Section 2.4, equation (8) and its derivative consequence.
https://arxiv.org/abs/2307.06733

With fixed constraints and objective radius equal to the nonnegative nominal
objective, the worst optimal value at radius α is the nominal optimal value
times 1 + α. Its right derivative at zero is the nominal optimal value.
-/

namespace OMA.S_arxiv_2307_06733

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A.mulVec x = b ∧ ∀ i, 0 ≤ x i}

noncomputable def optimalValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) : EReal :=
  sInf ((fun x => ((dotProduct c x : ℝ) : EReal)) '' feasible A b)

noncomputable def worstValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α : ℝ) : EReal :=
  sSup (optimalValue A b '' {d | ∀ i, c i - α * c i ≤ d i ∧ d i ≤ c i + α * c i})

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ), (∀ i, 0 ≤ c i) → x ∈ feasible A b →
    (∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) →
    (∀ α ≥ 0, worstValue A b c α = optimalValue A b ((1 + α) • c) ∧
      worstValue A b c α = (((1 + α) * dotProduct c x : ℝ) : EReal)) ∧
    HasDerivWithinAt (fun α => (worstValue A b c α).toReal) (dotProduct c x)
      (Set.Ici 0) 0 := by
  sorry

end OMA.S_arxiv_2307_06733
