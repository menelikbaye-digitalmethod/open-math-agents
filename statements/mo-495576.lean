import Mathlib

/-! Source: https://mathoverflow.net/questions/495576 -/

namespace OMA.S_mo_495576

open Set Finset

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (k : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ

/-- Write the Taylor conditions in terms of the multilinear derivatives.
Testing on unit vectors in each slot gives their operator-norm version. -/
def TaylorCompatible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Jet E) (m : ℕ) (A : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ k ≤ m, ∀ ε : ℝ, 0 < ε →
    ∃ δ > 0, ∀ x ∈ A ∩ K, ∀ y ∈ A ∩ K, x ≠ y → dist x y < δ →
      ∀ v : Fin k → E, (∀ i, ‖v i‖ ≤ 1) →
      |J k y v - ∑ j ∈ range (m - k + 1),
        J (k + j) x (Fin.append v (fun _ : Fin j => y - x)) / (j.factorial : ℝ)| ≤
        ε * dist x y ^ (m - k)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (A : Set E) (J : Jet E),
    IsClosed A →
    (∀ k ≤ m, ∀ x ∈ A, ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
      J k x (v ∘ σ) = J k x v) →
    (∀ k ≤ m, ∀ x ∈ A, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
        ContDiffOn ℝ ⊤ h U ∧ EqOn h (J k) (A ∩ U)) →
    TaylorCompatible J m A →
    ∃ g : E → ℝ, ContDiff ℝ ⊤ g ∧
      ∀ k ≤ m, EqOn (iteratedFDeriv ℝ k g) (J k) A := by sorry

end OMA.S_mo_495576
