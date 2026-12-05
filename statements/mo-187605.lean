import Mathlib

/-!
# Equivalence of norms and completeness on a coupled 1D Sobolev space

Source: https://mathoverflow.net/questions/187605
-/

namespace OMA.S_mo_187605

open MeasureTheory

def IsH1 (ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 ℓ ∧
    MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 ℓ))

def IsH01 (ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  IsH1 ℓ f ∧ f 0 = 0 ∧ f ℓ = 0

def IsHStar1 (ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  IsH1 ℓ f ∧ ∫ x in (0)..ℓ, f x = 0

noncomputable def l2Sq (ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0)..ℓ, (f x) ^ 2

noncomputable def norm1Sq (A B C l ℓ : ℝ) (φ ψ w : ℝ → ℝ) : ℝ :=
  A * l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) +
    B * l2Sq ℓ (fun x => deriv w x - l * φ x) +
    C * l2Sq ℓ (deriv ψ)

noncomputable def norm2Sq (ℓ : ℝ) (φ ψ w : ℝ → ℝ) : ℝ :=
  l2Sq ℓ (deriv φ) + l2Sq ℓ (deriv w) + l2Sq ℓ (deriv ψ)

theorem main :
    ∀ (ℓ A B C l : ℝ),
      0 < ℓ → 0 < A → 0 < B → 0 < C → 0 < l →
      (∀ n : ℕ, l ≠ (n : ℝ) * Real.pi / ℓ) →
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ φ ψ w : ℝ → ℝ, IsH01 ℓ φ → IsHStar1 ℓ ψ → IsHStar1 ℓ w →
          c₁ * norm2Sq ℓ φ ψ w ≤ norm1Sq A B C l ℓ φ ψ w ∧
            norm1Sq A B C l ℓ φ ψ w ≤ c₂ * norm2Sq ℓ φ ψ w) ∧
      (∀ φs ψs ws : ℕ → ℝ → ℝ,
        (∀ n, IsH01 ℓ (φs n)) →
        (∀ n, IsHStar1 ℓ (ψs n)) →
        (∀ n, IsHStar1 ℓ (ws n)) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          norm1Sq A B C l ℓ (φs m - φs n) (ψs m - ψs n) (ws m - ws n) < ε) →
        ∃ φ ψ w : ℝ → ℝ, IsH01 ℓ φ ∧ IsHStar1 ℓ ψ ∧ IsHStar1 ℓ w ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            norm1Sq A B C l ℓ (φs n - φ) (ψs n - ψ) (ws n - w) < ε) := by
  sorry

end OMA.S_mo_187605
