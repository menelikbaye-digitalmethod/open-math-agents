import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_arxiv_2601_12451

abbrev PointIn {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) :=
  {P : Submodule K V // Module.finrank K P = 1 ∧ P ≤ W}

def IsLineOrthogonal {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} (W : Submodule K V) (f : PointIn W → ZMod p) : Prop := by
  classical
  exact ∀ L : Submodule K V, Module.finrank K L = 2 → L ≤ W →
    (∑ᶠ P : PointIn W, if P.val ≤ L then f P else 0) = 0

noncomputable def weight {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} {W : Submodule K V} (f : PointIn W → ZMod p) : ℕ :=
  Nat.card {P : PointIn W // f P ≠ 0}

def IsMinimumWord {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} (W : Submodule K V) (f : PointIn W → ZMod p) : Prop :=
  IsLineOrthogonal W f ∧ (∃ P, f P ≠ 0) ∧
    ∀ g : PointIn W → ZMod p, IsLineOrthogonal W g → (∃ P, g P ≠ 0) →
      weight f ≤ weight g

/-- Every minimum weight dual line-code word is a cylinder, Conjecture 1.10. -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
      ∀ n : ℕ, 2 < n →
        let V := Fin (n + 1) → K
        let W : Submodule K V := ⊤
        ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
          ∃ R plane : Submodule K V,
            Module.finrank K R = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R plane ∧
            ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
              ∀ P : PointIn W,
                (P.val ≤ R → f P = 0) ∧
                (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q) := by
  sorry

end OMA.S_arxiv_2601_12451
