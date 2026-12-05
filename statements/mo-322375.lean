import Mathlib

/-!
# Simple (?) question on inner product in reproducing kernel Hilbert space

Source: https://mathoverflow.net/questions/322375
Credit: @marcusbuffett

The finite Gram formula defines the inner product on a dense span of kernel
sections. Its Hilbert completion is a space of functions with the prescribed
reproducing kernel, without needing an eigenfunction expansion.
-/

namespace OMA.S_mo_322375

open scoped InnerProductSpace

theorem main :
    ∀ (X : Type) (K : Matrix X X ℝ), K.PosSemidef →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
        (∀ x y, RKHS.kerFun H y 1 x = K x y) ∧
        (Submodule.topologicalClosure (Submodule.span ℝ (Set.range fun x =>
          RKHS.kerFun H x 1)) = ⊤) ∧
        ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → X)
          (a : Fin m → ℝ) (b : Fin n → ℝ),
          ⟪∑ i, a i • RKHS.kerFun H (x i) 1,
            ∑ j, b j • RKHS.kerFun H (y j) 1⟫_ℝ =
            ∑ i, ∑ j, a i * b j * K (x i) (y j) := by
  sorry

end OMA.S_mo_322375
