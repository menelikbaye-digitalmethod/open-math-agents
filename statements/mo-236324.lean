import Mathlib
/-! # Constant solution of the CYBE
https://mathoverflow.net/questions/236324

Work on the Cartan space in the basis `b` dual to the simple roots. Thus the simple roots are the coordinate functionals `b.coord i`. The inverse of the form sends a root to its metric dual. -/
namespace OMA.S_mo_236324
open TensorProduct Module
open scoped TensorProduct
variable {K H I : Type*} [Field K] [AddCommGroup H] [Module K H] [Fintype I] [hn : Nonempty I]
/-- Evaluation on an ordered pair of simple roots. -/
noncomputable def component (b : Basis I K H) (r : H ⊗[K] H) (i j : I) : K :=
  (b.tensorProduct b).repr r (i,j)
/-- The inverse-form tensor on the Cartan space. -/
noncomputable def cartanCasimir (b : Basis I K H) (B : H ≃ₗ[K] Module.Dual K H) : H ⊗[K] H :=
  ∑ i, b i ⊗ₜ[K] B.symm (b.coord i)
include hn
theorem main : ∀ (b : Basis I K H) (B : H ≃ₗ[K] Module.Dual K H), (∀ x y, B x y = B y x) → ∀ (r : H ⊗[K] H),
  r + TensorProduct.comm K H H r = cartanCasimir b B ↔
    ∀ i j, component b r i j + component b r j i = b.coord j (B.symm (b.coord i)) := by sorry
end OMA.S_mo_236324
