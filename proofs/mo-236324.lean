import OMAStatements.S_mo_236324
import Mathlib
open Module TensorProduct OMA.S_mo_236324
open scoped TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_236324.main := by
  intro K H I _ _ _ _ _ b B _ r
  classical
  have flip (s : H ⊗[K] H) (i j : I) : component b (TensorProduct.comm K H H s) i j = component b s j i := by
    induction s using TensorProduct.induction_on with
    | zero => simp [component]
    | tmul x y => simp [component, mul_comm]
    | add x y hx hy => simpa [component] using congrArg₂ (· + ·) hx hy
  have cas (i j : I) : component b (cartanCasimir b B) i j = b.coord j (B.symm (b.coord i)) := by
    simp [cartanCasimir, component, Finsupp.finset_sum_apply, Basis.repr_self, Finsupp.single_apply, ite_mul, Basis.coord_apply]
  have comp (i j : I) : component b (r + TensorProduct.comm K H H r) i j = component b r i j + component b r j i := by
    rw [← flip r i j]; simp [component]
  constructor
  · intro h i j
    rw [← comp, h, cas]
  · intro h
    apply (b.tensorProduct b).repr.injective
    ext ⟨i,j⟩
    exact (comp i j).trans ((h i j).trans (cas i j).symm)
