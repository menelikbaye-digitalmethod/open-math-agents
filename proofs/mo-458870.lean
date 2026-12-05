import OMAStatements.S_mo_458870
import Mathlib
open TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_458870.main := by
  intro R V F T _ _ _ _ _ _ Q c e q A N d b L hq hA hpar hc hN hprod hd hb hL hv
  have H (a : CliffordAlgebra Q) : A*c a-c a*A = N a := by
    induction a using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [hc, hN]
      have hm : algebraMap R (ExteriorAlgebra R F) r ∈ ExteriorAlgebra.exteriorPower R 0 F := by
        change _ ∈ (_ : Submodule R (ExteriorAlgebra R F)) ^ 0
        simp
      simpa using hd 0 ⟨_, hm⟩
    | ι v => exact hv v
    | add x y hx hy =>
      simp only [map_add, mul_add, add_mul, ← hx, ← hy]
      abel
    | mul x y hx hy =>
      rw [hprod, ← hx, ← hy, map_mul]
      noncomm_ring
  have hpar' : ∀ v, q (c (CliffordAlgebra.ι Q v)) = -c (CliffordAlgebra.ι Q v) := by
    intro v
    rw [hpar, CliffordAlgebra.involute_ι, map_neg]
  refine ⟨hA, hpar', H, ?_⟩
  intro k x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, mul_add, add_mul, ← hx, ← hy]
      abel
  | tmul w a =>
      rw [hb, hL, ← hd k w, ← H a]
      noncomm_ring
