import OMAStatements.S_mo_215832
import Mathlib
open OMA.S_mo_215832
open scoped TensorProduct
private theorem coeval {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (x y : L) (f : Dual k L) : coad x f y = f ⁅y,x⁆ := by
  change -f ⁅x,y⁆ = _
  rw [← map_neg, lie_skew]
private theorem jac {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (x y z : L) (f : Dual k L) : f ⁅⁅z,x⁆,y⁆ = f ⁅z,⁅x,y⁆⁆ + f ⁅⁅z,y⁆,x⁆ := by
  have h := congrArg f (leibniz_lie z x y)
  rw [map_add, ← lie_skew x ⁅z,y⁆, map_neg] at h
  linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_215832.main := by
  intro k L _ _ _ a _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g x
    simp [dualBr, coeval, pairT, delta, LieAlgebra.ad_apply, mul_comm]
  · intro p q r
    apply Prod.ext
    · exact leibniz_lie _ _ _
    · ext z
      simp only [cot, Prod.snd_add, LinearMap.add_apply, LinearMap.sub_apply, coeval]
      linear_combination jac p.1 q.1 z r.2 - jac p.1 r.1 z q.2 + jac q.1 r.1 z p.2
  · intro p
    simp [cot]
  · intro p q r
    constructor <;> apply Prod.ext
    · exact add_lie _ _ _
    · ext z
      simp [cot, coeval, lie_add]; abel
    · exact lie_add _ _ _
    · ext z
      simp [cot, coeval, lie_add]; abel
  · intro c p q
    constructor <;> apply Prod.ext
    · exact smul_lie _ _ _
    · ext z
      simp [cot, coeval, lie_smul, mul_sub]
    · exact lie_smul _ _ _
    · ext z
      simp [cot, coeval, lie_smul, mul_sub]
  · intro x y
    simp [cot, coad]
  · intro f g
    apply Prod.ext
    · simp [cot, graph, dualBr, coeval, smul_lie, lie_smul]
    · ext z
      simp [cot, graph, dualBr, coeval, lie_smul]; ring
  · intro p
    refine ⟨(p.1 + p.2 a • a,p.2), ?_, ?_⟩
    · ext <;> simp [graph]
    · rintro ⟨x,f⟩ h
      have hf := congrArg Prod.snd h
      simp [graph] at hf
      subst f
      have hx := congrArg Prod.fst h
      change p.1 = x + (-(p.2 a)) • a at hx
      rw [hx]
      simp
