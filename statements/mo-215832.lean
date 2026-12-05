import Mathlib
/-! # Changing the sign in the definition of the cocommutator of a coboundary Lie bialgebra
https://mathoverflow.net/questions/215832

A sufficient condition: take a symmetric tensor of rank one. The larger algebra is the cotangent semidirect product; the second summand is embedded as a graph, not as the abelian ideal.
-/
namespace OMA.S_mo_215832
open scoped TensorProduct
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
abbrev Dual (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] := Module.Dual k L
noncomputable def delta (s : TensorProduct k L L) (x : L) :=
  (((LieAlgebra.ad k L x).rTensor L) - ((LieAlgebra.ad k L x).lTensor L)) s
noncomputable def pairT (f g : Dual k L) (t : TensorProduct k L L) : k :=
  TensorProduct.lid k k (TensorProduct.map f g t)
noncomputable def coad (x : L) (f : Dual k L) : Dual k L := - (LieAlgebra.ad k L x).dualMap f
noncomputable def cot (p q : L × Dual k L) : L × Dual k L :=
  (⁅p.1,q.1⁆, coad p.1 q.2 - coad q.1 p.2)
noncomputable def graph (a : L) (f : Dual k L) : L × Dual k L := (-(f a) • a, f)
noncomputable def dualBr (a : L) (f g : Dual k L) : Dual k L :=
  g a • coad a f - f a • coad a g

theorem main : ∀ (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (a : L),
    (∃ x : L, (((LieAlgebra.ad k L x).rTensor L) + ((LieAlgebra.ad k L x).lTensor L)) (a ⊗ₜ[k] a) ≠ 0) →
    (∀ f g : Dual k L, ∀ x : L, dualBr a f g x = pairT f g (delta (a ⊗ₜ[k] a) x)) ∧
    (∀ p q r : L × Dual k L, cot p (cot q r) = cot (cot p q) r + cot q (cot p r)) ∧
    (∀ p : L × Dual k L, cot p p = 0) ∧
    (∀ p q r : L × Dual k L, cot (p+q) r = cot p r + cot q r ∧ cot p (q+r) = cot p q + cot p r) ∧
    (∀ (c : k) (p q : L × Dual k L), cot (c • p) q = c • cot p q ∧ cot p (c • q) = c • cot p q) ∧
    (∀ x y : L, cot (x, (0 : Dual k L)) (y, 0) = (⁅x,y⁆,0)) ∧
    (∀ f g : Dual k L, cot (graph a f) (graph a g) = graph a (dualBr a f g)) ∧
    (∀ p : L × Dual k L, ∃! z : L × Dual k L, p = (z.1,0) + graph a z.2) := by sorry
end OMA.S_mo_215832
