import Mathlib
/-! # Simplicial spaces and reflexive coequalisers
https://mathoverflow.net/questions/409865 -/
namespace OMA.S_mo_409865
open CategoryTheory Opposite
abbrev S := SimplexCategory
abbrev D (n : S) := stdSimplex ℝ (Fin (n.len+1))
abbrev Space := SimplicialObject TopCat.{0}
abbrev Cells (A : Space) := Σ n : S, A.obj (op n) × D n
inductive Glue (A : Space) : Cells A → Cells A → Prop where
 | rel {m n : S} (f : m ⟶ n) (x : A.obj (op n)) (t : D m) : Glue A ⟨m,A.map f.op x,t⟩ ⟨n,x,stdSimplex.map f.toOrderHom t⟩
abbrev R (A : Space) := Quot (Glue A)
abbrev V (A : Space) := A.obj (op (SimplexCategory.mk 0))
inductive Edge (A : Space) : V A → V A → Prop where
 | edge (x : A.obj (op (SimplexCategory.mk 1))) : Edge A (A.δ 0 x) (A.δ 1 x)
abbrev Q (A : Space) := Quot (Edge A)
def vertex (n : S) : SimplexCategory.mk 0 ⟶ n := SimplexCategory.const _ _ 0
def q (A : Space) (n : S) (x : A.obj (op n)) : Q A := Quot.mk _ (A.map (vertex n).op x)
/-- Deformation through simplicial endomorphisms to totally degenerate simplices over a continuous section. -/
theorem main : ∀ (A : Space) (s : C(Q A,V A)), (∀ z, q A (.mk 0) (s z) = z) → (∀ (m n : S) (f : m ⟶ n) x, q A m (A.map f.op x) = q A n x) → ∀ (h : ∀ n : S, C(unitInterval × A.obj (op n), A.obj (op n))), (∀ (m n : S) (f : m ⟶ n) u x, h m (u,A.map f.op x) = A.map f.op (h n (u,x))) → (∀ n x, h n (0,x) = x) → (∀ n x, h n (1,x) = A.map (SimplexCategory.const n (.mk 0) 0).op (s (q A n x))) → ∃ e : ContinuousMap.HomotopyEquiv (R A) (Q A), ∀ (n : S) x t, e (Quot.mk _ (⟨n,x,t⟩ : Cells A)) = q A n x := by sorry
end OMA.S_mo_409865
