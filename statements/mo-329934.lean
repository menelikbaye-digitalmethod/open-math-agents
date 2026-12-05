import Mathlib

/-!
# Continuity of maps between locally convex inductive limits
Source: https://mathoverflow.net/questions/329934

Give the underlying algebraic limit the finest locally convex vector-space
topology making its structure maps continuous. The induced maps of the short
exact sequence are continuous: the result applies to either arrow and does
not require exactness. For modules over a real locally convex algebra use
the underlying real vector spaces and the underlying real-linear maps.
-/

namespace OMA.S_mo_329934

def VectorTopology {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : TopologicalSpace V) : Prop :=
  letI : TopologicalSpace V := τ
  IsTopologicalAddGroup V ∧ ContinuousSMul ℝ V ∧ LocallyConvexSpace ℝ V

def limitTopology {I : Type*} {E : I → Type*} {V : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup V] [Module ℝ V] (j : ∀ i, E i →ₗ[ℝ] V) : TopologicalSpace V :=
  sInf {τ | VectorTopology τ ∧ ∀ i, @Continuous (E i) V _ τ (j i)}

theorem main :
    ∀ {I : Type*} {E F : I → Type*} {V W : Type*}
      [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
      [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] [∀ i, TopologicalSpace (F i)]
      [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      (j : ∀ i, E i →ₗ[ℝ] V) (k : ∀ i, F i →ₗ[ℝ] W)
      (f : ∀ i, E i →L[ℝ] F i) (g : V →ₗ[ℝ] W),
      (∀ i, g.comp (j i) = (k i).comp (f i).toLinearMap) →
      VectorTopology (limitTopology j) ∧ VectorTopology (limitTopology k) ∧
        @Continuous V W (limitTopology j) (limitTopology k) g := by
  sorry

end OMA.S_mo_329934
