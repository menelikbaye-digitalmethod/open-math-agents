import Mathlib

/-! # Signed loop spaces and canonical isomorphism
Source: https://mathoverflow.net/questions/299330

Finite labels of arbitrary finite types are used instead of a skeletal operad.
An interval embedding in the sign disk is `t ↦ c + r * t`.
-/
namespace OMA.S_mo_299330

structure Disk (I : Type) where
  c : I → ℝ
  r : I → ℝ
  pos : ∀ i, 0 < r i
  inside : ∀ i, |c i| + r i ≤ 1
  apart : ∀ i j, i ≠ j → r i + r j ≤ |c i - c j|

instance {I} : TopologicalSpace (Disk I) := TopologicalSpace.induced (fun d : Disk I => (d.c,d.r)) inferInstance

def mirror {I} (d : Disk I) : Disk I where
  c i := -d.c i
  r := d.r
  pos := d.pos
  inside i := by simpa using d.inside i
  apart i j h := by simpa only [neg_sub_neg, abs_sub_comm (d.c j) (d.c i)] using d.apart i j h

/-- Topological algebra of labelled little intervals: continuous evaluation,
unit, covariance under relabelling, and compatibility with operad composition.
The equations on `z` are precisely composition of affine disk embeddings. -/
structure Algebra (X : Type*) [TopologicalSpace X] where
  op : ∀ {I : Type} [Finite I], Disk I → (I → X) → X
  cont : ∀ (I : Type) [Finite I], Continuous (fun p : Disk I × (I → X) => op p.1 p.2)
  unitLaw : ∀ (d : Disk (Fin 1)) (v : Fin 1 → X), d.c 0 = 0 → d.r 0 = 1 → op d v = v 0
  relabel : ∀ {I J : Type} [Finite I] [Finite J] (e : I ≃ J) (d : Disk I) (z : Disk J) (v : J → X), (∀ i, z.c (e i) = d.c i) → (∀ i, z.r (e i) = d.r i) → op z v = op d (v ∘ e)
  substLaw : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)] (d : Disk I) (f : ∀ i, Disk (J i)) (z : Disk (Sigma J)) (v : Sigma J → X), (∀ i j, z.c ⟨i,j⟩ = d.c i + d.r i * (f i).c j) → (∀ i j, z.r ⟨i,j⟩ = d.r i * (f i).r j) → op z v = op d (fun i => op (f i) (fun j => v ⟨i,j⟩))

/-- Pullback of all operations along conjugation of embeddings by reflection. -/
def IsOpposite {X} [TopologicalSpace X] (A B : Algebra X) : Prop := ∀ {I : Type} [Finite I] (d : Disk I) (v : I → X), B.op d v = A.op (mirror d) v

/-- Equivariant algebra: the generator acts continuously by an involution and
evaluation is equivariant under transport of configurations and labels together.
Forgetting equivariance is `toAlgebra`. -/
structure Signed (X : Type*) [TopologicalSpace X] extends Algebra X where
  gen : X → X
  continuous_gen : Continuous gen
  square : Function.Involutive gen
  eval_equivariant : ∀ {I : Type} [Finite I] (d : Disk I) (v : I → X), op (mirror d) (gen ∘ v) = gen (op d v)

structure AlgIso {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : Algebra X) (B : Algebra Y) extends X ≃ₜ Y where
  preserves : ∀ {I : Type} [Finite I] (d : Disk I) (v : I → X), toHomeomorph (A.op d v) = B.op d (toHomeomorph ∘ v)
  reflects : ∀ {I : Type} [Finite I] (d : Disk I) (v : I → Y), toHomeomorph.symm (B.op d v) = A.op d (toHomeomorph.symm ∘ v)

/-- The opposite algebra exists and the generator gives the canonical isomorphism after restriction. -/
theorem main : ∀ {X : Type*} [TopologicalSpace X] (A : Signed X), ∃ B : Algebra X, IsOpposite A.toAlgebra B ∧ ∃ e : AlgIso A.toAlgebra B, (∀ x, e.toHomeomorph x = A.gen x) ∧ (∀ x, e.toHomeomorph.symm x = A.gen x) := by sorry

end OMA.S_mo_299330
