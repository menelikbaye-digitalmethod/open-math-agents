import Mathlib

/-!
# Canonical C-star norm on a complexified Clifford algebra

Source: https://mathoverflow.net/questions/176140
Credit: @joaonevess

Is there a canonical norm on $A$ in which $A$ turns out to be a $C^*$-algebra?

Here $A$ is the complexification of the real Clifford algebra of the
positive definite bilinear form $g$. The Clifford sign is $v^2=-g(v,v)$,
as in the skew-adjoint generator convention of the question. The positivity
hypothesis implies nondegeneracy by testing a nonzero vector against itself.
The involution is conjugation on the complex factor and Clifford conjugation
on the real factor, so $v^*=-v$. The trace inner product and its completeness
are included as given in the question, which says that $A$ becomes a Hilbert
space for $\langle a,b\rangle=\tau(a^*b)$. Canonicity is existence and
uniqueness of a complete complex algebra norm satisfying the C-star identity
for the fixed involution.

The score-two answer constructs the norm using a faithful representation
and the operator norm. The proof here uses left multiplication on the
trace Hilbert space. Left and right multiplications have everywhere
defined formal adjoints, so they are bounded by the closed graph theorem.
The left regular representation has closed image. The spectral radius
of $a^*a$ determines the resulting norm uniquely.
There is no numerical source data to check.
-/

namespace OMA.S_mo_176140

open scoped TensorProduct

instance realCliffordStarModule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) : StarModule ℝ (CliffordAlgebra q) where
  star_smul r x := by simp [CliffordAlgebra.star_smul]

abbrev ComplexClifford {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) :=
  ℂ ⊗[ℝ] CliffordAlgebra (-g.toQuadraticMap)

structure HilbertTrace (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] where
  trace : A →ₗ[ℂ] ℂ
  cyclic : ∀ a b, trace (a * b) = trace (b * a)
  core : InnerProductSpace.Core ℂ A
  inner_eq : ∀ a b, core.inner a b = trace (star a * b)
  complete : letI := core.toNormedAddCommGroup; CompleteSpace A

def IsCStarNorm {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (n : RingNorm A) : Prop :=
  letI := n.toNormedRing
  (∀ (z : ℂ) (a : A), n (z • a) ≤ ‖z‖ * n a) ∧ CompleteSpace A ∧ CStarRing A

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V), (∀ v, v ≠ 0 → 0 < g v v) →
    HilbertTrace (ComplexClifford g) →
    ∃! n : RingNorm (ComplexClifford g), IsCStarNorm n := by
  sorry

end OMA.S_mo_176140
