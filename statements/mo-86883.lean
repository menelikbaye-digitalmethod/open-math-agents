import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.FiniteType

/-!
# Higher-dimensional algebraic subgroups of the proalgebraic Nottingham group?

Source: https://mathoverflow.net/questions/86883

The proalgebraic Nottingham group over `ZMod p` is described on each commutative
algebra by the formal power series with constant coefficient zero and linear
coefficient one, with multiplication given by substitution. An affine algebraic
subgroup is described by its finitely generated commutative Hopf algebra `A` and
the universal series over `A`. The multiplication equation makes specialization
of this series a homomorphism on points over every commutative algebra. Requiring
a finite initial segment of its coefficients to generate `A` expresses the closed
subgroup condition. Indeed, if all coefficients generate `A`, finite generation
of `A` implies that some finite initial segment already generates it. The assertion gives a negative answer for every prime by bounding the
geometric Krull dimension of each such subgroup by one, computed after base
change to the algebraic closure of `ZMod p`.
-/

namespace OMA.S_mo_86883

open scoped TensorProduct

/-- A closed representation of an affine group scheme into the Nottingham group. -/
structure NottinghamEmbedding (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] where
  series : PowerSeries A
  constant_zero : PowerSeries.constantCoeff series = 0
  linear_one : PowerSeries.coeff 1 series = 1
  cutoff : ℕ
  generates : Algebra.adjoin k (Set.range fun n : Fin cutoff => PowerSeries.coeff n series) = ⊤
  map_one : ∀ (R : Type) [CommRing R] [Algebra k R],
    series.map (1 : WithConv (A →ₐ[k] R)).ofConv.toRingHom = PowerSeries.X
  map_mul : ∀ (R : Type) [CommRing R] [Algebra k R]
    (f g : WithConv (A →ₐ[k] R)),
    series.map (f * g).ofConv.toRingHom =
      (series.map f.ofConv.toRingHom).subst (series.map g.ofConv.toRingHom)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [HopfAlgebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A],
    NottinghamEmbedding (ZMod p) A →
      ringKrullDim (AlgebraicClosure (ZMod p) ⊗[ZMod p] A) ≤ 1 := by sorry

end OMA.S_mo_86883
