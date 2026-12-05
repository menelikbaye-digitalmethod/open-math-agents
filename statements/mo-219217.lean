import Mathlib

/-!
Source: https://mathoverflow.net/questions/219217
Credit: @joaonevess

Let $E/\mathbb Q$ be an elliptic curve and $P \in E(\mathbb Q)$ a rational
point of infinite order. Does the reduction of $P$ mod $p$ generate a maximal
cyclic subgroup of $E(\mathbb F_p)$ for almost all primes $p$?

The second answer is negative and uses divisibility by two together with
nonzero two-torsion after reduction. Here the integral model is
$y^2 = x^3 - 2x$ and $P = 2(2,2) = (9/4,-21/8)$. Successive doublings have
strictly decreasing two-adic valuations of their first coordinates, so $P$
has infinite order. At every odd prime the reduction still has a half, and
the point $(0,0)$ gives nonzero two-torsion.

An elliptic curve over $\mathbb Q$ is represented by an integral
Weierstrass equation with nonzero rational discriminant. Such a model is
available by clearing denominators by a change of scale. Primes dividing
its discriminant form a finite set. At every other prime, reduction is
given by reducing integer homogeneous coordinates that are nonzero modulo
the prime. A primitive integer triple is available by clearing denominators
and dividing by the common gcd. Both projective representatives are
nonsingular. All such triples give the same reduction because the scaling
factor between two triples nonzero modulo $p$ is a unit at $p$.
The projective point is converted to Mathlib's affine point type with the
point at infinity as zero. Infinite order means additive order zero.
Maximality is by inclusion among cyclic subgroups, and almost all primes
means all but finitely many.
-/

open WeierstrassCurve

namespace OMA.S_mo_219217

abbrev rationalModel (W : WeierstrassCurve ℤ) := W.map (Int.castRingHom ℚ)

abbrev residueModel (W : WeierstrassCurve ℤ) (p : ℕ) := W.map (Int.castRingHom (ZMod p))

def MaximalCyclicGenerator {A : Type*} [AddCommGroup A] (P : A) : Prop :=
  ∀ Q : A, AddSubgroup.zmultiples P ≤ AddSubgroup.zmultiples Q →
    AddSubgroup.zmultiples Q ≤ AddSubgroup.zmultiples P

def ReductionAt (W : WeierstrassCurve ℤ) (P : (rationalModel W).toAffine.Point)
    (p : ℕ) [Fact p.Prime] : Prop :=
  (residueModel W p).Δ ≠ 0 →
    let represents (c : Fin 3 → ℤ) :=
      (rationalModel W).toProjective.Nonsingular (fun i => (c i : ℚ)) ∧
      Projective.Point.toAffine (rationalModel W).toProjective (fun i => (c i : ℚ)) = P ∧
      (residueModel W p).toProjective.Nonsingular (fun i => (c i : ZMod p))
    (∃ c, represents c) ∧
      ∀ c, represents c → MaximalCyclicGenerator
        (Projective.Point.toAffine (residueModel W p).toProjective (fun i => (c i : ZMod p)))

theorem main :
    ∀ W : WeierstrassCurve ℤ, (rationalModel W).Δ ≠ 0 →
      ∀ P : (rationalModel W).toAffine.Point, addOrderOf P = 0 →
        ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ [Fact p.Prime], ReductionAt W P p := by
  sorry

end OMA.S_mo_219217
