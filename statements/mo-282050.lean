import Mathlib

/-!
Source: https://mathoverflow.net/questions/282050
Credit: @joaonevess

Let $p_1,...,p_7\in\mathbb{P}^{2}$ be seven general points in the projective
plane $\mathbb{P}^{2}$ over the complex numbers.
Let $f$ be an automorphism of $\mathbb{P}^{2}$ inducing a permutation of
$\{p_1,...,p_7\}$.
Does this imply that $f$ is the identity on $\mathbb{P}^{2}$ ?

The score-one answer gives the projective-frame observation that fixing
four general points pointwise determines the identity. The proof also
settles the permutation question. For each nonidentity permutation, a
cross-ratio comparison on five suitably chosen labels is a nonzero
polynomial obstruction. Four fixed points then force a scalar matrix.

General means on a nonempty Zariski-open locus of labelled tuples.
We express the locus in homogeneous coordinates by nonvanishing of a
nonzero polynomial and include nonemptiness explicitly. The polynomial
in the proof is homogeneous separately in each lift, so its nonvanishing
defines a locus on projective tuples. Its determinant factors also
ensure the points are distinct. A point is a line through the origin
in complex three-space, given by Mathlib's projectivization of a nonzero
lift. An automorphism of the complex projective plane over ℂ is induced
by an invertible complex linear map, modulo nonzero scalars. Permuting
the set is expressed by an index permutation on the seven projective
classes. The conclusion is pointwise equality with the identity
on the whole projective plane.

The scratch proof verifies the obstruction polynomials by moment-curve
specializations and checks how the determinant brackets transform.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_282050

abbrev Labels := Fin 7
abbrev Coord := Fin 3
abbrev Lifts := Labels → Coord → ℂ
abbrev CoordinatePolynomial := MvPolynomial (Labels × Coord) ℂ

abbrev ProjectivePlane := Projectivization ℂ (Coord → ℂ)
abbrev CoordinateEquiv := (Coord → ℂ) ≃ₗ[ℂ] (Coord → ℂ)

noncomputable def projectiveAction (g : CoordinateEquiv) : ProjectivePlane → ProjectivePlane :=
  Projectivization.map g.toLinearMap g.injective

def ProjectiveRigidity (p : Lifts) (hp : ∀ i, p i ≠ 0) : Prop :=
  ∀ g : CoordinateEquiv,
    (∃ σ : Equiv.Perm Labels, ∀ i,
      projectiveAction g (Projectivization.mk ℂ (p i) (hp i)) =
        Projectivization.mk ℂ (p (σ i)) (hp (σ i))) →
    ∀ x : ProjectivePlane, projectiveAction g x = x

theorem main :
  ∃ P : CoordinatePolynomial,
    P ≠ 0 ∧ (∃ p : Lifts, MvPolynomial.eval (fun ij => p ij.1 ij.2) P ≠ 0) ∧
    ∀ p : Lifts, MvPolynomial.eval (fun ij => p ij.1 ij.2) P ≠ 0 →
      ∃ hp : ∀ i, p i ≠ 0, ProjectiveRigidity p hp := by
  sorry

end OMA.S_mo_282050

