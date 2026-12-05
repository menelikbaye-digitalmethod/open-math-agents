import Mathlib

/-!
# Irreducible specialization subject to syzygies

Source: https://mathoverflow.net/questions/259231 (user6671, 2017-01-10; CC BY-SA).
Credit: @Toolbloxindex

For a finite group acting on the variables by left multiplication, fix generators of
the rational invariant ring and lifts of the elementary symmetric polynomials through
those generators. For the monic irreducible polynomial built from the lifts, the
question asks for a rational specialization satisfying both of the following.

Can we alway choose $(a_1,\cdots,a_m) \in \mathbb{Q}^m$ such that:

1) $\forall h \in I$: $h(a_1,\cdots,a_m) = 0$

2) $p(t,a_1,\cdots,a_m)$ is irreducible in $\mathbb{Q}[t]$.

Conventions: The coefficient field is `ℚ`. The finite group indexes the input variables
directly, so their number is `Fintype.card G`. Left multiplication permutes the variables
by `MvPolynomial.rename`, and the invariant subalgebra is the intersection of its
equalizers with the identity. The `m : ℕ) generators are indexed by `Fin m` and generate
via `Algebra.adjoin`. The rational point has the same index type.
Lift index `j : Fin (Fintype.card G)` represents
the elementary symmetric polynomial of degree `j.val + 1` from `MvPolynomial.esymm`.
The coefficient of that signed lift has exponent `j.rev.val` in the separate
univariate indeterminate. The syzygy ideal is the kernel of `MvPolynomial.aeval`
at the generators. `Polynomial.map` along rational evaluation specializes the
coefficients. Both irreducibility conditions use Mathlib's `Irreducible`.

Not stated here: The proposal to apply Hilbert's irreducibility theorem and the
comments about Galois groups and extra nonvanishing conditions.
-/

namespace OMA.S_mo_259231

/-- Rational polynomials fixed by every left translation of the variable indices. -/
noncomputable def regularInvariants (G : Type*) [Group G] :
    Subalgebra ℚ (MvPolynomial G ℚ) :=
  ⨅ b : G, (MvPolynomial.rename (Equiv.mulLeft b)).equalizer
    (AlgHom.id ℚ (MvPolynomial G ℚ))

/-- The ideal of relations among the chosen invariant generators. -/
noncomputable def syzygyIdeal {G : Type*} {m : ℕ} (g : Fin m → MvPolynomial G ℚ) :
    Ideal (MvPolynomial (Fin m) ℚ) :=
  RingHom.ker (MvPolynomial.aeval g)

/-- The monic polynomial in the separate variable with signed lifts as coefficients. -/
noncomputable def liftedPolynomial {n m : ℕ}
    (s : Fin n → MvPolynomial (Fin m) ℚ) :
    Polynomial (MvPolynomial (Fin m) ℚ) :=
  Polynomial.X ^ n +
    ∑ j : Fin n, Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * s j)

theorem main : ∀ (G : Type*) [Group G] [Fintype G]
    (m : ℕ) (g : Fin m → MvPolynomial G ℚ)
    (_hg : regularInvariants G = Algebra.adjoin ℚ (Set.range g))
    (s : Fin (Fintype.card G) → MvPolynomial (Fin m) ℚ)
    (_hs : ∀ j, MvPolynomial.esymm G ℚ (j.val + 1) = MvPolynomial.aeval g (s j))
    (_hp : Irreducible (liftedPolynomial s)),
    ∃ a : Fin m → ℚ,
      (∀ h ∈ syzygyIdeal g, MvPolynomial.eval a h = 0) ∧
        Irreducible (Polynomial.map (MvPolynomial.eval a) (liftedPolynomial s)) := by
  sorry

end OMA.S_mo_259231
