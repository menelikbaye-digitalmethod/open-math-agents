import Mathlib

/-!
# Viewing an algebraic subset through hyperplane sections

Source: https://mathoverflow.net/questions/413598 (Zerox, 2022-01-11; CC BY-SA).
Credit: @Toolbloxindex

For $n \ge 3$, let $X$ be a path-connected subset of $\Bbb{CP}^n$ in its manifold topology.
“If for every complex hyperplane $H \subset \Bbb{CP}^n$, $H \cap X$ is a degree $k$ algebraic hypersurface in $H$ (could be singular or reducible), is it true that $X$ itself is a degree $k$ algebraic hypersurface in $\Bbb{CP}^n$?”

Conventions: The dimension $n$ and degree $k$ are natural numbers. Complex projective
space is Mathlib's `Projectivization` of the complex coordinate space indexed by
`Fin (n + 1)`, with the quotient topology from nonzero vectors in the product topology.
Path-connectedness is Mathlib's `IsPathConnected`, which requires nonemptiness.
A hyperplane is the projectivization of the kernel of a nonzero complex linear
functional. Its section is the preimage of $X$ under the projectivized inclusion.
A degree $k$ hypersurface is the zero set on projective points of a nonzero homogeneous
`MvPolynomial` of degree $k$ in linear coordinates. There are $n$ coordinates on the
kernel and $n + 1$ on the ambient vector space, in both cases indexed from zero.
Repeated factors are allowed, as in the author's polynomial zero-locus convention.
Degree zero gives the empty zero set.

Not stated here: The $n=2$ appendix and the discussion of the quadric-surface motivation.
-/

namespace OMA.S_mo_413598

/-- Complex projective space of dimension `n`, represented by lines in complex coordinate space. -/
abbrev ComplexProjectiveSpace (n : ℕ) :=
  Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The quotient topology induced by projecting the nonzero complex vectors to their lines. -/
noncomputable abbrev projectiveTopology (n : ℕ) : TopologicalSpace (ComplexProjectiveSpace n) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2)
    inferInstance

/-- The projective set has an equation given by a nonzero homogeneous polynomial
of degree `k` in `m` linear coordinates. -/
def IsDegreeHypersurface {V : Type} [AddCommGroup V] [Module ℂ V]
    (m k : ℕ) (X : Set (Projectivization ℂ V)) : Prop :=
  ∃ (coordinates : V ≃ₗ[ℂ] (Fin m → ℂ)) (p : MvPolynomial (Fin m) ℂ),
    p ≠ 0 ∧ p.IsHomogeneous k ∧
      ∀ (v : V) (hv : v ≠ 0),
        (Projectivization.mk ℂ v hv ∈ X ↔ MvPolynomial.eval (coordinates v) p = 0)

/-- The section as a subset of the projectivized kernel of the given functional. -/
def hyperplaneSection {n : ℕ} (X : Set (ComplexProjectiveSpace n))
    (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ) :
    Set (Projectivization ℂ (LinearMap.ker ℓ)) :=
  (Projectivization.map (LinearMap.ker ℓ).subtype (LinearMap.ker ℓ).subtype_injective) ⁻¹' X

theorem main :
    ∀ (n : ℕ) (_ : 3 ≤ n) (X : Set (ComplexProjectiveSpace n))
      (_ : @IsPathConnected (ComplexProjectiveSpace n) (projectiveTopology n) X) (k : ℕ),
      ((∀ (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ),
          (ℓ ≠ 0 → IsDegreeHypersurface n k (hyperplaneSection X ℓ))) →
        IsDegreeHypersurface (n + 1) k X) := by
  sorry

end OMA.S_mo_413598
