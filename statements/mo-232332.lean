import Mathlib

/-!
Source: https://mathoverflow.net/questions/232332
Credit: @joaonevess

Consider the plane nodal cubic $X$ given by the equation $y^2=x^2(x+1)$ over a field $k$.
Take two copies of the normalization $\pi:\tilde{X}\rightarrow X$, call them
$\tilde{X_1}$ and $\tilde{X_2}$ respectively. The fiber $\pi^{-1}(0)$ of the
singularity consists of two points $x_1$ and $x_2$. Call the corresponding points
in $\tilde{X_1}$ by $y_1,y_2$ and the corresponding points in $\tilde{X_2}$ by $z_1,z_2$.

I'm curious, if we instead glue $y_1$ along $z_1$ and $y_2$ along $z_2$,
how would this change the result? Would we still get a non-trivial étale covering?

The posted answer gives the negative answer using the two branches at the node.
The proof detects this with a derivation given by the difference of the derivatives
on the two copies at the point with parameter 1.

The normalization is the affine line with parameter $T$, with
$x=T^2-1$ and $y=T(T^2-1)$. These polynomials generate the copy of the cubic's
coordinate ring inside $k[T]$. Indeed the quotient by the monic equation in $y$
has representatives $a(x)+yb(x)$, and their two summands map to even and odd
polynomials in $T$, respectively. The fraction fields agree via $T=y/x$, and
$T$ is integral via $T^2=x+1$. The two distinct points named in the question
are $T=1$ and $T=-1$, so the field condition records their distinctness.

The glued coordinate ring is the fiber product of two copies of $k[T]$ over
the evaluations at these two points. In this gluing each component is matched
with the same parameter value in the other copy. The pullback from the cubic
is diagonal on its polynomial image. A finite étale covering of degree two is
encoded by étaleness, module finiteness, and two-dimensional residue field fibers.
Nontrivial means the cover is nonsplit, expressed by the absence of an algebra
isomorphism with the product of two copies of the base.
-/

namespace OMA.S_mo_232332

noncomputable def nodeX (k : Type*) [Field k] : Polynomial k := Polynomial.X ^ 2 - 1

noncomputable def nodeY (k : Type*) [Field k] : Polynomial k := Polynomial.X * nodeX k

noncomputable def nodeRing (k : Type*) [Field k] : Subalgebra k (Polynomial k) :=
  Algebra.adjoin k {nodeX k, nodeY k}

def gluedRing (k : Type*) [Field k] : Subalgebra k (Polynomial k × Polynomial k) where
  carrier := {p | p.1.eval 1 = p.2.eval 1 ∧ p.1.eval (-1) = p.2.eval (-1)}
  zero_mem' := by exact ⟨rfl, rfl⟩
  one_mem' := by exact ⟨rfl, rfl⟩
  add_mem' := by
    rintro p q ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩
    exact ⟨by simp [hp₁, hq₁], by simp [hp₂, hq₂]⟩
  mul_mem' := by
    rintro p q ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩
    exact ⟨by simp [hp₁, hq₁], by simp [hp₂, hq₂]⟩
  algebraMap_mem' := by intro r; exact ⟨rfl, rfl⟩

noncomputable def pullback (k : Type*) [Field k] : nodeRing k →+* gluedRing k where
  toFun p := ⟨(p.val, p.val), rfl, rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable instance pullbackAlgebra (k : Type*) [Field k] : Algebra (nodeRing k) (gluedRing k) :=
  (pullback k).toAlgebra

theorem main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      Algebra.Etale (nodeRing k) (gluedRing k) ∧
      Module.Finite (nodeRing k) (gluedRing k) ∧
      (∀ p : PrimeSpectrum (nodeRing k),
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (gluedRing k)) = 2) ∧
      ¬ Nonempty (gluedRing k ≃ₐ[nodeRing k] (nodeRing k × nodeRing k)) := by
  sorry

end OMA.S_mo_232332

