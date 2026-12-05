import Mathlib

/-!
# mo-120261: characteristic polynomial of an endomorphism of an O_X-module

Source: https://mathoverflow.net/questions/120261

Question. Let `X` be a smooth projective variety over a field `k`, `E` an `O_X`-module and
`f ∈ End_{O_X}(E)`. What does the characteristic polynomial of `f` mean, where do its
coefficients live, and are they in `k`?

Answer formalized. The characteristic polynomial makes sense when `E` is locally free of
finite rank `r`. On a trivialising open cover `U i` of `X` one has `E|U i ≅ O^r`, the
endomorphism `f` is an `r × r` matrix `A i` with entries in `Γ(X, U i)`, and on an overlap
`U i ⊓ U j` the two local matrices are conjugate by the transition matrix
`g i j ∈ GL_r(Γ(X, U i ⊓ U j))`. Then:

1. For every scheme `X` the local characteristic polynomials of the `A i` glue to a unique
   polynomial with coefficients in `Γ(X, ⊤) = H^0(X, O_X)`; so the coefficients are global
   regular functions on `X`.
2. If `X` is integral and proper over an algebraically closed field `k` (for instance a smooth
   projective variety), the coefficients are constants: there is `p ∈ k[t]` whose image in
   `Γ(X, U i)[t]` is the characteristic polynomial of `A i` for every `i`. So yes, they are
   in `k`.

Formalized: a locally free sheaf of rank `r` with an endomorphism is given by its local data
(structure `LocalEndo`): an open cover, the local matrices of the endomorphism, invertible
transition matrices on overlaps, and the relation `A j = g i j * A i * (g i j)⁻¹` on
`U i ⊓ U j`. The cocycle condition on the transition matrices is not needed and not assumed,
which only makes the statement more general. In part 2, projective is weakened to proper and
smooth plus connected to integral; the constants `k → Γ(X, U)` are induced by the structure
morphism `π : X ⟶ Spec k`.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace OMA.S_mo_120261

/-- Restriction of sections of the structure sheaf from `U` to an open `V ≤ U`. -/
noncomputable def res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- The constants: the ring map `k → Γ(X, U)` induced by a structure morphism
`π : X ⟶ Spec k`. -/
noncomputable def const {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  (res (le_top : U ≤ ⊤)).comp (π.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

/-- A locally free sheaf of rank `r` on `X` with an endomorphism, given by local data: an open
cover `U` on which the sheaf is trivial, the matrix `A i` of the endomorphism on `U i`, and
invertible transition matrices `g i j` on `U i ⊓ U j` relating the two local matrices. -/
structure LocalEndo (X : Scheme.{u}) (r : ℕ) where
  ι : Type u
  U : ι → X.Opens
  covers : ⨆ i, U i = ⊤
  A : ∀ i, Matrix (Fin r) (Fin r) Γ(X, U i)
  g : ∀ i j, (Matrix (Fin r) (Fin r) Γ(X, U i ⊓ U j))ˣ
  compat : ∀ i j, (A j).map (res inf_le_right) =
    (g i j).val * (A i).map (res inf_le_left) * (g i j)⁻¹.val

/-- (1) The characteristic polynomial of the endomorphism is a well defined polynomial with
coefficients in `Γ(X, ⊤)`; (2) if `X` is integral and proper over an algebraically closed
field `k`, its coefficients are constants from `k`. -/
theorem main :
    (∀ (X : Scheme.{u}) (r : ℕ) (E : LocalEndo X r),
      ∃! P : Polynomial Γ(X, ⊤), ∀ i, P.map (res (le_top : E.U i ≤ ⊤)) = (E.A i).charpoly) ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
      (π : X ⟶ Spec (CommRingCat.of k)) [IsProper π] (r : ℕ) (E : LocalEndo X r),
      ∃ p : Polynomial k, ∀ i, p.map (const π (E.U i)) = (E.A i).charpoly) := by
  sorry

end OMA.S_mo_120261
