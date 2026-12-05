import Mathlib

/-!
# MathOverflow 123694

Source: https://mathoverflow.net/questions/123694

Let `X` be an affine scheme of finite type over `ℂ`, and let
`ℤ[X(ℂ)]` be the free abelian group on the set of complex points of
`X`. Can the elements of `ℤ[X(ℂ)]` be identified with the complex
points of an ind-scheme `𝒳` over `ℂ`, in such a way that the natural
map `(Xⁿ × Xᵐ)(ℂ) → ℤ[X(ℂ)]` sending `(x₁,…,xₙ, y₁,…,yₘ)` to
`∑ xᵢ - ∑ yⱼ` lifts to a morphism `Xⁿ × Xᵐ → 𝒳`?

The post sketches a construction via degree-zero sums and successive
quotients `Yₙ` of `Xⁿ × Xⁿ`, but does not decide whether it works.
There are no answers or comments.

An ind-scheme over `ℂ` is formalized as a sequence of schemes over
`ℂ` with closed immersions as transition maps. The products `Xⁿ` are
fibered products over `Spec ℂ`. Complex points are morphisms from
`Spec ℂ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_123694

/-- The base scheme `Spec ℂ`. -/
noncomputable def CSpec : Scheme :=
  Spec (CommRingCat.of ℂ)

/-- Complex points of a scheme, as morphisms from `Spec ℂ`. -/
abbrev SchemeCPoints (X : Scheme) : Type _ :=
  CSpec ⟶ X

/-- The free abelian group on the complex points of `X`. -/
abbrev FreeAbCPoints (X : Scheme) :=
  SchemeCPoints X →₀ ℤ

/-- A sequential ind-scheme over `ℂ`. -/
structure IndSchemeOverC where
  obj : ℕ → Scheme
  map : ∀ n, obj n ⟶ obj (n + 1)
  isClosedImmersion : ∀ n, IsClosedImmersion (map n)
  structureMap : ∀ n, obj n ⟶ CSpec
  w : ∀ n, map n ≫ structureMap (n + 1) = structureMap n

/-- The transition morphism from stage `n` to stage `n + k`. -/
noncomputable def IndSchemeOverC.trans (𝒳 : IndSchemeOverC) (n : ℕ) :
    ∀ k : ℕ, 𝒳.obj n ⟶ 𝒳.obj (n + k)
  | 0 => 𝟙 _
  | k + 1 => 𝒳.trans n k ≫ 𝒳.map (n + k)

/-- Transition from stage `n` to a later stage `m`. -/
noncomputable def IndSchemeOverC.transLE (𝒳 : IndSchemeOverC)
    {n m : ℕ} (h : n ≤ m) : 𝒳.obj n ⟶ 𝒳.obj m :=
  𝒳.trans n (m - n) ≫ eqToHom (by rw [Nat.add_sub_of_le h])

/-- Complex points of an ind-scheme, as points of some finite stage,
identified along the transition maps. -/
def IndSchemeOverC.CPoints (𝒳 : IndSchemeOverC) : Type _ :=
  Quot (fun (a b : Σ n, SchemeCPoints (𝒳.obj n)) =>
    ∃ (N : ℕ) (hA : a.1 ≤ N) (hB : b.1 ≤ N),
      a.2 ≫ 𝒳.transLE hA = b.2 ≫ 𝒳.transLE hB)

/-- A morphism from a scheme `Z` over `ℂ` to an ind-scheme, given by
a morphism to some finite stage. -/
def IndSchemeOverC.HomFrom (𝒳 : IndSchemeOverC) (Z : Scheme)
    (sZ : Z ⟶ CSpec) : Type _ :=
  Σ n : ℕ, {f : Z ⟶ 𝒳.obj n // f ≫ 𝒳.structureMap n = sZ}

/-- The `n`-fold fibered product of `X` over `Spec ℂ`, together with
its structure map. -/
noncomputable def fiberPow {X : Scheme} (sX : X ⟶ CSpec) : ℕ → Σ Z : Scheme, Z ⟶ CSpec
  | 0 => ⟨CSpec, 𝟙 CSpec⟩
  | n + 1 =>
    ⟨pullback (fiberPow sX n).2 sX,
      pullback.fst (fiberPow sX n).2 sX ≫ (fiberPow sX n).2⟩

/-- The `i`-th factor projection from the `n`-fold fibered product
to `X`. The recursive product appends a new factor on the right, so
`Fin.cases` sends `0` to that last factor. -/
noncomputable def fiberPowProj {X : Scheme} (sX : X ⟶ CSpec) : ∀ (n : ℕ) (i : Fin n),
    (fiberPow sX n).1 ⟶ X
  | n + 1, i =>
    Fin.cases
      (pullback.snd (fiberPow sX n).2 sX)
      (fun j => pullback.fst (fiberPow sX n).2 sX ≫ fiberPowProj sX n j)
      i

/-- The scheme `Xⁿ ×_{Spec ℂ} Xᵐ`. -/
noncomputable def fiberPowProd {X : Scheme} (sX : X ⟶ CSpec) (n m : ℕ) : Scheme :=
  pullback (fiberPow sX n).2 (fiberPow sX m).2

/-- The structure map of `Xⁿ × Xᵐ` to `Spec ℂ`. -/
noncomputable def fiberPowProdStructure {X : Scheme} (sX : X ⟶ CSpec) (n m : ℕ) :
    fiberPowProd sX n m ⟶ CSpec :=
  pullback.fst (fiberPow sX n).2 (fiberPow sX m).2 ≫ (fiberPow sX n).2

/-- The natural map `(Xⁿ × Xᵐ)(ℂ) → ℤ[X(ℂ)]`, sending a tuple of
points to the formal difference of their sums. -/
noncomputable def naturalFreeAb {X : Scheme} (sX : X ⟶ CSpec) (n m : ℕ)
    (p : SchemeCPoints (fiberPowProd sX n m)) : FreeAbCPoints X :=
  (∑ i : Fin n,
      Finsupp.single
        (p ≫ pullback.fst (fiberPow sX n).2 (fiberPow sX m).2 ≫
          fiberPowProj sX n i)
        (1 : ℤ)) -
    (∑ j : Fin m,
      Finsupp.single
        (p ≫ pullback.snd (fiberPow sX n).2 (fiberPow sX m).2 ≫
          fiberPowProj sX m j)
        (1 : ℤ))

/-- The class of a stage-`n` point in the complex points of an
ind-scheme. -/
def IndSchemeOverC.mkPoint (𝒳 : IndSchemeOverC) (n : ℕ)
    (p : SchemeCPoints (𝒳.obj n)) : 𝒳.CPoints :=
  Quot.mk _ ⟨n, p⟩

/-- An affine scheme of finite type over `ℂ` has an ind-scheme whose
complex points identify with the free abelian group on `X(ℂ)`, in
such a way that the natural maps from `Xⁿ × Xᵐ` lift. -/
theorem main :
    ∀ (X : Scheme) (sX : X ⟶ CSpec),
      IsAffine X → LocallyOfFiniteType sX → QuasiCompact sX →
        ∃ (𝒳 : IndSchemeOverC),
          ∃ (e : 𝒳.CPoints ≃ FreeAbCPoints X),
            ∀ (n m : ℕ),
              ∃ (φ : 𝒳.HomFrom (fiberPowProd sX n m)
                  (fiberPowProdStructure sX n m)),
                ∀ (p : SchemeCPoints (fiberPowProd sX n m)),
                  e (𝒳.mkPoint φ.1 (p ≫ φ.2.1)) = naturalFreeAb sX n m p := by
  sorry

end OMA.S_mo_123694
