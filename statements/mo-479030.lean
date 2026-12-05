import Mathlib

open scoped BigOperators

namespace OMA.S_mo_479030

/-- A `G`-torsor over the affine scheme `Spec R`, for a finite constant group `G`.
Equivalently (Chase–Harrison–Rosenberg, Thm. 1.3) a Galois extension `R → A` with group `G`:
`G` acts on `A` by `R`-algebra automorphisms, `R → A` is injective with image the invariants
`A^G`, and there are `x_i, y_i ∈ A` with `∑ x_i * g(y_i) = 1` if `g = 1` and `= 0` otherwise. -/
structure GTorsor (G : Type) [Group G] (R : Type) [CommRing R] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  act : G →* (A ≃ₐ[R] A)
  inj : Function.Injective (algebraMap R A)
  fixed : ∀ a : A, (∀ g : G, act g a = a) → a ∈ Set.range (algebraMap R A)
  galois : ∃ (n : ℕ) (x y : Fin n → A),
    ∑ i, x i * y i = 1 ∧ ∀ g : G, g ≠ 1 → ∑ i, x i * act g (y i) = 0

/-- An object of the classifying stack `BG` over `Spec k` (evaluated on affine test schemes,
which determine the stack): a `k`-algebra `R` together with a `G`-torsor over `Spec R`.
(The ring and algebra structures `X.ring`, `X.alg`, `X.T.ring`, `X.T.alg` are made available
below with `letI` where they are needed.) -/
structure Obj (k : Type) [Field k] (G : Type) [Group G] where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  T : GTorsor G R

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The object over the same affine scheme as `X`, carrying the torsor `T`. -/
def Obj.with (X : Obj k G) (T : letI := X.ring; GTorsor G X.R) : Obj k G :=
  { R := X.R, ring := X.ring, alg := X.alg, T := T }

/-- A morphism `X ⟶ Y` of the category `BG` fibered over affine `k`-schemes: it lies over
`Spec X.R → Spec Y.R`, i.e. over a `k`-algebra map `Y.R → X.R`, and is a `G`-equivariant
algebra map `Y.A → X.A` over it (every such map of `G`-torsors is cartesian). -/
structure Hom (X Y : Obj k G) where
  base : letI := X.ring; letI := X.alg; letI := Y.ring; letI := Y.alg
    Y.R →ₐ[k] X.R
  tot : letI := X.ring; letI := Y.ring; letI := X.T.ring; letI := Y.T.ring
    Y.T.A →+* X.T.A
  comm : letI := X.ring; letI := X.alg; letI := Y.ring; letI := Y.alg
    letI := X.T.ring; letI := X.T.alg; letI := Y.T.ring; letI := Y.T.alg
    ∀ r : Y.R, tot (algebraMap Y.R Y.T.A r) = algebraMap X.R X.T.A (base r)
  equivariant : letI := X.ring; letI := Y.ring
    letI := X.T.ring; letI := X.T.alg; letI := Y.T.ring; letI := Y.T.alg
    ∀ (g : G) (a : Y.T.A), tot (Y.T.act g a) = X.T.act g (tot a)

/-- Identity morphism. -/
def Hom.id (X : Obj k G) : Hom X X :=
  letI := X.ring; letI := X.alg; letI := X.T.ring; letI := X.T.alg
  ⟨AlgHom.id k X.R, RingHom.id X.T.A, fun _ => rfl, fun _ _ => rfl⟩

/-- Composition `X ⟶ Y ⟶ Z` (diagrammatic order). -/
def Hom.comp {X Y Z : Obj k G} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  letI := X.ring; letI := X.alg; letI := Y.ring; letI := Y.alg; letI := Z.ring; letI := Z.alg
  letI := X.T.ring; letI := X.T.alg; letI := Y.T.ring; letI := Y.T.alg
  letI := Z.T.ring; letI := Z.T.alg
  ⟨f.base.comp g.base, f.tot.comp g.tot,
    fun r => by rw [RingHom.comp_apply, g.comm, f.comm, AlgHom.comp_apply],
    fun h a => by rw [RingHom.comp_apply, g.equivariant, f.equivariant, RingHom.comp_apply]⟩

/-- A morphism of stacks `BG → BG` over `Spec k`: a functor between the fibered categories
commuting with the projection to affine `k`-schemes. -/
structure Mor (k : Type) [Field k] (G : Type) [Group G] where
  obj : ∀ X : Obj k G, letI := X.ring; GTorsor G X.R
  map : ∀ {X Y : Obj k G}, Hom X Y → Hom (X.with (obj X)) (Y.with (obj Y))
  map_base : ∀ {X Y : Obj k G} (f : Hom X Y), (map f).base = f.base
  map_id : ∀ X : Obj k G, map (Hom.id X) = Hom.id (X.with (obj X))
  map_comp : ∀ {X Y Z : Obj k G} (f : Hom X Y) (g : Hom Y Z),
    map (Hom.comp f g) = Hom.comp (map f) (map g)

/-- The identity morphism of `BG`. -/
def Mor.id (k : Type) [Field k] (G : Type) [Group G] : Mor k G where
  obj X := X.T
  map f := f
  map_base _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of morphisms of stacks: first `F`, then `F'`. -/
def Mor.comp (F F' : Mor k G) : Mor k G where
  obj X := F'.obj (X.with (F.obj X))
  map f := F'.map (F.map f)
  map_base f := (F'.map_base (F.map f)).trans (F.map_base f)
  map_id X := by rw [F.map_id, F'.map_id]; rfl
  map_comp f g := by rw [F.map_comp, F'.map_comp]; rfl

/-- A 2-isomorphism `F ≅ F'` of morphisms of stacks: a natural isomorphism whose components
lie over identities of the base. -/
structure Iso2 (F F' : Mor k G) where
  hom : ∀ X : Obj k G, Hom (X.with (F.obj X)) (X.with (F'.obj X))
  inv : ∀ X : Obj k G, Hom (X.with (F'.obj X)) (X.with (F.obj X))
  hom_base : ∀ X : Obj k G, letI := X.ring; letI := X.alg; (hom X).base = AlgHom.id k X.R
  inv_base : ∀ X : Obj k G, letI := X.ring; letI := X.alg; (inv X).base = AlgHom.id k X.R
  hom_inv : ∀ X : Obj k G, Hom.comp (hom X) (inv X) = Hom.id _
  inv_hom : ∀ X : Obj k G, Hom.comp (inv X) (hom X) = Hom.id _
  naturality : ∀ {X Y : Obj k G} (f : Hom X Y),
    Hom.comp (F.map f) (hom Y) = Hom.comp (hom X) (F'.map f)

/-- `F` is an automorphism (self-equivalence) of the stack `BG` over `Spec k`. -/
def Mor.IsEquiv (F : Mor k G) : Prop :=
  ∃ F' : Mor k G, Nonempty (Iso2 (F.comp F') (Mor.id k G)) ∧
    Nonempty (Iso2 (F'.comp F) (Mor.id k G))

/-- The torsor obtained by changing the group along `φ` (action `g ↦ act (φ g)`). -/
def GTorsor.twist {R : Type} [CommRing R] (φ : G ≃* G) (T : GTorsor G R) : GTorsor G R :=
  letI := T.ring; letI := T.alg
  { A := T.A
    act := T.act.comp φ.toMonoidHom
    inj := T.inj
    fixed := fun a ha => T.fixed a fun g => by simpa using ha (φ.symm g)
    galois := by
      obtain ⟨n, x, y, h1, h2⟩ := T.galois
      exact ⟨n, x, y, h1, fun g hg =>
        h2 (φ g) fun h => hg (φ.injective (h.trans φ.map_one.symm))⟩ }

/-- The automorphism of `BG` induced by a group automorphism `φ : G ≃* G`. -/
def Mor.induced (k : Type) [Field k] (G : Type) [Group G] (φ : G ≃* G) : Mor k G where
  obj X := letI := X.ring; X.T.twist φ
  map f := ⟨f.base, f.tot, f.comm, fun g a => f.equivariant (φ g) a⟩
  map_base _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Answer: no.** It is not true that for every field `k` of characteristic zero and every
finite abelian group `G`, every automorphism of the classifying stack `BG` over `Spec k` is
(2-isomorphic to one) induced by an automorphism of `G`. (For `k = ℚ`, `G = ℤ/2`, twisting by a
nontrivial `G`-torsor over `ℚ`, e.g. `ℚ(√-3)`, is an automorphism of `BG` sending the trivial
torsor to a nontrivial one, so it is not induced by any automorphism of `G`.) -/
theorem main :
    ¬ ∀ (k : Type) [Field k] [CharZero k] (G : Type) [CommGroup G] [Fintype G]
      (F : Mor k G), F.IsEquiv → ∃ φ : G ≃* G, Nonempty (Iso2 F (Mor.induced k G φ)) := by
  sorry

end OMA.S_mo_479030
