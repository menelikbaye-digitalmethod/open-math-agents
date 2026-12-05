import Mathlib

/-!
# Unramified strengthening of Suslin's rigidity argument

Source: https://mathoverflow.net/questions/175931 (Matthias Wendt, 2014-07-12; CC BY-SA).
Credit: @Toolbloxindex

Let $k$ be algebraically closed, $C$ a smooth projective curve over $k$, $i$ a K-theory degree, and $\ell$ a prime different from the characteristic of $k$. For any class of $K_i(k(C),\mathbb{Z}/\ell)$ in the image of $K_i(C,\mathbb{Z}/\ell)$, Wendt asks, “Is it true that the class becomes constant in $K_i(L,\mathbb{Z}/\ell)$, where $L$ is the maximal unramified extension of $k(C)$?” Constant means in the image of the scalar extension from $K_i(k,\mathbb{Z}/\ell)$.

Conventions: The base is a Mathlib field with `IsAlgClosed`. The curve is an integral Mathlib scheme of Krull dimension one with a smooth morphism to `Spec k` that factors as a closed immersion into a finite-dimensional projective space over `k` followed by its structure morphism. Projective space uses `Proj` with the total-degree grading on the multivariate polynomial ring in `n+1` variables. The function field is the stalk at the generic point. The maximal unramified extension is the compositum, inside Mathlib's algebraic closure of the function field, of the subextensions arising from integral finite étale covers of the whole curve. Degrees and coefficient primes are natural numbers, with degree zero included and characteristic zero represented by `ringChar k = 0`. The connective algebraic K-theory of a scheme uses the exact category of finite locally free sheaves of modules with short exact sequences of sheaves. The second delooping is the Mathlib geometric realization of the diagonal of the three simplicial directions in the nerve of isomorphisms of the double Waldhausen S-construction. Finite-coefficient classes in degree `i` are homotopy classes of maps from the Moore space with cells in dimensions `i+1` and `i+2` and attaching degree `ℓ` into that simply connected delooping. Pullback on classes is induced by Mathlib's pullback of sheaves of modules, applied to each exact diagram. The map from the constants uses the composite to `Spec k`.

Not stated here: Suslin's rigidity over the algebraic closure, the separate requests for examples or explanations, the Coombes computations and conjecture, the suggestions involving Jacobians and motives, the étale comparison question, and the comments on other settings and Brauer classes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace OMA.S_mo_175931

noncomputable section

/-- Two interval indices and a nerve index for the double S-construction. -/
def Grid (n : ℕ) :=
  {p : (Fin (n + 1) × Fin (n + 1)) × (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) //
    p.1.1 ≤ p.1.2 ∧ p.2.1.1 ≤ p.2.1.2}

/-- The grid is ordered coordinatewise. -/
instance (n : ℕ) : Preorder (Grid n) :=
  inferInstanceAs (Preorder {p : (Fin (n + 1) × Fin (n + 1)) ×
    (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) //
    p.1.1 ≤ p.1.2 ∧ p.2.1.1 ≤ p.2.1.2})

/-- The point indexed by intervals `[a,b]`, `[c,d]` and nerve vertex `t`. -/
def Grid.at (n : ℕ) (a b c d t : Fin (n + 1)) (hab : a ≤ b) (hcd : c ≤ d) :
    Grid n := ⟨((a,b), (c,d), t), hab, hcd⟩

/-- Coordinatewise action of an order-preserving map on the grid. -/
def Grid.map {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) : Grid n →o Grid m where
  toFun p := Grid.at m (f p.val.1.1) (f p.val.1.2) (f p.val.2.1.1) (f p.val.2.1.2)
    (f p.val.2.2) (f.monotone p.property.1) (f.monotone p.property.2)
  monotone' := fun _ _ h =>
    ⟨⟨f.monotone h.1.1, f.monotone h.1.2⟩, ⟨f.monotone h.2.1.1,
      f.monotone h.2.1.2⟩, f.monotone h.2.2⟩

/-- The short sequence of objects at three comparable indices is short exact. -/
def Grid.shortExact {n : ℕ} {X : Scheme.{u}} (D : Grid n ⥤ X.Modules)
    (p q r : Grid n) (hpq : p ≤ q) (hqr : q ≤ r) : Prop :=
  ∃ h : D.map (homOfLE hpq) ≫ D.map (homOfLE hqr) = 0,
    (ShortComplex.mk _ _ h).ShortExact

/-- A diagonal simplex of the nerve of isomorphisms in the double S-construction
on finite locally free modules with their sheaf exact structure. -/
structure IsKSimplex {n : ℕ} {X : Scheme.{u}} (D : Grid n ⥤ X.Modules) : Prop where
  locallyFree (p : Grid n) : (D.obj p).IsLocallyFree
  finiteType (p : Grid n) : (D.obj p).IsFiniteType
  zeroDiagonal (a b c d t : Fin (n + 1)) (hab : a ≤ b) (hcd : c ≤ d) :
    (a = b ∨ c = d) → IsZero (D.obj (Grid.at n a b c d t hab hcd))
  firstExact (a b c d e t : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) :
    Grid.shortExact D
      (Grid.at n a b d e t hab hde)
      (Grid.at n a c d e t (hab.trans hbc) hde)
      (Grid.at n b c d e t hbc hde)
      ⟨⟨le_rfl, hbc⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
      ⟨⟨hab, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
  secondExact (a b c d e t : Fin (n + 1)) (hab : a ≤ b) (hcd : c ≤ d) (hde : d ≤ e) :
    Grid.shortExact D
      (Grid.at n a b c d t hab hcd)
      (Grid.at n a b c e t hab (hcd.trans hde))
      (Grid.at n a b d e t hab hde)
      ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, hde⟩, le_rfl⟩
      ⟨⟨le_rfl, le_rfl⟩, ⟨hcd, le_rfl⟩, le_rfl⟩
  nerveIso (a b c d s t : Fin (n + 1)) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t) :
    IsIso (D.map (homOfLE
      (show Grid.at n a b c d s hab hcd ≤ Grid.at n a b c d t hab hcd from
        ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, hst⟩)))

/-- Restrict a double S-construction simplex along an ordinal map. -/
def restrictSimplex {X : Scheme.{u}} {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1))
    (D : { D : Grid m ⥤ X.Modules // IsKSimplex D }) :
    { D : Grid n ⥤ X.Modules // IsKSimplex D } :=
  ⟨(Grid.map f).monotone.functor ⋙ D.val, {
    locallyFree := fun p => D.property.locallyFree (Grid.map f p)
    finiteType := fun p => D.property.finiteType (Grid.map f p)
    zeroDiagonal := fun a b c d t hab hcd h =>
      D.property.zeroDiagonal (f a) (f b) (f c) (f d) (f t) (f.monotone hab) (f.monotone hcd)
        (h.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h)))
    firstExact := fun a b c d e t hab hbc hde =>
      D.property.firstExact (f a) (f b) (f c) (f d) (f e) (f t)
        (f.monotone hab) (f.monotone hbc) (f.monotone hde)
    secondExact := fun a b c d e t hab hcd hde =>
      D.property.secondExact (f a) (f b) (f c) (f d) (f e) (f t)
        (f.monotone hab) (f.monotone hcd) (f.monotone hde)
    nerveIso := fun a b c d s t hab hcd hst =>
      D.property.nerveIso (f a) (f b) (f c) (f d) (f s) (f t)
        (f.monotone hab) (f.monotone hcd) (f.monotone hst)
  }⟩

/-- The simplicial set obtained by taking the diagonal of the three simplicial
indices in the nerve of isomorphisms of the double Waldhausen S-construction. -/
def kSSet (X : Scheme.{u}) : SSet.{u+1} where
  obj n := { D : Grid n.unop.len ⥤ X.Modules // IsKSimplex D }
  map f := ↾(restrictSimplex f.unop.toOrderHom)
  map_id n := by
    ext : 2
    funext D
    apply Subtype.ext
    apply CategoryTheory.Functor.hext
    · intro p
      rfl
    · intro p q f
      rfl
  map_comp f g := by
    ext : 2
    funext D
    apply Subtype.ext
    apply CategoryTheory.Functor.hext
    · intro p
      rfl
    · intro p q f
      rfl

/-- A cube of positive dimension `i+1`. -/
abbrev Cube (i : ℕ) := Fin (i + 1) → unitInterval

/-- The set-theoretic degree-`ℓ` formula on the first coordinate of the cube.
It descends to a continuous map after the cube boundary is collapsed. -/
def foldCube (i ℓ : ℕ) (x : Cube i) : Cube i :=
  Function.update x 0 ⟨Int.fract ((ℓ : ℝ) * (x 0 : ℝ)),
    Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The boundary of a cube consists of the faces with a coordinate at an endpoint. -/
def OnBoundary {i : ℕ} (x : Cube i) : Prop :=
  ∃ j, x j = 0 ∨ x j = 1

/-- The points collapsed to the basepoint in the cube-and-cone model of the Moore space. -/
def Collapsed {i : ℕ} : Cube i ⊕ (Cube i × unitInterval) → Prop
  | .inl x => OnBoundary x
  | .inr (x, t) => OnBoundary x ∨ t = 1

/-- Identifications for the mapping cone of the degree-`ℓ` map of the
`(i+1)`-sphere, written on the disjoint union of the cube and its cone cylinder. -/
inductive MooreGlue (i ℓ : ℕ) : Cube i ⊕ (Cube i × unitInterval) →
    Cube i ⊕ (Cube i × unitInterval) → Prop
  | collapse {x y} : Collapsed x → Collapsed y → MooreGlue i ℓ x y
  | attach (x : Cube i) : MooreGlue i ℓ (.inr (x, 0)) (.inl (foldCube i ℓ x))

/-- The Moore space with cells in dimensions `i+1` and `i+2` and attaching degree `ℓ`. -/
def MooreSpace (i ℓ : ℕ) := Quot (MooreGlue i ℓ)

/-- The quotient topology on the cube-and-cone model. -/
instance (i ℓ : ℕ) : TopologicalSpace (MooreSpace i ℓ) :=
  TopologicalSpace.coinduced (Quot.mk (MooreGlue i ℓ)) inferInstance

/-- The second K-theory delooping, obtained by realizing the diagonal nerve. -/
abbrev kSpace (X : Scheme.{u}) := SSet.toTop.obj (kSSet X)

/-- Classes with coefficients in `ℤ/ℓ`, represented as homotopy classes of maps
from the Moore space to the second connective K-theory delooping. -/
def KClass (X : Scheme.{u}) (i ℓ : ℕ) :=
  Quot (ContinuousMap.Homotopic (X := MooreSpace i ℓ) (Y := kSpace X))

/-- The simplicial map on K-theory diagrams induced by pullback of sheaves. -/
def IsKPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (η : kSSet Y ⟶ kSSet X) : Prop :=
  ∀ n (D : (kSSet Y).obj n),
    (η.app n D).val = D.val ⋙ Scheme.Modules.pullback f

/-- The target class is the pullback of the source class along the given scheme morphism. -/
def PullsBack {X Y : Scheme.{u}} (f : X ⟶ Y) {i ℓ : ℕ}
    (a : KClass Y i ℓ) (b : KClass X i ℓ) : Prop :=
  ∃ η : kSSet Y ⟶ kSSet X, IsKPullback f η ∧
    ∃ h : C(MooreSpace i ℓ, kSpace Y),
      Quot.mk _ h = a ∧
      Quot.mk _ ((SSet.toTop.map η).hom.comp h) = b

/-- The total-degree grading used to form projective space. -/
local instance (k : Type u) [Field k] (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

/-- The degree-zero structure morphism of projective `n`-space over `k`. -/
def projectiveStructure (k : Type u) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _))

/-- A morphism to the base field is projective if it is the restriction of the
structure morphism of a finite-dimensional projective space to a closed subscheme. -/
def ProjectiveOver {k : Type u} [Field k] {C : Scheme.{u}}
    (s : C ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ n : ℕ, ∃ j : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
    IsClosedImmersion j ∧ j ≫ projectiveStructure k n = s

/-- The inclusion of the generic point as the spectrum of the function field. -/
def genericInclusion (X : Scheme.{u}) [IsIntegral X] : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The map on spectra induced by inclusion into an algebraic extension of the function field. -/
def extensionSpec (C : Scheme.{u}) [IsIntegral C]
    (E : IntermediateField C.functionField (AlgebraicClosure C.functionField)) :
    Spec (CommRingCat.of E) ⟶ Spec C.functionField :=
  Spec.map (CommRingCat.ofHom (algebraMap C.functionField E))

/-- The subextension is the function field of an integral finite étale cover of
the curve, with the specified embedding of function fields over the base curve. -/
def UnramifiedSubextension (C : Scheme.{u}) [IsIntegral C]
    (E : IntermediateField C.functionField (AlgebraicClosure C.functionField)) : Prop :=
  ∃ (D : Scheme.{u}) (_ : IsIntegral D) (g : D ⟶ C), IsFinite g ∧ Etale g ∧
    ∃ e : Spec (CommRingCat.of E) ≅ Spec D.functionField,
      e.hom ≫ genericInclusion D ≫ g = extensionSpec C E ≫ genericInclusion C

/-- The maximal unramified extension inside the chosen algebraic closure, as the
compositum of the function fields of the integral finite étale covers. -/
noncomputable def maximalUnramified (C : Scheme.{u}) [IsIntegral C] :
    IntermediateField C.functionField (AlgebraicClosure C.functionField) :=
  sSup {E | UnramifiedSubextension C E}

end

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (C : Scheme.{u}) [IsIntegral C] (s : C ⟶ Spec (CommRingCat.of k)),
      (Smooth s → ProjectiveOver s → topologicalKrullDim C = 1 →
        ∀ (i ℓ : ℕ), (ℓ.Prime → ℓ ≠ ringChar k →
          ∀ x : KClass (Spec C.functionField) i ℓ,
            ((∃ a : KClass C i ℓ, PullsBack (genericInclusion C) a x) →
              let L := maximalUnramified C
              let p := extensionSpec C L
              ∃ (b : KClass (Spec (CommRingCat.of k)) i ℓ)
                (y : KClass (Spec (CommRingCat.of L)) i ℓ),
                PullsBack p x y ∧ PullsBack (p ≫ genericInclusion C ≫ s) b y))) := by
  sorry

end OMA.S_mo_175931
