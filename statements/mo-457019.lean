import Mathlib

/-!
# Functors from Leibniz algebras to Lie-Yamaguti algebras

Source: https://mathoverflow.net/questions/457019

Kinyon and Weinstein constructed a functor from the category `Leib_K` of left Leibniz algebras
over a field `K` to the category `LYA_K` of Lie-Yamaguti algebras over `K`, sending `(L, ·)` to
the same `K`-module equipped with `[a, b] = a · b - b · a` and `{a, b, c} = -(a · b) · c`.

We formalize `LeftLeibnizAlgebra K`, `LieYamagutiAlgebra K`, and `kinyonWeinsteinFunctor K`,
and state that there exist additional functors `Leib_K ⥤ LYA_K`:
1. an injective `K`-indexed family `F : K → (LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K)` with
   `F 1 = kinyonWeinsteinFunctor K` and `F 0` not naturally isomorphic to
   `kinyonWeinsteinFunctor K`; and
2. a functor `Q : LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K` (given by the Lie quotient
   modulo the Leibniz square ideal) that is not naturally isomorphic to `F λ` for any `λ : K`.
-/

namespace OMA.S_mo_457019

open CategoryTheory

/-- A left Leibniz algebra over a field `K`: a `K`-vector space equipped with a bilinear
multiplication `mul` satisfying the left Leibniz identity `x · (y · z) = (x · y) · z + y · (x · z)`. -/
structure LeftLeibnizAlgebra (K : Type) [Field K] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module K carrier
  mul : carrier →ₗ[K] carrier →ₗ[K] carrier
  leibniz : ∀ x y z : carrier, mul x (mul y z) = mul (mul x y) z + mul y (mul x z)

namespace LeftLeibnizAlgebra

variable {K : Type} [Field K]

instance : CoeSort (LeftLeibnizAlgebra K) Type := ⟨LeftLeibnizAlgebra.carrier⟩

instance instAddCommGroup (L : LeftLeibnizAlgebra K) : AddCommGroup L.carrier := L.addCommGroup

instance instModule (L : LeftLeibnizAlgebra K) : Module K L.carrier := L.module

/-- Morphism of left Leibniz algebras over `K`. -/
structure Hom (L₁ L₂ : LeftLeibnizAlgebra K) where
  toLinearMap : L₁ →ₗ[K] L₂
  map_mul' : ∀ x y : L₁, toLinearMap (L₁.mul x y) = L₂.mul (toLinearMap x) (toLinearMap y)

instance : Category (LeftLeibnizAlgebra K) where
  Hom := Hom
  id L := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, fun x y => by
    simp [f.map_mul', g.map_mul']⟩

end LeftLeibnizAlgebra

/-- A Lie-Yamaguti algebra over a field `K`: a `K`-vector space equipped with a bilinear
bracket `[·, ·]` and a trilinear product `{·, ·, ·}` satisfying the six defining axioms. -/
structure LieYamagutiAlgebra (K : Type) [Field K] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module K carrier
  bracket : carrier →ₗ[K] carrier →ₗ[K] carrier
  trilinear : carrier →ₗ[K] carrier →ₗ[K] carrier →ₗ[K] carrier
  bracket_self : ∀ a : carrier, bracket a a = 0
  trilinear_self : ∀ a c : carrier, trilinear a a c = 0
  jacobi_cyclic : ∀ a b c : carrier,
    trilinear a b c + bracket (bracket a b) c +
      (trilinear b c a + bracket (bracket b c) a) +
      (trilinear c a b + bracket (bracket c a) b) = 0
  trilinear_cyclic : ∀ a b c d : carrier,
    trilinear (bracket a b) c d + trilinear (bracket b c) a d +
      trilinear (bracket c a) b d = 0
  deriv_bracket : ∀ a b c d : carrier,
    trilinear a b (bracket c d) =
      bracket (trilinear a b c) d + bracket c (trilinear a b d)
  deriv_trilinear : ∀ a b c d e : carrier,
    trilinear a b (trilinear c d e) =
      trilinear (trilinear a b c) d e + trilinear c (trilinear a b d) e +
        trilinear c d (trilinear a b e)

namespace LieYamagutiAlgebra

variable {K : Type} [Field K]

instance : CoeSort (LieYamagutiAlgebra K) Type := ⟨LieYamagutiAlgebra.carrier⟩

instance instAddCommGroup (Y : LieYamagutiAlgebra K) : AddCommGroup Y.carrier := Y.addCommGroup

instance instModule (Y : LieYamagutiAlgebra K) : Module K Y.carrier := Y.module

/-- Morphism of Lie-Yamaguti algebras over `K`. -/
structure Hom (Y₁ Y₂ : LieYamagutiAlgebra K) where
  toLinearMap : Y₁ →ₗ[K] Y₂
  map_bracket' : ∀ a b : Y₁,
    toLinearMap (Y₁.bracket a b) = Y₂.bracket (toLinearMap a) (toLinearMap b)
  map_trilinear' : ∀ a b c : Y₁,
    toLinearMap (Y₁.trilinear a b c) =
      Y₂.trilinear (toLinearMap a) (toLinearMap b) (toLinearMap c)

instance : Category (LieYamagutiAlgebra K) where
  Hom := Hom
  id Y := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ _ => rfl⟩
  comp f g :=
    ⟨g.toLinearMap.comp f.toLinearMap,
      fun a b => by simp [f.map_bracket', g.map_bracket'],
      fun a b c => by simp [f.map_trilinear', g.map_trilinear']⟩

end LieYamagutiAlgebra

/-- Bilinear bracket `[a, b] = a · b - b · a` for the Kinyon-Weinstein Lie-Yamaguti structure
on a left Leibniz algebra `L`. -/
noncomputable def kwBracket {K : Type} [Field K] (L : LeftLeibnizAlgebra K) :
    L →ₗ[K] L →ₗ[K] L where
  toFun a :=
    { toFun := fun b => L.mul a b - L.mul b a
      map_add' := fun b₁ b₂ => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r b => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  map_add' a₁ a₂ := by
    ext b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    abel
  map_smul' r a := by
    ext b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_sub]

/-- Trilinear product `{a, b, c} = -(a · b) · c` for the Kinyon-Weinstein Lie-Yamaguti structure
on a left Leibniz algebra `L`. -/
noncomputable def kwTrilinear {K : Type} [Field K] (L : LeftLeibnizAlgebra K) :
    L →ₗ[K] L →ₗ[K] L →ₗ[K] L where
  toFun a :=
    { toFun := fun b => -(L.mul (L.mul a b))
      map_add' := fun b₁ b₂ => by
        ext c
        simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, neg_add]
      map_smul' := fun r b => by
        ext c
        simp only [map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
          RingHom.id_apply, smul_neg] }
  map_add' a₁ a₂ := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, map_add,
      LinearMap.add_apply, neg_add]
  map_smul' r a := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply, smul_neg]

/-- Object map of the Kinyon-Weinstein functor: the Lie-Yamaguti algebra associated to a left
Leibniz algebra `L`. -/
noncomputable def kwObj {K : Type} [Field K] (L : LeftLeibnizAlgebra K) :
    LieYamagutiAlgebra K where
  carrier := L
  addCommGroup := L.addCommGroup
  module := L.module
  bracket := kwBracket L
  trilinear := kwTrilinear L
  bracket_self := fun a => sub_self (L.mul a a)
  trilinear_self := fun a c => by
    dsimp [kwTrilinear]
    have h := add_eq_right.mp (L.leibniz a a c).symm
    rw [h, neg_zero]
  jacobi_cyclic := fun a b c => by
    dsimp [kwTrilinear, kwBracket]
    have hself (x z : L) : L.mul (L.mul x x) z = 0 := add_eq_right.mp (L.leibniz x x z).symm
    have hcomm (x y z : L) : L.mul (L.mul y x) z = -L.mul (L.mul x y) z := by
      have h := hself (x + y) z
      simp only [map_add, LinearMap.add_apply, hself x z, hself y z, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hk (x y z : L) : L.mul (L.mul x y - L.mul y x) z = 2 • L.mul (L.mul x y) z := by
      rw [map_sub, LinearMap.sub_apply, hcomm x y z, sub_neg_eq_add, two_nsmul]
    rw [hk a b c, hk b c a, hk c a b]
    simp only [map_sub, two_nsmul]
    rw [L.leibniz a b c, L.leibniz b c a, L.leibniz c a b]
    abel
  trilinear_cyclic := fun a b c d => by
    dsimp [kwTrilinear, kwBracket]
    have hself (x z : L) : L.mul (L.mul x x) z = 0 := add_eq_right.mp (L.leibniz x x z).symm
    have hcomm (x y z : L) : L.mul (L.mul y x) z = -L.mul (L.mul x y) z := by
      have h := hself (x + y) z
      simp only [map_add, LinearMap.add_apply, hself x z, hself y z, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hk (x y z w : L) :
        L.mul (L.mul (L.mul x y - L.mul y x) z) w =
          2 • L.mul (L.mul (L.mul x y) z) w := by
      rw [map_sub, LinearMap.sub_apply, hcomm x y z, sub_neg_eq_add, map_add,
        LinearMap.add_apply, two_nsmul]
    have hid (x y z w : L) :
        L.mul (L.mul (L.mul x y) z) w =
          L.mul (L.mul x y) (L.mul z w) - L.mul z (L.mul (L.mul x y) w) :=
      eq_sub_of_add_eq (L.leibniz (L.mul x y) z w).symm
    have hid2 (x y w : L) :
        L.mul (L.mul x y) w = L.mul x (L.mul y w) - L.mul y (L.mul x w) :=
      eq_sub_of_add_eq (L.leibniz x y w).symm
    rw [hk a b c d, hk b c a d, hk c a b d, hid a b c d, hid b c a d, hid c a b d]
    simp only [hid2, map_sub, two_nsmul]
    abel
  deriv_bracket := fun a b c d => by
    dsimp [kwTrilinear, kwBracket]
    simp only [map_sub, map_neg, LinearMap.neg_apply]
    rw [L.leibniz (L.mul a b) c d, L.leibniz (L.mul a b) d c]
    abel
  deriv_trilinear := fun a b c d e => by
    have h1 : kwTrilinear L a b (kwTrilinear L c d e) =
        L.mul (L.mul a b) (L.mul (L.mul c d) e) := by
      dsimp [kwTrilinear]
      rw [map_neg, neg_neg]
    have h2 : kwTrilinear L (kwTrilinear L a b c) d e =
        L.mul (L.mul (L.mul (L.mul a b) c) d) e := by
      dsimp [kwTrilinear]
      rw [map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, neg_neg]
    have h3 : kwTrilinear L c (kwTrilinear L a b d) e =
        L.mul (L.mul c (L.mul (L.mul a b) d)) e := by
      dsimp [kwTrilinear]
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    have h4 : kwTrilinear L c d (kwTrilinear L a b e) =
        L.mul (L.mul c d) (L.mul (L.mul a b) e) := by
      dsimp [kwTrilinear]
      rw [map_neg, neg_neg]
    rw [h1, h2, h3, h4, L.leibniz (L.mul a b) (L.mul c d) e, L.leibniz (L.mul a b) c d,
      map_add, LinearMap.add_apply]

/-- The Kinyon-Weinstein functor `Leib_K ⥤ LYA_K`, equipping `(L, ·)` with `[a, b] = a · b - b · a`
and `{a, b, c} = -(a · b) · c`. -/
noncomputable def kinyonWeinsteinFunctor (K : Type) [Field K] :
    LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K where
  obj := kwObj
  map {X Y} f :=
    { toLinearMap := f.toLinearMap
      map_bracket' := fun a b => by
        let a' : X.carrier := a
        let b' : X.carrier := b
        change f.toLinearMap (X.mul a' b' - X.mul b' a') =
          Y.mul (f.toLinearMap a') (f.toLinearMap b') -
            Y.mul (f.toLinearMap b') (f.toLinearMap a')
        rw [map_sub, f.map_mul', f.map_mul']
      map_trilinear' := fun a b c => by
        let a' : X.carrier := a
        let b' : X.carrier := b
        let c' : X.carrier := c
        change f.toLinearMap (-(X.mul (X.mul a' b') c')) =
          -(Y.mul (Y.mul (f.toLinearMap a') (f.toLinearMap b')) (f.toLinearMap c'))
        rw [map_neg, f.map_mul', f.map_mul'] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- There exist functors `LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K` other than the
Kinyon-Weinstein functor: a `K`-indexed injective family `F` extending `F 1 = kinyonWeinsteinFunctor K`
with `F 0` not naturally isomorphic to `kinyonWeinsteinFunctor K`, as well as a Lie-quotient
functor `Q` not naturally isomorphic to any `F λ`. -/
theorem main :
    ∀ (K : Type) [Field K],
      ∃ (F : K → (LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K))
        (Q : LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K),
        F 1 = kinyonWeinsteinFunctor K ∧
        Function.Injective F ∧
        IsEmpty (F 0 ≅ kinyonWeinsteinFunctor K) ∧
        (∀ lam : K, IsEmpty (Q ≅ F lam)) := by
  sorry

end OMA.S_mo_457019
