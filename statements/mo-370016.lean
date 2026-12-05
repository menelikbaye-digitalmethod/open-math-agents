import Mathlib

/-!
# Cone of a morphism of complexes concentrated in degrees 0 and 1

Source: https://mathoverflow.net/questions/370016

Let `R` be a ring and let `h : [A → B] → [A' → B']` be a morphism of two-term cochain
complexes of `R`-modules concentrated in degrees `0` and `1`, given by `f : A ⟶ A'` in
degree `0` and `g : B ⟶ B'` in degree `1` commuting with the differentials (`u ≫ g = f ≫ u'`).
If `f` and `g` are injective, then there is a quasi-isomorphism from the mapping cone of `h`
to the two-term complex `[coker(f) → coker(g)]`. Conversely, injectivity cannot be dropped:
without injectivity of `f` and `g`, the mapping cone need not be quasi-isomorphic to
`[coker(f) → coker(g)]`.
-/

namespace OMA.S_mo_370016

open CategoryTheory Limits ZeroObject

/-- Underlying graded object of a two-term cochain complex concentrated in degrees `0` and `1`. -/
noncomputable def twoTermX {R : Type} [Ring R] (A B : ModuleCat.{0} R) : ℤ → ModuleCat.{0} R
  | 0 => A
  | 1 => B
  | _ => 0

/-- The two-term cochain complex `[A →[u] B]` in `ModuleCat R`, with `A` in degree `0`,
`B` in degree `1`, and `0` in all other degrees. -/
noncomputable def twoTermComplex {R : Type} [Ring R] {A B : ModuleCat.{0} R} (u : A ⟶ B) :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X := twoTermX A B
  d
    | 0, 1 => u
    | _, _ => 0
  shape i j hij := by
    match i, j with
    | 0, 1 => exact absurd rfl hij
    | 0, Int.ofNat 0 => rfl
    | 0, Int.ofNat (_ + 2) => rfl
    | 0, Int.negSucc _ => rfl
    | Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc _, _ => rfl
  d_comp_d' i j k hij hjk := by
    obtain rfl : j = i + 1 := hij.symm
    obtain rfl : k = i + 1 + 1 := hjk.symm
    match i with
    | 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0 =>
      rw [show Int.negSucc 0 + 1 = (0 : ℤ) from rfl, show (0 : ℤ) + 1 = (1 : ℤ) from rfl]
      change 0 ≫ u = 0
      simp
    | Int.negSucc (_ + 1) => rfl

/-- The morphism `twoTermComplex u ⟶ twoTermComplex u'` induced by a commuting square
`u ≫ g = f ≫ u'`. -/
noncomputable def twoTermHom {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u') :
    twoTermComplex u ⟶ twoTermComplex u' where
  f
    | 0 => f
    | 1 => g
    | _ => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    match i with
    | 0 => exact hcomm.symm
    | Int.ofNat 1 =>
      rw [show Int.ofNat 1 + 1 = (2 : ℤ) from rfl]
      change g ≫ 0 = 0 ≫ 0
      simp
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc 0 =>
      rw [show Int.negSucc 0 + 1 = (0 : ℤ) from rfl]
      change 0 ≫ 0 = 0 ≫ f
      simp
    | Int.negSucc (_ + 1) => rfl

/-- The induced differential `cokernel f ⟶ cokernel g` on cokernels. -/
noncomputable def cokerDifferential {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u') :
    Limits.cokernel f ⟶ Limits.cokernel g :=
  Limits.cokernel.desc f (u' ≫ Limits.cokernel.π g) (by
    rw [← Category.assoc, ← hcomm, Category.assoc, Limits.cokernel.condition, Limits.comp_zero])

/-- If `f` and `g` are injective, the mapping cone of `h : [A → B] → [A' → B']` is
quasi-isomorphic to `[coker(f) → coker(g)]`; without injectivity, there exist examples
where the mapping cone and cokernel complex have non-isomorphic homology. -/
theorem main :
    (∀ (R : Type) [Ring R] (A A' B B' : ModuleCat.{0} R)
      (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
      (hcomm : u ≫ g = f ≫ u'),
      Function.Injective f → Function.Injective g →
      ∃ φ : CochainComplex.mappingCone (twoTermHom hcomm) ⟶
          twoTermComplex (cokerDifferential hcomm),
        QuasiIso φ) ∧
    (∃ (R : Type) (_ : Ring R) (A A' B B' : ModuleCat.{0} R)
      (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
      (hcomm : u ≫ g = f ≫ u'),
      ∃ i : ℤ, ¬ Nonempty
        ((CochainComplex.mappingCone (twoTermHom hcomm)).homology i ≅
          (twoTermComplex (cokerDifferential hcomm)).homology i)) := by
  sorry

end OMA.S_mo_370016
