import Mathlib

/-!
# MathOverflow 358820

Source: https://mathoverflow.net/questions/358820

The functors `R ↦ GL(R((h)))` and `R ↦ PGL(R((h)))` are sheaves in the
Zariski topology. The question is whether the natural map of sheaves
`GL(R((h))) → PGL(R((h)))` is Zariski-surjective: for every commutative
ring `R` and every class in `PGL_n(R((h)))`, does there exist a Zariski
cover of `Spec R` by basic opens `D(f_i)` such that the pullback of the
class to each `R_{f_i}((h))` lifts to `GL_n`?

A comment first suggested a negative answer, but that applied to a
different interpretation (surjectivity of the group homomorphism on
global sections) and was later withdrawn. The sheaf-surjectivity
question remains open.
-/

open Matrix CategoryTheory
open scoped MatrixGroups

namespace OMA.S_mo_358820

universe u

/-- Coefficientwise extension of a ring homomorphism to formal Laurent
series. -/
noncomputable def laurentSeriesMap {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := HahnSeries.map x f
  map_one' := HahnSeries.map_one (f := f.toMonoidWithZeroHom)
  map_mul' _ _ := HahnSeries.map_mul (f := f.toNonUnitalRingHom)
  map_zero' := HahnSeries.map_zero (f := f.toZeroHom)
  map_add' _ _ := HahnSeries.map_add (f := f.toAddMonoidHom)

/-- A finite family of elements of `R` that generate the unit ideal,
i.e. a distinguished Zariski cover of `Spec R` by basic opens. -/
def IsZariskiCover {R : Type u} [CommRing R] {ι : Type u} (fs : ι → R) : Prop :=
  Ideal.span (Set.range fs) = ⊤

/-- After localizing `R` away from `f`, does the given class in
`PGL_n(R((h)))` lift to `GL_n`? -/
def LiftsAfterAway {R : Type u} [CommRing R] (n : ℕ) (f : R)
    (g : PGL(Fin n, LaurentSeries R)) : Prop :=
  ∃ (g' : GL (Fin n) (LaurentSeries (Localization.Away f))),
    ProjGenLinGroup.mk g' =
      ProjGenLinGroup.map (laurentSeriesMap (algebraMap R (Localization.Away f))) g

/-- Is `R ↦ GL_n(R((h))) → PGL_n(R((h)))` a surjective map of Zariski
sheaves? -/
theorem main :
    ∀ (R : Type u) [CommRing R] (n : ℕ) (g : PGL(Fin n, LaurentSeries R)),
      ∃ (ι : Type u) (fs : ι → R),
        IsZariskiCover fs ∧ ∀ i, LiftsAfterAway n (fs i) g := by
  sorry

end OMA.S_mo_358820
