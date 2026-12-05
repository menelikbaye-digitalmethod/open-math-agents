import Mathlib

/-!
# MathOverflow 434858

Source: https://mathoverflow.net/questions/434858

Question 2 of that post asks: does every commutative noetherian local
Cohen–Macaulay ring for which the Krull–Remak–Schmidt theorem holds
for finitely generated modules admit a canonical module? This is known
for complete local rings, and also for local Cohen–Macaulay rings with
the complete approximation property. The comments note that Henselian
local rings have Krull–Remak–Schmidt, but it is not known whether
every Henselian local Cohen–Macaulay ring has a canonical module.

(Question 1, a classification of the local rings with
Krull–Remak–Schmidt for finitely generated modules, is not formalized
here.)

A finitely generated module over a local Cohen–Macaulay ring of
dimension `d` is a canonical module if its Ext groups against the
residue field vanish in every degree other than `d` and recover the
residue field in degree `d`. The depth of a noetherian local ring is
the least degree in which `Ext^i(k, R)` is nonzero, and the ring is
Cohen–Macaulay when this depth equals the Krull dimension.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_434858

universe u

variable (R : Type u) [CommRing R]

/-- The residue field of a local ring, as an object of `ModuleCat R`. -/
noncomputable def residueFieldModule [IsLocalRing R] : ModuleCat.{u} R :=
  ModuleCat.of R (IsLocalRing.ResidueField R)

/-- The Ext-theoretic depth of a local ring: the least `n` such that
`Ext^n(k, R)` is nonzero, or `⊤` if all of these groups vanish. -/
noncomputable def extDepth [IsLocalRing R] [CategoryTheory.HasExt.{u} (ModuleCat.{u} R)] :
    WithTop ℕ :=
  sInf {(n : WithTop ℕ) | ∃ k : ℕ, n = k ∧
    ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} (residueFieldModule R) (ModuleCat.of R R) k)}

/-- A noetherian local ring is Cohen–Macaulay if its Ext-theoretic
depth equals its (finite) Krull dimension. -/
def IsCohenMacaulayLocalRing [IsLocalRing R] [CategoryTheory.HasExt.{u} (ModuleCat.{u} R)] :
    Prop :=
  ∃ d : ℕ, ringKrullDim R = d ∧ extDepth R = d

/-- The Krull–Remak–Schmidt theorem holds for finitely generated
`R`-modules if every such module decomposes uniquely, up to
isomorphism and permutation of summands, as a finite coproduct of
indecomposable modules. -/
def IsKrullRemakSchmidtForFg : Prop :=
  ∀ (M : ModuleCat.{u} R),
    Module.Finite R M →
      ∃ (n : ℕ) (N : Fin n → ModuleCat.{u} R),
        (∀ i, Module.Finite R (N i) ∧ Indecomposable (N i)) ∧
          Nonempty (M ≅ ∐ N) ∧
            ∀ (m : ℕ) (P : Fin m → ModuleCat.{u} R),
              (∀ i, Module.Finite R (P i) ∧ Indecomposable (P i)) →
                Nonempty (M ≅ ∐ P) →
                  ∃ e : Fin n ≃ Fin m, ∀ i, Nonempty (N i ≅ P (e i))

/-- A finitely generated module `ω` is a canonical module for a local
ring of dimension `d` if `Ext^i(k, ω)` vanishes for `i ≠ d` and is
isomorphic to the residue field for `i = d`. -/
def IsCanonicalModule [IsLocalRing R] [CategoryTheory.HasExt.{u} (ModuleCat.{u} R)]
    (ω : ModuleCat.{u} R) : Prop :=
  Module.Finite R ω ∧
    ∃ d : ℕ, ringKrullDim R = d ∧
      (∀ i : ℕ, i ≠ d →
        Subsingleton (CategoryTheory.Abelian.Ext.{u} (residueFieldModule R) ω i)) ∧
      Nonempty
        (CategoryTheory.Abelian.Ext.{u} (residueFieldModule R) ω d ≃ₗ[R] IsLocalRing.ResidueField R)

/-- Does every commutative noetherian local Cohen–Macaulay ring with
Krull–Remak–Schmidt for finitely generated modules have a canonical
module? -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [CategoryTheory.HasExt.{u} (ModuleCat.{u} R)],
      IsCohenMacaulayLocalRing R →
        IsKrullRemakSchmidtForFg R →
          ∃ (ω : ModuleCat.{u} R), IsCanonicalModule R ω := by
  sorry

end OMA.S_mo_434858
