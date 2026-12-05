import Mathlib

/-!
# An intersection algorithm for generators of finite categories

Source: https://mathoverflow.net/questions/510714

For each distinct parallel pair, compute the sources of morphisms that separate
the pair by precomposition, then intersect these finite sets. The result is
exactly the generators, and the dual target computation gives the cogenerators.
The algorithm processes the morphism table and intersects its candidate sets.
-/

open CategoryTheory

namespace OMA.S_mo_510714

abbrev ParallelPair (C : Type*) [Category C] :=
  Σ X : C, Σ Y : C, (X ⟶ Y) × (X ⟶ Y)

variable {C : Type*} [Category C] [Fintype C] [DecidableEq C]
  [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)]

def distinctPairs (C : Type*) [Category C] [Fintype C]
    [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)] :
    Finset (ParallelPair C) :=
  Finset.univ.filter fun p : ParallelPair C => p.2.2.1 ≠ p.2.2.2

def witnessSources (p : ParallelPair C) : Finset C :=
  (Finset.univ.filter fun h : Σ A : C, A ⟶ p.1 =>
    h.2 ≫ p.2.2.1 ≠ h.2 ≫ p.2.2.2).image Sigma.fst

def witnessTargets (p : ParallelPair C) : Finset C :=
  (Finset.univ.filter fun h : Σ A : C, p.2.1 ⟶ A =>
    p.2.2.1 ≫ h.2 ≠ p.2.2.2 ≫ h.2).image Sigma.fst

def generators (C : Type*) [Category C] [Fintype C] [DecidableEq C]
    [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)] : Finset C :=
  (distinctPairs C).inf witnessSources

def cogenerators (C : Type*) [Category C] [Fintype C] [DecidableEq C]
    [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)] : Finset C :=
  (distinctPairs C).inf witnessTargets

theorem main : ∀ (C : Type*) [Category C] [Fintype C] [DecidableEq C]
    [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)] (G : C),
    (G ∈ generators C ↔ IsSeparator G) ∧
    (G ∈ cogenerators C ↔ IsCoseparator G) := by
  sorry

end OMA.S_mo_510714
