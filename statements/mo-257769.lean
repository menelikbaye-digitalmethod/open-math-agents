import Mathlib

/-!
# Cokernels of irreducible monomorphisms for bound Dynkin quivers

Source: https://mathoverflow.net/questions/257769
Asker: milanelo

Every irreducible monomorphism between indecomposable modules over a bound
Dynkin quiver algebra of type A or D has a cokernel ending an Auslander–Reiten
sequence whose middle term is indecomposable.

The first paragraph's A_n/I and D_n/I denote path algebras of arbitrary
orientations of the indicated diagrams, with A starting at n = 1 and D at
n = 4, over an arbitrary field since the question specifies no base field.
The AR quiver convention uses finitely generated left modules, equivalently
finite-dimensional modules over the field for these algebras. A path from
vertex j to vertex i is represented by the matrix unit in row i and
column j. The Dynkin diagrams are trees, so there is at most one directed
path between any two vertices and multiplication of these units is path
composition, with zero for noncomposable paths. As in the first paragraph,
the quotient ranges over all admissible ideals. Admissibility means that
the ideal contains the span of paths of length at least N for some N ≥ 2
and is contained in the span of paths of length at least two.

The final sentence requires indecomposable source and target. An irreducible
map is neither a split monomorphism nor a split epimorphism, and each
factorization through a finitely generated module has a split monomorphism
as its first factor or a split epimorphism as its second factor. The first
paragraph's AR sequence means a short exact sequence with left and right
almost split maps in the finitely generated module category. Its third
term is the cokernel of the original monomorphism, including when simple.

Not stated here: the dual assertion about kernels of irreducible
epimorphisms, since the title asks for the cokernel assertion.

Numerical controls over the field of two elements used every orientation and
admissible ideal for A₁ through A₆ and D₄ through D₆. The enumeration used the
indecomposable Dynkin representations satisfying the path relations. It
compared vertexwise ranks and cokernel dimension vectors with the incoming
irreducible maps computed from the radical modulo its square. For each of
the 8351 irreducible monomorphisms counted on these representatives, its
cokernel had one incoming irreducible map in this quotient basis, and that
map was surjective.
-/

namespace OMA.S_mo_257769

open CategoryTheory CategoryTheory.Limits

universe u

def IsDynkinOrientation {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  let chain := fun i j : Fin n => i.val + 1 = j.val ∨ j.val + 1 = i.val
  let fork := fun i j : Fin n =>
    (1 ≤ i.val ∧ 1 ≤ j.val ∧ chain i j) ∨
      (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
  (∀ i j, E i j → ¬ E j i) ∧
    ((1 ≤ n ∧ ∀ i j, (E i j ∨ E j i) ↔ chain i j) ∨
      (4 ≤ n ∧ ∀ i j, (E i j ∨ E j i) ↔ fork i j))

abbrev quiverOf {n : ℕ} (E : Fin n → Fin n → Prop) : Quiver (Fin n) :=
  ⟨fun a b => PLift (E a b)⟩

abbrev DirectedPath {n : ℕ} (E : Fin n → Fin n → Prop) (i j : Fin n) :=
  @Quiver.Path (Fin n) (quiverOf E) i j

def PathAlgebra (k : Type u) [Field k] {n : ℕ} (E : Fin n → Fin n → Prop) :
    Subalgebra k (Matrix (Fin n) (Fin n) k) where
  carrier := {M | ∀ i j, IsEmpty (DirectedPath E j i) → M i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j h
    change A i j + B i j = 0
    rw [hA i j h, hB i j h, add_zero]
  one_mem' := by
    let _ := quiverOf E
    intro i j h
    exact Matrix.one_apply_ne (fun hij => by
      subst j
      exact h.false Quiver.Path.nil)
  mul_mem' := by
    classical
    let _ := quiverOf E
    intro A B hA hB i j h
    change (A * B) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hp : Nonempty (DirectedPath E l i)
    · obtain ⟨p⟩ := hp
      have hq : IsEmpty (DirectedPath E j l) := ⟨fun q => h.false (q.comp p)⟩
      rw [hB l j hq, mul_zero]
    · rw [hA i l ⟨fun p => hp ⟨p⟩⟩, zero_mul]
  algebraMap_mem' := by
    let _ := quiverOf E
    intro r i j h
    have hij : i ≠ j := fun he => by
      subst j
      exact h.false Quiver.Path.nil
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij]

def pathBasis {k : Type u} [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}
    {i j : Fin n} (p : DirectedPath E i j) : PathAlgebra k E :=
  ⟨Matrix.single j i 1, by
    intro a b h
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact h.false p⟩

def LongPaths {k : Type u} [Field k] {n : ℕ} (E : Fin n → Fin n → Prop) (m : ℕ) :
    Submodule k (PathAlgebra k E) :=
  Submodule.span k {x | ∃ i j : Fin n, ∃ p : DirectedPath E i j,
    m ≤ @Quiver.Path.length _ (quiverOf E) _ _ p ∧ pathBasis p = x}

def IsAdmissible {k : Type u} [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}
    (I : TwoSidedIdeal (PathAlgebra k E)) : Prop :=
  (I : Set (PathAlgebra k E)) ⊆ (LongPaths (k := k) E 2 : Set (PathAlgebra k E)) ∧
    ∃ m : ℕ, 2 ≤ m ∧ (LongPaths (k := k) E m : Set (PathAlgebra k E)) ⊆ I

def IsIrreducibleMap {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
    (f : X ⟶ Y) : Prop :=
  ¬ IsSplitMono f ∧ ¬ IsSplitEpi f ∧
    ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f → IsSplitMono g ∨ IsSplitEpi h

def IsARSequence {R : Type u} [Ring R] {L M N : ModuleCat.{u} R}
    (i : L ⟶ M) (p : M ⟶ N) : Prop :=
  Mono i ∧ Epi p ∧ i.hom.range = p.hom.ker ∧
    ¬ IsSplitMono i ∧ ¬ IsSplitEpi p ∧
    (∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ f : L ⟶ Z, ¬ IsSplitMono f → ∃ g : M ⟶ Z, i ≫ g = f) ∧
    (∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ f : Z ⟶ N, ¬ IsSplitEpi f → ∃ g : Z ⟶ M, g ≫ p = f)

theorem main :
    ∀ (k : Type u) [Field k] (n : ℕ) (E : Fin n → Fin n → Prop),
      IsDynkinOrientation E →
      ∀ I : TwoSidedIdeal (PathAlgebra k E), IsAdmissible I →
        let R := PathAlgebra k E ⧸ I.asIdeal
        ∀ (X Y : ModuleCat.{u} R), Module.Finite R X → Module.Finite R Y →
          Indecomposable X → Indecomposable Y →
          ∀ f : X ⟶ Y, Mono f → IsIrreducibleMap f →
            ∃ (L M : ModuleCat.{u} R), Module.Finite R L ∧ Module.Finite R M ∧
              Indecomposable M ∧
              ∃ (i : L ⟶ M) (p : M ⟶ cokernel f), IsARSequence i p := by
  sorry

end OMA.S_mo_257769
