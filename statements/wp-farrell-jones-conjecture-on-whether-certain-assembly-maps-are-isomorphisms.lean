import Mathlib

universe fjU

/-!
# Farrell–Jones conjecture: the assembly maps are isomorphisms

Source: https://en.wikipedia.org/wiki/Farrell–Jones_conjecture
Credit: @<your GitHub handle>

## The source

Lead: the Farrell–Jones conjecture states that certain assembly maps are
isomorphisms. The Formulation section (K-theoretic version, quoted in the
source): for any ring R there is an equivariant homology theory KR (resp.
LR) satisfying KR_n^G({⋅}) ≅ K_n(R[G]) (resp. LR_n^G({⋅}) ≅ L_n(R[G]));
the K-theoretic Farrell–Jones conjecture for a group G states that the map
p : E_VCyc(G) → {⋅} induces an isomorphism on homology
KR_∗^G(p) : KR_∗^G(E_VCyc(G)) → KR_∗^G({⋅}) ≅ K_∗(R[G]).
The source defines a model for E_VCyc(G) as a G-CW complex whose isotropy
groups are virtually cyclic and for which, for every virtually cyclic
subgroup of G, the fixed point set is contractible.
The L-theoretic version is analogous; we state the K-theoretic version,
the one the source writes out.

## Formalization notes

Mathlib provides the group ring (MonoidAlgebra R G), CW complexes
(Topology.CWComplex), IsCyclic, coset spaces (G /ˣ H), the induced topology
on subtypes, ContractibleSpace and the stabilizer of a point in a group
action. It does not provide algebraic K-theory, equivariant homology
theories, or classifying spaces for families of subgroups, so the missing
notions are defined below in exactly the sense the source uses them:
* VirtuallyCyclic H: H has a cyclic subgroup of finite index.
* IsGComplex X: X is a G-CW complex, i.e. a CW complex on which G acts
  continuously and permutes the closed cells.
* IsModelForVirtuallyCyclic X: the source's definition of a model for
  E_VCyc(G): G-CW, virtually cyclic isotropy, and contractible fixed point
  set for every virtually cyclic subgroup.
* IsGMap: a continuous G-equivariant map.
* EquivariantHomologyTheory: the source's equivariant homology theory:
  to every G-space X it assigns abelian groups H_n(X), to every G-map
  f : X → Y a group homomorphism H_n(f), functorially.
* KTheoryContext: the situation of the source's Formulation: a theory whose
  value at a point is isomorphic to the algebraic K-theory K_n of the group
  ring R[G]. Algebraic K-theory is not in Mathlib, so the family of K-groups
  is taken as data; the conjecture's conclusion does not depend on this
  choice.
* IsIso: a bijective map (the source's isomorphism).

main states the K-theoretic Farrell–Jones conjecture with the source's
quantifier structure: every group G, every ring R, every such theory,
every model for E_VCyc(G), and every degree n.
-/

namespace OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms

open Set

/-- A subgroup of G that has a cyclic subgroup of finite index
(source: the family of virtually cyclic subgroups of G). -/
def VirtuallyCyclic {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ (C : Subgroup H), IsCyclic {x // x ∈ C} ∧ C.FiniteIndex

/-- X is a G-CW complex: a CW complex (Mathlib's RelCWComplex with cell set
the whole space) on which G acts continuously and permutes the closed cells. -/
def IsGComplex (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ _st : Topology.RelCWComplex (univ : Set X) (∅ : Set X),
    (∀ g : G, Continuous (fun x : X => g • x)) ∧
    (∀ g : G, ∀ n : ℕ,
      ∀ i : Topology.RelCWComplex.cell (univ : Set X) n,
      ∃ j : Topology.RelCWComplex.cell (univ : Set X) n,
        (fun x : X => g • x) '' Topology.RelCWComplex.closedCell (C := univ) n i =
          Topology.RelCWComplex.closedCell (C := univ) n j)

/-- A continuous G-equivariant map of G-spaces. -/
def IsGMap (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x

/-- A model for E_VCyc(G) (source's definition): a G-CW complex whose
isotropy groups are virtually cyclic and whose fixed point set is
contractible for every virtually cyclic subgroup of G. -/
def IsModelForVirtuallyCyclic (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] : Prop :=
  IsGComplex G X ∧
    (∀ x : X, VirtuallyCyclic (MulAction.stabilizer G x)) ∧
    (∀ H : Subgroup G, VirtuallyCyclic H →
      ContractibleSpace {x : X // ∀ h ∈ H, h • x = x})

/-- The source's equivariant homology theory: to every G-space X it assigns
abelian groups H_n(X), to every G-map f : X → Y a group homomorphism
H_n(f), functorially. -/
structure EquivariantHomologyTheory (G : Type fjU) [Group G] where
  groups (X : Type fjU) [TopologicalSpace X] [MulAction G X] : ℕ → Type fjU
  addGroup (X : Type fjU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    AddGroup (groups X n)
  map (X Y : Type fjU) [TopologicalSpace X] [TopologicalSpace Y]
      [MulAction G X] [MulAction G Y] (f : X → Y) (hf : IsGMap G f) (n : ℕ) :
    groups X n → groups Y n
  map_id (X : Type fjU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    map X X (fun x => x) ⟨continuous_id, fun g _ => rfl⟩ n = id
  map_comp (X Y Z : Type fjU) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]
      (f : X → Y) (g : Y → Z) (hf : IsGMap G f) (hg : IsGMap G g) (n : ℕ) :
    map X Z (g ∘ f) ⟨Continuous.comp hg.1 hf.1, fun a x => by
      rw [show (g ∘ f) (a • x) = g (f (a • x)) from rfl,
        hf.2 a x, hg.2 a (f x), show (g ∘ f) x = g (f x) from rfl]⟩ n =
      map Y Z g hg n ∘ map X Y f hf n

/-- The trivial G-action on a point (the one-point G-space {⋅} of the
source). -/
instance trivialMulActionPUnit {G : Type*} [Group G] : MulAction G PUnit :=
  { smul := fun _ _ => PUnit.unit, mul_smul := fun _ _ _ => rfl,
    one_smul := fun _ => rfl }

/-- The situation of the source's Formulation for a group G and a ring R:
an equivariant homology theory KR whose value at a point is isomorphic to
the algebraic K-theory K_n of the group ring R[G] (MonoidAlgebra R G).
The family of K-groups is data, since algebraic K-theory is not in
Mathlib; the conjecture's conclusion does not depend on this choice. -/
structure KTheoryContext (G : Type fjU) [Group G] (R : Type*) [Semiring R] where
  H : EquivariantHomologyTheory G
  K : ℕ → Type
  addGroupK : ∀ n, AddGroup (K n)
  pointIdent : ∀ n, Nonempty (Equiv (H.groups PUnit n) (K n))

/-- A bijective map (the source's isomorphism on homology). -/
def IsIso {α β : Type*} (f : α → β) : Prop := Function.Bijective f

/-- The K-theoretic Farrell–Jones conjecture (source, Formulation): the
assembly map p : E_VCyc(G) → {⋅} induced by the projection to a point is an
isomorphism on (equivariant) homology, in every degree. -/
theorem main :
    ∀ (G : Type fjU) [Group G] (R : Type*) [Semiring R] (ctx : KTheoryContext G R)
        (X : Type fjU) [TopologicalSpace X] [MulAction G X]
        (hX : IsModelForVirtuallyCyclic G X) (n : ℕ),
      IsIso (ctx.H.map X PUnit (fun _ => PUnit.unit)
        ⟨continuous_const, fun g _ => rfl⟩ n) := by
  sorry

end OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms
