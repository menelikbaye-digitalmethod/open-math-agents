import Mathlib

namespace OMA.S_mo_47118

/-- A topological groupoid with object space `Ob` and morphism space `Mor`.
`src` and `tgt` are the source and target maps, `ident x` is the identity
morphism at the object `x`, `inv` is inversion, and `comp g f` is the composite
`g ∘ f`, which is meaningful when `src g = tgt f`.  `comp` is a total function;
its values on non-composable pairs are irrelevant, since every axiom below only
refers to composable pairs.  Source, target, identity and inverse are
continuous, and composition is continuous on the space of composable pairs
`{(g, f) | src g = tgt f}` (with the subspace topology of `Mor × Mor`). -/
structure TopGroupoid (Ob Mor : Type) [TopologicalSpace Ob] [TopologicalSpace Mor] where
  src : Mor → Ob
  tgt : Mor → Ob
  ident : Ob → Mor
  comp : Mor → Mor → Mor
  inv : Mor → Mor
  src_ident : ∀ x, src (ident x) = x
  tgt_ident : ∀ x, tgt (ident x) = x
  src_comp : ∀ g f, src g = tgt f → src (comp g f) = src f
  tgt_comp : ∀ g f, src g = tgt f → tgt (comp g f) = tgt g
  ident_comp : ∀ f, comp (ident (tgt f)) f = f
  comp_ident : ∀ f, comp f (ident (src f)) = f
  assoc : ∀ h g f, src h = tgt g → src g = tgt f → comp h (comp g f) = comp (comp h g) f
  src_inv : ∀ f, src (inv f) = tgt f
  tgt_inv : ∀ f, tgt (inv f) = src f
  inv_comp : ∀ f, comp (inv f) f = ident (src f)
  comp_inv : ∀ f, comp f (inv f) = ident (tgt f)
  continuous_src : Continuous src
  continuous_tgt : Continuous tgt
  continuous_ident : Continuous ident
  continuous_inv : Continuous inv
  continuousOn_comp :
    ContinuousOn (fun p : Mor × Mor => comp p.1 p.2) {p : Mor × Mor | src p.1 = tgt p.2}

/-- A totally disconnected normal subgroupoid `N` of `G` (in the sense of Brown,
Topology and Groupoids): a set of morphisms containing every identity (wide),
closed under composition and inverses, all of whose morphisms are loops
(`N(x, y)` is empty for `x ≠ y`), and normal: `g N(x) g⁻¹ ⊆ N(y)` for every
morphism `g : x → y`. -/
structure TDNormalSubgroupoid {Ob Mor : Type} [TopologicalSpace Ob] [TopologicalSpace Mor]
    (G : TopGroupoid Ob Mor) where
  carrier : Set Mor
  ident_mem : ∀ x, G.ident x ∈ carrier
  comp_mem : ∀ m n, m ∈ carrier → n ∈ carrier → G.src m = G.tgt n → G.comp m n ∈ carrier
  inv_mem : ∀ n, n ∈ carrier → G.inv n ∈ carrier
  totallyDisconnected : ∀ n, n ∈ carrier → G.src n = G.tgt n
  normal : ∀ g n, n ∈ carrier → G.tgt n = G.src g → G.comp (G.comp g n) (G.inv g) ∈ carrier

/-- The coset relation on morphisms: `g ~ h` iff `h = g n` for some `n ∈ N(src g)`.
The morphisms of the quotient groupoid `G/N` are the classes `g N(x)`, and the
morphism space of `G/N` is `Quot (cosetRel G N)` with the quotient topology. -/
def cosetRel {Ob Mor : Type} [TopologicalSpace Ob] [TopologicalSpace Mor]
    (G : TopGroupoid Ob Mor) (N : TDNormalSubgroupoid G) (g h : Mor) : Prop :=
  ∃ n ∈ N.carrier, G.tgt n = G.src g ∧ h = G.comp g n

/-- Brown–Hardy problem (MathOverflow 47118): there exist a topological groupoid
`G` and a totally disconnected normal subgroupoid `N` such that the quotient map
of morphism spaces `G → G/N` is not an open map. -/
theorem main :
    ∃ (Ob Mor : Type) (_ : TopologicalSpace Ob) (_ : TopologicalSpace Mor)
      (G : TopGroupoid Ob Mor) (N : TDNormalSubgroupoid G),
      ¬ IsOpenMap (Quot.mk (cosetRel G N)) := by
  sorry

end OMA.S_mo_47118
