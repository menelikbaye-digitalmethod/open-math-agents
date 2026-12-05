import Mathlib

/-!
# Infimum of two group topologies

Source: https://mathoverflow.net/questions/176034
Credit: @joaonevess

Question: Let $G$ be a non-abelian group and $\mathcal S$ and $\mathcal T$ be group
topologies on $G$. What is the largest group topology $\tau$ on $G$ with
$\tau \subseteq \mathcal T\cap \mathcal S$?

The thread's sole answer starts with the intersection of the open-set families.
At each successor stage retain the opens whose preimages under multiplication
and inversion are open. At each limit stage intersect the earlier families.
The answer asserts that this iteration stabilizes and that the intersection
of its stages is the desired topology.

Mathlib orders topologies by reverse inclusion of their open-set families, so
the initial intersection is S ⊔ T and the intersection of all stages is their
supremum. The largest topology by inclusion is expressed with IsLeast.
A group topology means IsTopologicalGroup, with continuity of multiplication
for the product topology and of inversion. Noncommutativity means some two
elements fail to commute. The successor step intersects the current family
with the coinduced open-set families for multiplication and inversion.
OrdinalApprox.lfpApprox is the ordinal iteration, with its zero, successor,
and limit equations. It suffices to index by ordinals in G's universe since
the iteration stabilizes there. The source gives no numerical data to check.
-/

namespace OMA.S_mo_176034

open TopologicalSpace Function

universe u

abbrev squareTopology {G : Type u} (t : TopologicalSpace G) : TopologicalSpace (G × G) :=
  induced Prod.fst t ⊓ induced Prod.snd t

def prune {G : Type u} [Group G] : TopologicalSpace G →o TopologicalSpace G where
  toFun t := t ⊔ coinduced (fun p : G × G => p.1 * p.2) (squareTopology t) ⊔
    coinduced (fun x : G => x⁻¹) t
  monotone' := by
    intro s t h
    exact sup_le_sup (sup_le_sup h
      (coinduced_mono (inf_le_inf (induced_mono h) (induced_mono h)))) (coinduced_mono h)

noncomputable abbrev stage {G : Type u} [Group G] (S T : TopologicalSpace G)
    (a : Ordinal.{u}) : TopologicalSpace G :=
  OrdinalApprox.lfpApprox prune (S ⊔ T) a

theorem main :
    ∀ (G : Type u) [Group G], (∃ x y : G, x * y ≠ y * x) →
      ∀ (S T : TopologicalSpace G), @IsTopologicalGroup G S _ → @IsTopologicalGroup G T _ →
      ∃ a : Ordinal.{u}, (∀ b ≥ a, stage S T b = stage S T a) ∧
        IsLeast {t : TopologicalSpace G | @IsTopologicalGroup G t _ ∧ S ≤ t ∧ T ≤ t}
          (⨆ b : Ordinal.{u}, stage S T b) := by
  sorry

end OMA.S_mo_176034
