import Mathlib

/-!
# Partial order on graphs induced by homomorphism counts

Source: https://mathoverflow.net/questions/439336
Credit: @zarnab222-dev

For graphs F and G let hom(F, G) be the number of homomorphisms from F to G, and write
G <=_hom H when hom(F, G) <= hom(F, H) for all graphs F. The source asserts that
G is a subgraph of H implies G <=_hom H, which implies that G has a homomorphism to H.
This states those two implications for finite simple graphs, together with the source's claim
that the second cannot be reversed, witnessed by an explicit pair (two isolated vertices map to
one vertex, but have more homomorphisms from a single vertex). That the first cannot be
reversed is not stated here. G is a subgraph of H means there is an injective
homomorphism G -> H (a not necessarily induced copy of G in H); F ranges over all finite simple
graphs on types in Type; hom(F, G) is Nat.card (F →g G), a finite number here.
-/

namespace OMA.S_mo_439336

/-- G <=_hom H: every finite graph has at most as many homomorphisms to G as to H. -/
def HomLE {V V' : Type} (G : SimpleGraph V) (H : SimpleGraph V') : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W), Nat.card (F →g G) ≤ Nat.card (F →g H)

theorem main : ∀ (V V' : Type) [Fintype V] [Fintype V'] (G : SimpleGraph V)
    (H : SimpleGraph V'),
    ((∃ f : G →g H, Function.Injective f) → HomLE G H) ∧ (HomLE G H → Nonempty (G →g H)) ∧
    (∃ (G : SimpleGraph (Fin 2)) (H : SimpleGraph (Fin 1)), Nonempty (G →g H) ∧ ¬ HomLE G H) := by
  sorry

end OMA.S_mo_439336
