import Mathlib

namespace OMA.S_mo_427464

inductive Walk {V E : Type} (src dst : E → V) : V → V → Type
  | nil (v : V) : Walk src dst v v
  | edge (e : E) : Walk src dst (src e) (dst e)
  | append {x y z} : Walk src dst x y → Walk src dst y z → Walk src dst x z
  | reverse {x y} : Walk src dst x y → Walk src dst y x

def hol {V E G : Type} [Group G] {s t : E → V} (A : E → G) :
    {x y : V} → Walk s t x y → G
  | _, _, .nil _ => 1
  | _, _, .edge e => A e
  | _, _, .append p q => hol A p * hol A q
  | _, _, .reverse p => (hol A p)⁻¹

theorem main : ∀ (V E G : Type) [Fintype V] [Fintype E] [Fintype G] [Group G]
    (s t : E → V) (A B : E → G),
    (∃ g : V → G, ∀ e, B e = (g (s e))⁻¹ * A e * g (t e)) ↔
    ∀ v : V, ∃ c : G, ∀ p : Walk s t v v, hol B p = c⁻¹ * hol A p * c := by sorry

end OMA.S_mo_427464
