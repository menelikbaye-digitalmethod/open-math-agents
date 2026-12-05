import Mathlib

/-!
# Lower Wielandt Series of a finite group

Source: https://mathoverflow.net/questions/264571
Credit: @marcusbuffett

For a group K, the Wielandt subgroup w(K) is the intersection of the normalizers
(in K) of all subnormal subgroups of K. The lower Wielandt series of a finite group G is
w_0(G) = G and w_(a+1)(G) = intersection of w(K) over all subgroups K of G containing
w_a(G) (intersections at limit ordinals), and its last term is denoted by bar w(G).
The question: for a normal subgroup H of G, is bar w(G) contained in w(H bar w(G))?

We work with subgroups of `G`: `wielandt K` is w(K), viewed as a subgroup of `G`
(for H ≤ K, the normalizer of H in K is `Subgroup.normalizer (H : Set G) ⊓ K`). Since `G` is finite the
series indexed by natural numbers is eventually constant, so its last term is the
intersection `lastWielandt G` of all its terms. For normal `H`, the product `H bar w(G)` is
the subgroup `H ⊔ lastWielandt G`.
-/

namespace OMA.S_mo_264571

variable {G : Type*} [Group G]

/-- `SubnormalIn H K`: there is a chain `H = H_0 ≤ H_1 ≤ ... ≤ H_r = K` with each `H_i`
normal in `H_(i+1)`. -/
inductive SubnormalIn : Subgroup G → Subgroup G → Prop
  | refl (K : Subgroup G) : SubnormalIn K K
  | step {H L K : Subgroup G} : H ≤ L → (H.subgroupOf L).Normal → SubnormalIn L K →
      SubnormalIn H K

/-- The Wielandt subgroup `w(K)` of the group `K`, as a subgroup of `G`: the intersection of
the normalizers in `K` of all subnormal subgroups of `K`. -/
def wielandt (K : Subgroup G) : Subgroup G :=
  ⨅ (H : Subgroup G) (_ : SubnormalIn H K), Subgroup.normalizer (H : Set G) ⊓ K

/-- The lower Wielandt series `w_0(G) = G`, `w_(a+1)(G) = ⋂ {w(K) : w_a(G) ≤ K}`. -/
def lowerWielandt (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | a + 1 => ⨅ (K : Subgroup G) (_ : lowerWielandt G a ≤ K), wielandt K

/-- The last term `bar w(G)` of the lower Wielandt series (for finite `G`). -/
def lastWielandt (G : Type*) [Group G] : Subgroup G :=
  ⨅ a : ℕ, lowerWielandt G a

/-- For every normal subgroup `H` of a finite group `G`,
`bar w(G) ⊆ w(H bar w(G))`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.Normal →
    lastWielandt G ≤ wielandt (H ⊔ lastWielandt G) := by
  sorry

end OMA.S_mo_264571
