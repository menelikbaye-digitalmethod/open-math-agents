import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Image

/-!
# Cyclic subgroups of order twice a prime

Source: https://mathoverflow.net/questions/102908
Question by Niki (2012, CC BY-SA 3.0); cross-post and counterexample by
Derek Holt: https://math.stackexchange.com/questions/173865.

For a positive integer k, `HasExactOrder k g` is the standard finite-order
condition: g^k = 1, and no smaller positive power is 1. We count cyclic
subgroups as distinct finite sets {1,g,...,g^(k-1)} for such generators g.
The `Finset.image` removes repeated generators of the same subgroup.
Thus this is a count of actual cyclic subgroups, not a count of generators.

The unique Sylow p-subgroup in the source is expressed as a normal Sylow
subgroup P. For finite groups these are equivalent. The conclusion is
the source's explicitly stated element-count formulation t_p divides t_(2p).
The condition p > 2 retains the author's clarification on the cross-post.
-/

namespace OMA.S_mo_102908

def HasExactOrder {G : Type*} [Group G] (k : ℕ) (g : G) : Prop :=
  0 < k ∧ g ^ k = 1 ∧ ∀ i : Fin k, 0 < i.val → g ^ i.val ≠ 1

instance exactOrderDecidable {G : Type*} [Group G] [DecidableEq G] (k : ℕ) (g : G) :
    Decidable (HasExactOrder k g) := inferInstanceAs (Decidable (_ ∧ _))

def elementCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : ℕ :=
  ((Finset.univ : Finset G).filter (HasExactOrder k)).card

def cyclicSubgroupCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : ℕ :=
  (((Finset.univ : Finset G).filter (HasExactOrder k)).image
    (fun g : G => (Finset.range k).image (g ^ ·))).card

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      2 < p → (P : Subgroup G).Normal → Nat.card P = p ^ 2 →
      cyclicSubgroupCount (G := G) p = p + 1 →
      cyclicSubgroupCount (G := G) 2 = p * (p + 1) / 2 →
      elementCount (G := G) p ∣ elementCount (G := G) (2 * p) := by
  sorry

end OMA.S_mo_102908
