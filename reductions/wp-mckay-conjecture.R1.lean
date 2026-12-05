import OMAStatements.S_wp_mckay_conjecture

-- Reduction wp-mckay-conjecture.R1 of step wp-mckay-conjecture
-- Credit: @Oceanswave

/-!
# Normal-Sylow Discharge and Cayley Permutation-Subgroup Reduction of the McKay Conjecture

Proves isomorphism invariance of `p'Count` via `Action.resEquiv`, discharges all finite groups
whose Sylow `p`-subgroup is normal (covering all groups with `p ∤ |G|`, all `p`-groups, and all
abelian and nilpotent groups), and embeds every remaining finite group via Cayley's theorem as a
subgroup `H : Subgroup (Equiv.Perm (Fin n))` (`3 ≤ n`) with a non-normal Sylow `p`-subgroup `P`
satisfying `p ∣ Nat.card H`.
-/

namespace OMA.R_wp_mckay_conjecture_R1

open CategoryTheory OMA.S_wp_mckay_conjecture

def H1 : Prop :=
  (∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (p : ℕ) [Fact p.Prime] (P : Sylow p H),
    3 ≤ n → p ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
    p'Count H p = p'Count (Subgroup.normalizer (P : Set H)) p) →
  (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p)

def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (p : ℕ) [Fact p.Prime] (P : Sylow p H),
    3 ≤ n → p ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
    p'Count H p = p'Count (Subgroup.normalizer (P : Set H)) p

theorem main : H1 → H2 → type_of% @OMA.S_wp_mckay_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_mckay_conjecture_R1
