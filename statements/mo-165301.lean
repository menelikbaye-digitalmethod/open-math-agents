import Mathlib

/-!
# Two subgroup questions for finite p-groups of coclass two

Source: https://mathoverflow.net/questions/165301
Credit: @liquidk

The question asks for two consequences of the same finite-group hypotheses.
Hall regularity and powerfulness for odd primes use their standard group-theoretic
definitions (J. König, On unramified solvable extensions of small number fields,
Definition 2.1, for Hall regularity). The lower central series in Mathlib starts with the whole group at
index zero, so its index two is the classical third lower central subgroup.
-/

namespace OMA.S_mo_165301

def HallRegularAt (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ∃ c ∈ ⁅Subgroup.closure ({a, b} : Set G), Subgroup.closure ({a, b} : Set G)⁆,
    a ^ p * b ^ p = (a * b) ^ p * c ^ p

def PowerfulAtOddPrime (p : ℕ) (G : Type*) [Group G] : Prop :=
  commutator G ≤ Subgroup.closure (Set.range fun g : G => g ^ p)

theorem main : ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 →
    ∀ (G : Type*) [Group G] [Finite G], Nat.card G = p ^ n →
    Group.rank G = 2 → Group.nilpotencyClass G + 2 = n →
    ¬ HallRegularAt p G → ¬ PowerfulAtOddPrime p G →
    Subgroup.centralizer
      (((Subgroup.center (frattini G)).map (frattini G).subtype : Subgroup G) : Set G) =
        frattini G →
    Nonempty (((Subgroup.upperCentralSeries G 2).map (QuotientGroup.mk' (Subgroup.center G))) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod p))) →
    Subgroup.closure {g : G | g ∈ Subgroup.upperCentralSeries G 2 ∧ g ^ p = 1} ≤
        (⊤ : Subgroup G).lowerCentralSeries 2 ∧
      frattini G = Subgroup.upperCentralSeries G (n - 3) := by
  sorry

end OMA.S_mo_165301
