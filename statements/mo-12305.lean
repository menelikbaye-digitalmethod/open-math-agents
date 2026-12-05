import Mathlib

namespace OMA.S_mo_12305

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Fixed (H : Subgroup G) (B : TopRep ℤ G) (b : B) : Prop :=
  ∀ g ∈ H, B.ρ g b = b

/-- Vanishing in the homogeneous continuous cochain resolution, restricted to H. -/
def Vanishes (H : Subgroup G) (A : TopRep ℤ G) : ℕ → Prop
  | 0 => ∀ a : A, Fixed H A a → a = 0
  | n + 1 =>
    ∀ z : TopRep.resolutionX A (n+2), Fixed H _ z → (TopRep.d A (n+2)).hom z = 0 →
      ∃ b : TopRep.resolutionX A (n+1), Fixed H _ b ∧ (TopRep.d A (n+1)).hom b = z

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (A : TopRep ℤ G) [DiscreteTopology A], (∀ a : A, Continuous fun g : G => A.ρ g a) →
    ∀ (H K : OpenSubgroup G), H.toSubgroup.index.Coprime K.toSubgroup.index →
    ∀ n : ℕ, Vanishes H.toSubgroup A n → Vanishes K.toSubgroup A n → Vanishes ⊤ A n := by
  sorry

end OMA.S_mo_12305
