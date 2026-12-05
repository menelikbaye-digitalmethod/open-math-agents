import Mathlib

namespace OMA.S_mo_266395

/-- A normalized or unnormalized 2-cocycle condition for `G` with values in `Circle` (`U(1)`). -/
def IsCocycle2 (G : Type*) [Group G] (c : G → G → Circle) : Prop :=
  ∀ a b d : G, c b d * c a (b * d) = c (a * b) d * c a b

/-- The 3-cocycle condition for `G` with values in `Circle` (`U(1)`). -/
def IsCocycle3 (G : Type*) [Group G] (ω : G → G → G → Circle) : Prop :=
  ∀ a b c d : G, ω b c d * ω a (b * c) d * ω a b c = ω (a * b) c d * ω a b (c * d)

/-- Slant product `i_g^2` mapping a 2-cocycle to a 1-cochain. -/
noncomputable def slant2 {G : Type*} (g : G) (c : G → G → Circle) (a : G) : Circle :=
  c g a / c a g

/-- Slant product `i_g^3` mapping a 3-cocycle to a 2-cochain. -/
noncomputable def slant3 {G : Type*} (g : G) (ω : G → G → G → Circle) (a b : G) : Circle :=
  ω g a b * ω a b g / ω a g b

/-- Two 2-cocycles differ by a 2-coboundary. -/
def Cohomologous2 {G : Type*} [Group G] (c₁ c₂ : G → G → Circle) : Prop :=
  ∃ f : G → Circle, ∀ a b : G, c₁ a b * (f a * f b / f (a * b)) = c₂ a b

/-- There exists a finite group `G`, a central element `g ∈ Z(G)`, and a 2-cocycle `c`
in the kernel of the slant product `i_g^2` that is not cohomologous to `i_g^3 ω` for any
3-cocycle `ω`. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (g : G) (c : G → G → Circle),
      g ∈ Subgroup.center G ∧
      IsCocycle2 G c ∧
      (∀ a : G, slant2 g c a = 1) ∧
      ∀ ω : G → G → G → Circle, IsCocycle3 G ω → ¬ Cohomologous2 c (slant3 g ω) := by
  sorry

end OMA.S_mo_266395
