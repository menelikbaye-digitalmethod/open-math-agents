import Mathlib
/-! # Scaling-Invariant Orbits of Semisimple Group Representations
Source: https://mathoverflow.net/questions/145576

For a nonzero vector, the stabilizer of its line has a canonical character
obtained from its action on that line. The orbit is invariant under all
nonzero scalings exactly when this character is surjective. The zero orbit is
invariant separately. This applies to every complex representation.
-/
namespace OMA.S_mo_145576
 theorem main : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v : V),
    ∃ (H : Subgroup G) (χ : H →* ℂˣ),
      (∀ g, g ∈ H ↔ ∃ c : ℂˣ, ρ g v = (c : ℂ) • v) ∧
      (∀ h : H, ρ h.1 v = (χ h : ℂ) • v) ∧
      ((∀ (c : ℂˣ) (w : V), w ∈ Set.range (fun g => ρ g v) →
          (c : ℂ) • w ∈ Set.range (fun g => ρ g v)) ↔
        v = 0 ∨ Function.Surjective χ) := by sorry
end OMA.S_mo_145576
