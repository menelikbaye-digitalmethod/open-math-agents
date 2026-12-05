import Mathlib

/-!
# Determine if a 2-cocycle is zero in $H^2(G,\mathbb C^\times)$

Source: https://mathoverflow.net/questions/446042
Credit: @marcusbuffett
-/

namespace OMA.S_mo_446042

open scoped BigOperators

open Set

/-- Each value of a candidate trivializing cochain is constrained to a list
of roots determined by the row product of the given cocycle. -/
def candidateSet {G : Type*} [Fintype G] (α : G → G → ℂˣ) : Set (G → ℂˣ) :=
  {b | ∀ g, b g ^ Fintype.card G = ∏ h, α g h}

/-- To decide whether the cocycle is zero in cohomology, enumerate the
independent choices of roots in `candidateSet` and test the original
coboundary equation for each candidate. -/
theorem main : ∀ {G : Type*} [Group G] [Fintype G] (α : G → G → ℂˣ),
    (∀ g h k, α g h * α (g * h) k = α h k * α g (h * k)) →
    (candidateSet α).Finite ∧
      ((∃ b : G → ℂˣ, ∀ g h, α g h = b g * b h / b (g * h)) ↔
        ∃ b ∈ candidateSet α, ∀ g h, α g h = b g * b h / b (g * h)) := by
  sorry

end OMA.S_mo_446042
