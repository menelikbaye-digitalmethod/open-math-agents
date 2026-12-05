import Mathlib

/-!
# Exponential bound for very weak sunflowers

Source: https://mathoverflow.net/questions/374016
Credit: @petepp2

Call `r` sets diverse if for every `0 ≤ i ≤ r` there is an element contained in exactly `i` of
them, and call a family `r`-diverse if any `r` of its members are diverse. Is there, for every
`r ≥ 3`, a constant `C_r` such that every `k`-uniform `r`-diverse family has at most `C_r^k`
members? (A special case of the sunflower and near-sunflower conjectures.)

We state the positive answer. Sets are finite sets of natural numbers (finite families only use
countably many points). The case `i = 0` of diversity only asks for a point outside the `r` sets,
which always exists in `ℕ`, so only `1 ≤ i ≤ r` is required.
-/

namespace OMA.S_mo_374016

/-- The family `G` is diverse: for every `1 ≤ i ≤ r` some point lies in exactly `i` members. -/
def Diverse (r : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ i, 1 ≤ i → i ≤ r → ∃ x : ℕ, (G.filter fun A => x ∈ A).card = i

/-- MathOverflow 374016: for every `r ≥ 3` there is `C` such that every `k`-uniform family in
which any `r` members are diverse has at most `C^k` members. -/
theorem main : ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card = k) → (∀ G ⊆ F, G.card = r → Diverse r G) → F.card ≤ C ^ k := by
  sorry

end OMA.S_mo_374016
