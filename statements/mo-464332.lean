import Mathlib

/-!
# Infinite groups with 2 automorphism orbits

Source: https://mathoverflow.net/questions/464332
Credit: @zarnab222-dev

The question calls G a k-orbit group if Aut(G) acting naturally on G has precisely k orbits, and
states: The only finite 2-orbit groups are the elementary abelian groups (C_p)^n where p is prime
and n >= 1. Stated here: the 'only' direction. A finite group with exactly two automorphism
orbits is a nontrivial group in which every non-identity element can be mapped to every other one
by an automorphism (the orbits are then {1} and the rest); such a group is abelian of prime
exponent p, which is the same as being elementary abelian (C_p)^n with n >= 1.
-/

namespace OMA.S_mo_464332

theorem main : ∀ (G : Type) [Group G] [Fintype G], Nontrivial G →
    (∀ g h : G, g ≠ 1 → h ≠ 1 → ∃ φ : G ≃* G, φ g = h) →
      ∃ p : ℕ, p.Prime ∧ (∀ g : G, g ^ p = 1) ∧ ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mo_464332
