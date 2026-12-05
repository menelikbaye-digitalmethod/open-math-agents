import Mathlib

/-!
# Difference set and structure of group

Source: https://mathoverflow.net/questions/326406
Credit: @jaredwilder

READING CHOICES:
- The question considers finite groups with Hadamard difference sets and equivalent inverse sets.
- The precise assertion in its comments, that the group need not be abelian, is formalized as existence.
- A (4u^2, 2u^2-u, u^2-u) difference set is expressed with exact pair counts d1*d2⁻¹ for each nonidentity group element.
- The order parameter u is a positive natural number; our witness has u = 2, which is also an integer as in the source.
- The source equivalence condition permits an automorphism and left translate.
- We construct the stronger case D⁻¹ = D, so equivalence follows from identity automorphism and identity translate.
- Nonabelian means there exist two elements a,b with a*b != b*a.
- The witness is the dihedral group of order 8 times a group of order 2.
-/

namespace OMA.S_mo_326406

/-- A nonabelian group can admit a Hadamard difference set that equals its inverse. -/
theorem main :
    ∃ (G : Type) (group : Group G) (finite : Fintype G) (deq : DecidableEq G),
      letI : Group G := group
      letI : Fintype G := finite
      letI : DecidableEq G := deq
      ∃ (D : Finset G) (u : ℕ), 0 < u ∧
        Fintype.card G = 4 * u ^ 2 ∧
        D.card = 2 * u ^ 2 - u ∧
        (∀ g : G, g ≠ 1 →
          ((D.product D).filter (fun p => p.1 * p.2⁻¹ = g)).card = u ^ 2 - u) ∧
        D.image (fun d => d⁻¹) = D ∧
        ∃ a b : G, a * b ≠ b * a := by
  sorry

end OMA.S_mo_326406
