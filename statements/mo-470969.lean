import Mathlib

/-!
# A polynomial-count class need not remain polynomial-count after imposing square zero

Alexander Chervov, [MathOverflow 470969](https://mathoverflow.net/q/470969),
Question 3 (and hence the proposed universal composition principle in Question 2).
Consider the explicitly listed class of symmetric matrices, of size two. It is
affine three-space: its entries are `(x,y,z)`, for `[[x,y],[y,z]]`. Multiplying
this matrix by itself gives the three equations below, in all characteristics.
We disprove the existence of one rational point-count polynomial even when
restricted to prime fields. This does not address Question 1 for unrestricted
polynomial matrices. Gösmann–Reineke, arXiv:2502.02353, Thm. 2.1, treats
nilpotence of *all oriented-cycle products* of a quiver representation and does
not imply the composition principle here. Formalization: AndrewG179.
-/
namespace OMA.S_mo_470969

def count (p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p =>
    v.1^2 + v.2.1^2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1^2 + v.2.2^2 = 0).card

theorem main : ∀ P : Polynomial ℚ, ∃ (p : ℕ) (hp : p.Prime),
    P.eval (p : ℚ) ≠ (@count p ⟨hp⟩ : ℚ) := by sorry

end OMA.S_mo_470969
