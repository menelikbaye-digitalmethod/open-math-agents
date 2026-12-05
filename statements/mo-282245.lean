import Mathlib

/-!
# Principal polarizations and elementary divisors

Source: https://mathoverflow.net/questions/282245
Credit: @futurum-dev

For a complex vector space of dimension g and a full lattice Λ, suppose the Riemann
form E has alternating block matrix with diagonal elementary divisors d₁ | … | d_g.
Does principality imply that they are equal, and what is the precise criterion?

A polarization of the complex torus V/Λ is principal when its integral pairing
identifies Λ with its integral dual. The answer is that every dᵢ must be 1.
In coordinates V = ℂ^g, the integral basis b extends to the real basis r. The
real bilinear extension of E is alternating, complex-structure invariant and positive
on pairs (x, ix). The two coordinate identities give the block matrix (0,D;-D,0).
-/

namespace OMA.S_mo_282245

theorem main :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ))
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (r : Module.Basis (Fin g ⊕ Fin g) ℝ (Fin g → ℂ))
    (_full : ∀ j, (b j : Fin g → ℂ) = r j)
    (E : Λ →ₗ[ℤ] Module.Dual ℤ Λ)
    (R : (Fin g → ℂ) →ₗ[ℝ] Module.Dual ℝ (Fin g → ℂ))
    (_extends : ∀ x y : Λ, R x y = (E x y : ℝ))
    (_alt : ∀ x, R x x = 0)
    (_invariant : ∀ x y, R (Complex.I • x) (Complex.I • y) = R x y)
    (_positive : ∀ x, x ≠ 0 → 0 < R x (Complex.I • x))
    (d : Fin g → ℤ) (pos : ∀ i, 0 < d i)
    (_div : ∀ i j, i ≤ j → d i ∣ d j)
    (leftBlock : ∀ x i, E x (b (Sum.inl i)) = -(d i * b.equivFun x (Sum.inr i)))
    (rightBlock : ∀ x i, E x (b (Sum.inr i)) = d i * b.equivFun x (Sum.inl i)),
    Function.Bijective E ↔ ∀ i, d i = 1 := by
  sorry

end OMA.S_mo_282245
