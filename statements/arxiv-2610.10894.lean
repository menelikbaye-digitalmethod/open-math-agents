import Mathlib

/-!
# −1/3 is not a square in ℚ_p(i) at the obstructive primes p = 2, 3

Source: https://arxiv.org/abs/2610.10894 (Ángel Cano, Hector Castro, Nikolay Gusevskii, Splitting fields
of complex hyperbolic groups: matrix extraction, Hermitian descent, and spectral fields, Corollary 11.2
(label cor:bending-Qi3-en), first sentence)

> Let $H_3=\mathbb H\oplus\langle1,3\rangle$, $A=\diag(3,1,1,1/3)$.
> At the two obstructive primes $p=2,3$ one has $-1/3\notin\Q_p(i)^{\times2}$.
> Consequently every direction above with $3ru-st\ne0$ produces, for sufficiently small nonzero
> $\varepsilon\in\Q_p$, a word $AB_\varepsilon$ with irreducible rotational factor and local spectral
> degree two.

What is stated: only the arithmetic claim of Corollary 11.2: for p = 2 and for p = 3, no element z of
ℚ_p(i) satisfies z² = −1/3. The consequence about bending words (which rests on Proposition 11.1) is
not stated here.

Conventions: ℚ_p is Mathlib's `ℚ_[p]`. ℚ_p(i) = ℚ_p[X]/(X² + 1) is `QuadraticAlgebra ℚ_[p] (-1) 0`,
whose elements are re + im·i with i² = −1 + 0·i; it is a field for p = 2, 3 since −1 is not a square in
ℚ_2 or ℚ_3. The element −1/3 of ℚ_p is mapped into ℚ_p(i) by `algebraMap`. Since 0² = 0 ≠ −1/3,
quantifying over all z (rather than nonzero z) is equivalent to −1/3 ∉ ℚ_p(i)^{×2}.
-/

namespace OMA.S_arxiv_2610_10894

theorem main :
    (∀ z : QuadraticAlgebra ℚ_[2] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[2] _ (-1 / 3)) ∧
    (∀ z : QuadraticAlgebra ℚ_[3] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[3] _ (-1 / 3)) := by
  sorry

end OMA.S_arxiv_2610_10894
