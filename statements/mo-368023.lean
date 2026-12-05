import Mathlib

/-!
# Alternating $n$-homomorphism on abelian group is skew of $n$-cocycle

Source: https://mathoverflow.net/questions/368023
Credit: @pankajarm

What is stated: for the finitely generated abelian group A = Z/2 (acting trivially on the
nonzero complex numbers) there is a function d : A x A x A -> C^x such that
(1) d is a 3-cocycle: d(b,c,x) d(a+b,c,x)^-1 d(a,b+c,x) d(a,b,c+x)^-1 d(a,b,c) = 1 for all a,b,c,x;
(2) the higher skew map of the question sends d to the trivial map: the product over the six
permutations s of d(a_s(1),a_s(2),a_s(3))^sgn(s) is 1 for all a_1,a_2,a_3;
(3) d is not a coboundary: there is no 2-cochain e : A x A -> C^x with
d(a,b,c) = e(b,c) e(a+b,c)^-1 e(a,b+c) e(a,b)^-1 for all a,b,c.
So the class of d is a non-trivial element of H^3(A, C^x) in the kernel of the induced skew
homomorphism: the induced map on H^3 is not injective, hence not bijective.
Reading choices: cochains are arbitrary (inhomogeneous, not necessarily normalised) functions with
values in the unit group of the complex numbers, with the standard inhomogeneous coboundary for the
trivial action written multiplicatively. The product over S_3 is written out: the even permutations
contribute d a b c, d b c a, d c a b and the odd ones the inverses of d a c b, d b a c, d c b a.
Asks left out: whether the induced map H^3 -> alternating trihomomorphisms is surjective, and the
analogous questions for n-cocycles with n > 3; only the bijectivity part is settled (negatively).
How it is settled: refuted by the explicit cocycle d(a,b,c) = (-1)^(abc) on Z/2, i.e. d = -1 exactly
at (1,1,1); the proof file checks the three properties.
-/

namespace OMA.S_mo_368023

theorem main : ∃ d : ZMod 2 → ZMod 2 → ZMod 2 → ℂˣ,
    (∀ a b c x : ZMod 2,
      d b c x * (d (a + b) c x)⁻¹ * d a (b + c) x * (d a b (c + x))⁻¹ * d a b c = 1) ∧
    (∀ a b c : ZMod 2,
      d a b c * (d a c b)⁻¹ * d b c a * (d b a c)⁻¹ * d c a b * (d c b a)⁻¹ = 1) ∧
    ¬ ∃ e : ZMod 2 → ZMod 2 → ℂˣ, ∀ a b c : ZMod 2,
      d a b c = e b c * (e (a + b) c)⁻¹ * e a (b + c) * (e a b)⁻¹ := by sorry

end OMA.S_mo_368023
