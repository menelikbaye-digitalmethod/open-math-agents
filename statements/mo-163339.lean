import Mathlib

/-!
# Is the group of rational points of an anisotropic absolutely quasi-simple algebraic group over a non-archimedean local field known to be perfect?

Source: https://mathoverflow.net/questions/163339
Credit: @xor2k

The question (MathOverflow 163339) reads, in full:
  Suppose that $G$ is an algebraic group defined over a non-archimedean local field $k$ which is
  absolutely quasi-simple and anisotropic over $k$. Is it known whether the group $G(k)$ is
  necessarily perfect?

What is stated. The question asks whether G(k) is perfect for EVERY such G. Mathlib has no
algebraic groups over a field (no absolutely quasi-simple, no anisotropic), so the general claim
cannot be written down. `main` is ONE INSTANCE of it: G(k) is perfect for the group G = SL_1(D) of
elements of reduced norm 1 in the quaternion algebra D = (2, 3) over k = Q_3, the field of 3-adic
numbers. The instance is false, and its failure answers the question: G(k) is not necessarily
perfect. The proof file is a disproof of `main`.

Why this instance satisfies the hypotheses of the question (these hypotheses are NOT formalized;
the reviewer has to accept this paragraph):
* k = Q_3 is a non-archimedean local field.
* D = (2, 3) over Q_3 has the basis 1, i, j, k with i^2 = 2, j^2 = 3, k = ij = -ji, and the reduced
  norm N(a + b i + c j + d k) = a^2 - 2 b^2 - 3 c^2 + 6 d^2 = (a^2 - 2 b^2) - 3 (c^2 - 2 d^2). D is a
  division algebra: 2 is not a square modulo 3, so a^2 - 2 b^2 has even 3-adic valuation and
  3 (c^2 - 2 d^2) has odd valuation, hence N vanishes only at 0. (The proof file contains
  kernel-checked lemmas `anisotropic` and `isUnit_of_ne_zero` saying exactly this.)
* G = SL_1(D) is the algebraic group over Q_3 whose points over an extension K are the elements of
  reduced norm 1 of D tensor K. Over the algebraic closure D becomes the algebra of 2 by 2
  matrices and G becomes SL_2, so G is absolutely quasi-simple (and simply connected). G is
  anisotropic over Q_3 because D is a division algebra (equivalently, G(Q_3) is compact). The
  groups SL_1(D), D a central division algebra over k, are the standard examples of anisotropic
  absolutely quasi-simple groups over a non-archimedean local field.
* G(k) is the group of the x in D with N(x) = 1.

How G(k) is written in Lean. `QuaternionAlgebra R c1 c2 c3` of Mathlib has i^2 = c1 + c2 i,
j^2 = c3, ij = k, ji = c2 j - k; with c1 = 2, c2 = 0, c3 = 3 this is D. Its `star` is the
quaternion conjugation a - b i - c j - d k, and star x * x = x * star x = N(x). `unitary D` is the
submonoid of the x with star x * x = 1 and x * star x = 1, that is the x with N(x) = 1; Mathlib
makes it a group (the inverse of x is star x). The proof file contains the kernel-checked lemma
`mem_unitary_iff`: x is in `unitary D` if and only if
x.re^2 - 2 x.imI^2 - 3 x.imJ^2 + 6 x.imK^2 = 1.

Reading choices:
* 'Is it known whether G(k) is necessarily perfect' is read as the yes-or-no question it embeds:
  is G(k) necessarily perfect?
* Perfect means perfect as an abstract group: the commutator subgroup is the whole group
  (`Group.IsPerfect`, defined in Mathlib as `commutator G = ⊤`).
* One instance is stated in place of the universal claim (see above); nothing else of the post is
  left out.

Why the instance fails (the argument of the proof file). Every x with N(x) = 1 has coordinates in
the 3-adic integers Z_3 (descent on the equation modulo 3). For such x, the class of a + b i
modulo 3 in the field F_9 = F_3[i], i^2 = 2, depends multiplicatively on x, because the i-free
part of a product is (a a' + 2 b b') + (a b' + b a') i up to multiples of 3; so x -> (a + b i mod 3)
is a homomorphism from G(k) to the abelian group of units of F_9. The proof file uses its square,
x -> a^2 - b^2 modulo 3, with values 1 and -1 in Z/3. The element 3 + 2 i has N = 9 - 8 = 1 and is
sent to -4 = -1, which is not 1; hence it is not a product of commutators. This is classical: the
commutator subgroup of SL_1(D) lies in the congruence subgroup of the elements congruent to 1
modulo the maximal ideal of the maximal order, and the quotient is cyclic of order 3 + 1 = 4.

The page had no answers in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_163339

/-- The quaternion algebra `D = (2, 3)` over the field `ℚ_[3]` of 3-adic numbers: basis `1, i, j, k`
with `i^2 = 2`, `j^2 = 3`, `k = ij = -ji`. It is a division algebra. -/
abbrev D : Type := QuaternionAlgebra ℚ_[3] 2 0 3

/-- The instance `G = SL_1(D)`, `k = ℚ_[3]` of the question: the group `G(k)` of the elements of
reduced norm 1 of `D` (the elements `x` with `star x * x = 1 = x * star x`) is perfect.
This is false; the proof file disproves it. -/
theorem main : Group.IsPerfect (unitary D) := by
  sorry

end OMA.S_mo_163339
