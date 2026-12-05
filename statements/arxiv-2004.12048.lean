import Mathlib

/-!
# Symmetries of the cyclic abelian anyon models of odd prime power order

Source: https://arxiv.org/abs/2004.12048, Lemma 3.4 and Theorem 3.6 (1) (in "In and around
Abelian anyon models")

For an odd prime `p` and `r ≥ 1`, the prime abelian anyon models `A_{p^r}` have underlying
group `ℤ/p^r` and quadratic form `q : ℤ/p^r → ℚ/ℤ` with `q(1) = m / p^r`, where `1 ≤ m < p`,
`(m, p) = 1` and the Legendre symbol `(2m / p)` is `1` (Theorem 3.1 (a)(1)); hence
`q(a) = m a² / p^r` mod 1. The topological symmetry group of an abelian anyon model is the
group of group automorphisms `γ` of the underlying group preserving `q` (`q (γ x) = q x`
mod 1). Theorem 3.6 (1) says this group is `ℤ₂`; its proof reduces to `j² ≡ 1 (mod p^r)`
for `j = f 1` and uses Lemma 3.4.

Lemma 3.4: for an odd prime `p`, `k ≥ 1` and an integer `a` prime to `p`, the congruence
`x² ≡ a (mod p^k)` has no solution if `(a / p) = -1`, and exactly two solutions `x₁`, `-x₁`
if `(a / p) = 1`.

Modelling notes. `ℚ/ℤ` is modelled as `AddCircle (1 : ℚ)`, and `q a` is the class of
`m * (a.val)^2 / p^r` (well defined, since the value mod 1 does not depend on the lift of
`a`). Theorem 3.6 (1) is stated as: the set of additive group automorphisms of `ZMod (p^r)`
preserving `q` is exactly `{id, -id}` (two distinct elements, so the group has order 2).
Only parts (1) of Theorem 3.6 and Lemma 3.4 are formalized; the `p = 2` and other families
are not. `main` is the conjunction of Lemma 3.4 and Theorem 3.6 (1).
-/

namespace OMA.S_arxiv_2004_12048

/-- The quadratic form `q(a) = m a² / p^r` with values in `ℚ/ℤ` (as `AddCircle (1 : ℚ)`) on
the cyclic group `ZMod (p^r)`. -/
noncomputable def q (p r m : ℕ) (a : ZMod (p ^ r)) : AddCircle (1 : ℚ) :=
  (((m * a.val ^ 2 : ℕ) : ℚ) / ((p : ℚ) ^ r) : ℚ)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k : ℕ, 1 ≤ k → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
      (legendreSym p a = -1 → ∀ x : ZMod (p ^ k), x ^ 2 ≠ (a : ZMod (p ^ k))) ∧
      (legendreSym p a = 1 → ∃ x : ZMod (p ^ k), x ≠ -x ∧
        {y : ZMod (p ^ k) | y ^ 2 = (a : ZMod (p ^ k))} = {x, -x})) ∧
    (∀ (p r m : ℕ) [Fact p.Prime], p ≠ 2 → 1 ≤ r → 1 ≤ m → m < p →
      legendreSym p (2 * m) = 1 →
      {f : ZMod (p ^ r) ≃+ ZMod (p ^ r) | ∀ a, q p r m (f a) = q p r m a} =
        {AddEquiv.refl _, AddEquiv.neg _} ∧
      AddEquiv.refl (ZMod (p ^ r)) ≠ AddEquiv.neg _) := by
  sorry

end OMA.S_arxiv_2004_12048
