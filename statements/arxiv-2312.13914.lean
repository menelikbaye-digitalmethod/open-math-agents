import Mathlib

/-!
# Primitive integral points on the cone xy = z²

Source: https://arxiv.org/abs/2312.13914 (Tim Santens, Manin's conjecture for integral points on
toric varieties, Section 6.3 Examples, subsection Infinite Brauer group)

> Let $U := \Spec \Q[x,y,z]/(xy = z^2) \setminus \{x = y = z = 0\}$. [...] if
> $\mathcal{U} := \Spec \Z[x,y,z]/(xy = z^2) \setminus \{x = y = z = 0\}$ is the obvious integral
> model then integral points on $\mathcal{U}$ correspond to triples $(x,y,z) \in \Z^3$ with
> $\gcd(x,y,z) = 1$. This implies that integral points are of the form $(\pm u^2, \pm v^2, uv)$
> for coprime $u, v \in \Z$, well-defined up to multiplication by $-1$.

What is stated: the arithmetic content of the claim, for the triples `(x, y, z) ∈ ℤ³` with
`x * y = z ^ 2` and `gcd(x, y, z) = 1` (the integral points of the model, as identified in the
quoted text): (1) every such triple is `(ε u², ε v², u v)` with `ε = ±1` and `u, v` coprime;
(2) conversely every such expression is a triple of this kind; (3) the pair `(u, v)` is
determined up to multiplication by `−1` (and `ε` is then determined by the triple). The two signs
`±` in the quote are the same sign `ε`: since `x * y = z ^ 2 ≥ 0`, opposite signs only occur when
one coordinate is `0`, and that case is also covered by a common sign. The scheme-theoretic
identification of integral points with such triples is not formalized here.

Conventions: all variables are integers (`ℤ`). `gcd(x, y, z) = 1` is written as: every common
divisor `d` of `x`, `y`, `z` is a unit (`IsUnit d`, i.e. `d = ±1`). Coprime `u, v` is
`IsCoprime u v` (for integers this is `Int.gcd u v = 1`).
-/

namespace OMA.S_arxiv_2312_13914

theorem main :
    (∀ x y z : ℤ, x * y = z ^ 2 → (∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d) →
      ∃ ε u v : ℤ, (ε = 1 ∨ ε = -1) ∧ IsCoprime u v ∧
        x = ε * u ^ 2 ∧ y = ε * v ^ 2 ∧ z = u * v) ∧
    (∀ ε u v : ℤ, (ε = 1 ∨ ε = -1) → IsCoprime u v →
      (ε * u ^ 2) * (ε * v ^ 2) = (u * v) ^ 2 ∧
        (∀ d : ℤ, d ∣ ε * u ^ 2 → d ∣ ε * v ^ 2 → d ∣ u * v → IsUnit d)) ∧
    (∀ ε u v ε' u' v' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      IsCoprime u v → IsCoprime u' v' →
      ε * u ^ 2 = ε' * u' ^ 2 → ε * v ^ 2 = ε' * v' ^ 2 → u * v = u' * v' →
      ε = ε' ∧ ((u' = u ∧ v' = v) ∨ (u' = -u ∧ v' = -v))) := by
  sorry

end OMA.S_arxiv_2312_13914
