import Mathlib

/-!
# Products of smooth manifolds and locally ringed spaces

MathOverflow 403114 asks whether the manifold product is the product of the
associated locally ringed spaces over the real field.
https://mathoverflow.net/questions/403114

We state the comparison at the origin for two real lines. The algebraic product
stalk is the tensor product of their smooth germ rings localized at the kernel
of evaluation at the origin. Its elements are fractions of finite sums of
separated smooth germs, with denominator nonzero at the origin. The claim is
surjectivity of the comparison to the smooth germ ring of the plane. Smooth
cutoffs give global smooth representatives for the germs, and equality is
taken on some neighborhood of the origin.
-/

open Filter Topology
open scoped ContDiff

namespace OMA.S_mo_403114

theorem main :
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
      ∃ (p q : ℕ) (a b : Fin p → ℝ → ℝ) (c d : Fin q → ℝ → ℝ),
        (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
        (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (d i)) ∧
        (∑ i, c i 0 * d i 0) ≠ 0 ∧
        ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
          f z * (∑ i, c i z.1 * d i z.2) = ∑ i, a i z.1 * b i z.2 := by
  sorry

end OMA.S_mo_403114
