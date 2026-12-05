import Mathlib

/-!
# Reflection identities for Hurwitz zeta values and lattice sums (Fedosova–Klinger-Logan)

Source: https://arxiv.org/abs/2307.03144 (Ksenia Fedosova, Kim Klinger-Logan, Shifted convolution
sums motivated by string theory, Section 2, Lemma 2.1, label lemma:Hurwitz_equality)

> For κ ∈ ℤ with κ sufficiently large and a ∈ ℂ with Re(a) ∈ (0,1),
> ∑_{m ∈ ℤ} (m+a)^{−κ} = ζ(κ,a) + e^{πiκ} ζ(κ,1−a).
> [...] For the following lemma, we write ∑_{m ∈ ℤ} (m+a)^{−κ} and ∑_{m ∈ ℤ} (m+a)^{−κ} log|m+a|
> in the sense of meromorphic continuation as in [the display above].
>
> Lemma. For κ ∈ −ℕ₀ and any a ∈ ℂ,
> ζ(κ, 1−a) = (−1)^{κ+1} ζ(κ, a)
> and for any κ ∈ ℤ and a ∈ ℂ ∖ ℤ,
> ∑_{m ∈ ℤ} (m+a)^{−κ} = (−1)^κ ∑_{m ∈ ℤ} (m−a)^{−κ}
> and
> ∑_{m ∈ ℤ} (m+a)^{−κ} log|m+a| = (−1)^κ ∑_{m ∈ ℤ} (m−a)^{−κ} log|m−a|.
> Moreover, for a ∈ ℂ ∖ ℤ and κ ∈ −ℕ₀,
> ∑_{m ∈ ℤ} (m+a)^{−κ} = 0.

What is stated: a special case of each of the four claims of the lemma.
1. The first identity for κ = −k (k ∈ ℕ) and real a with 0 < a < 1 (special case: the paper
   allows any complex a); note (−1)^{κ+1} = (−1)^{k+1}.
2. and 3. The two lattice-sum identities for κ ≥ 2 and every a ∈ ℂ ∖ ℤ (special case: the range
   κ ≥ 2 where both series converge absolutely, so that they are ordinary sums and no meromorphic
   continuation is involved; the paper allows every κ ∈ ℤ).
4. The vanishing for κ = −k (k ∈ ℕ) and real a with 0 < a < 1 (special case), where the sum is,
   as the paper says, the continued value ζ(κ,a) + e^{πiκ} ζ(κ,1−a) of the display above.

Conventions: ζ(s, a) is Mathlib's `hurwitzZeta (a : UnitAddCircle) s`; for 0 ≤ a ≤ 1 it is the
meromorphic continuation of ∑_{n ≥ 0} (n+a)^{−s} (`hasSum_hurwitzZeta_of_one_lt_re`), i.e. the
classical Hurwitz zeta function used in the paper. Integer powers are `zpow`; |m+a| is the complex
absolute value ‖m+a‖; series over ℤ are `tsum`.
-/

namespace OMA.S_arxiv_2307_03144

open HurwitzZeta Complex

theorem main :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ k : ℕ,
      hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) =
        (-1) ^ (k + 1) * hurwitzZeta (a : UnitAddCircle) (-(k : ℂ))) ∧
    (∀ a : ℂ, (∀ n : ℤ, a ≠ n) → ∀ κ : ℤ, 2 ≤ κ →
      ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) = (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ)) ∧
    (∀ a : ℂ, (∀ n : ℤ, a ≠ n) → ∀ κ : ℤ, 2 ≤ κ →
      ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) * Real.log ‖(m : ℂ) + a‖ =
        (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ) * Real.log ‖(m : ℂ) - a‖) ∧
    (∀ a : ℝ, 0 < a → a < 1 → ∀ k : ℕ,
      hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) +
        Complex.exp (Real.pi * I * (-(k : ℂ))) *
          hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) = 0) := by
  sorry

end OMA.S_arxiv_2307_03144
