import Mathlib

/-!
# Zagier's lemma: (t+f)/(t−f) with t^2 − 4m = f^2 versus d₁/d₂ with m = d₁d₂

Source: https://arxiv.org/abs/2101.06705 (Shingo Sugiyama, Low-lying zeros of symmetric power
L-functions weighted by symmetric square L-values; the unnumbered lemma in Appendix A.4,
Hyperbolic terms of Zagier's formula, cf. Zagier p. 113)

> Let m be a positive integer. Then, the set of a ∈ Z(S)_+^× − {1} such that a = (t+f)/(t−f)
> for some t ∈ Z and f ∈ N satisfying t^2 − 4m = f^2 is bijectively corresponds to the set of
> a ∈ Z(S)_+^× − {1} such that a = d_1/d_2 and m = d_1 d_2 for some d_1, d_2 ∈ N with d_1 ≠ d_2.

What is stated: for every finite set S of primes and every positive integer m, the two sets of
the lemma are equal (the correspondence is the identity a ↦ a, which is how the paper uses it to
rewrite a sum over a as a sum over t).

Conventions: N = positive integers (the paper writes N_0 for the nonnegative ones), so f ≥ 1 and
d₁, d₂ ≥ 1. Z(S)_+^× (positive units of the ring of S-integers) is `posSUnits S`: the positive
rationals a with `padicValRat p a = 0` for every prime p not in S; S is a `Finset ℕ` (its
non-prime elements play no role). The fractions are taken in ℚ with t, f, d₁, d₂ cast to ℚ.
-/

namespace OMA.S_arxiv_2101_06705

/-- `Z(S)_+^×`: positive rationals that are units at every prime outside `S`. -/
def posSUnits (S : Finset ℕ) : Set ℚ :=
  {a | 0 < a ∧ ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p a = 0}

theorem main : ∀ (S : Finset ℕ) (m : ℕ), 0 < m →
    {a : ℚ | a ∈ posSUnits S ∧ a ≠ 1 ∧ ∃ t : ℤ, ∃ f : ℕ, 0 < f ∧
        t ^ 2 - 4 * (m : ℤ) = (f : ℤ) ^ 2 ∧ a = ((t : ℚ) + f) / ((t : ℚ) - f)} =
    {a : ℚ | a ∈ posSUnits S ∧ a ≠ 1 ∧ ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≠ d₂ ∧
        m = d₁ * d₂ ∧ a = (d₁ : ℚ) / d₂} := by
  sorry

end OMA.S_arxiv_2101_06705
