import Mathlib

/-!
# The generating series of the period-doubling sequence is algebraic of degree two over F_2(X)

Source: https://arxiv.org/abs/1807.11899, Lemma 9 (Narad Rampersad and Manon Stipulanti,
"The Formal Inverse of the Period-Doubling Sequence")

The period-doubling sequence d = (d_n), n ≥ 0, is defined (Definition 4 of the paper) by
d_n = ν_2(n + 1) mod 2, where ν_2 is the 2-adic valuation; it begins 0, 1, 0, 0, 0, 1, 0, 1, ...
and is the fixed point of the morphism 0 ↦ 01, 1 ↦ 00. Let D(X) = ∑_{n ≥ 0} d_n X^n be its
generating series, viewed as a formal power series over the field F_2 with two elements.
Lemma 9 states that

  X (1 + X^2) D(X)^2 + (1 + X^2) D(X) + X = 0   in F_2[[X]].

Modelling notes: F_2 is `ZMod 2`, the 2-adic valuation is `padicValNat 2`, and the terms d_n are
taken directly as elements of F_2 (the cast of ν_2(n + 1)). The paper goes on to study the
compositional inverse of D (Proposition 10 and later) and leaves a question about its zero
positions open; only Lemma 9 is stated here.
-/

namespace OMA.S_arxiv_1807_11899

open PowerSeries

/-- The period-doubling sequence, reduced modulo 2: d_n = ν_2(n + 1) mod 2. -/
def d (n : ℕ) : ZMod 2 := (padicValNat 2 (n + 1) : ZMod 2)

/-- The generating series D(X) = ∑ d_n X^n of the period-doubling sequence over F_2. -/
noncomputable def D : PowerSeries (ZMod 2) := PowerSeries.mk d

theorem main :
    (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2 + (1 + X ^ 2) * D + X = 0 := by
  sorry

end OMA.S_arxiv_1807_11899
