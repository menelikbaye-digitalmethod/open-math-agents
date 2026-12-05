import Mathlib

/-!
# Eventual polynomiality of a fixed coefficient of powers

Uwe Nagel, *Rationality of Equivariant Hilbert Series and Asymptotic
Properties*, Lemma 5.17.
https://arxiv.org/abs/2006.13083

If an integer polynomial has constant coefficient zero or one, then the
coefficient of any fixed degree in its nth power agrees with a rational
polynomial in n for all sufficiently large n. Negative degrees have
coefficient zero.
-/

namespace OMA.S_arxiv_2006_13083

def integerCoeff (f : Polynomial ℤ) (j : ℤ) : ℤ :=
  if 0 ≤ j then f.coeff j.toNat else 0

theorem main : ∀ f : Polynomial ℤ, (f.coeff 0 = 0 ∨ f.coeff 0 = 1) →
    ∀ j : ℤ, ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      p.eval (n : ℚ) = (integerCoeff (f ^ n) j : ℚ) := by
  sorry

end OMA.S_arxiv_2006_13083
