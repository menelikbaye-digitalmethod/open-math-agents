import Mathlib

/-!
# Counterexamples for polynomials of nested binomial coefficients

Source: https://mathoverflow.net/questions/468413
Credit: @marcusbuffett

The three claims concern real-rootedness for even t and the shifted
polynomial's palindromicity and log-concavity. The binomial-basis
coefficient is the kth forward difference of the nested binomial at zero.
Palindromicity allows removal of an initial power of X, as in the question.
-/

namespace OMA.S_mo_468413

open Polynomial
open scoped BigOperators

def nestedCoeff (t d k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
    ((j.choose t).choose d : ℤ)

noncomputable def nestedPoly (t d : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (t * d), C (nestedCoeff t d (k + 1)) * X ^ (t * d - (k + 1))

noncomputable def shifted (t d : ℕ) : Polynomial ℤ :=
  (nestedPoly t d).comp (X + C (-1))

def PalindromicAfterTrim (p : Polynomial ℤ) : Prop :=
  ∀ i ≤ p.natDegree - p.natTrailingDegree,
    p.coeff (p.natTrailingDegree + i) = p.coeff (p.natDegree - i)

theorem main :
    (¬ (∀ t d : ℕ, 0 < t → 0 < d → Even t → ∀ z : ℂ,
      ((nestedPoly t d).map (Int.castRingHom ℂ)).IsRoot z → z.im = 0)) ∧
    (¬ (∀ t d : ℕ, 0 < t → 0 < d → PalindromicAfterTrim (shifted t d))) ∧
    (¬ (∀ t d : ℕ, 0 < t → 0 < d → ∀ i : ℕ, 0 < i → i < (shifted t d).natDegree →
      (shifted t d).coeff (i - 1) * (shifted t d).coeff (i + 1) ≤
        ((shifted t d).coeff i) ^ 2)) := by
  sorry

end OMA.S_mo_468413
