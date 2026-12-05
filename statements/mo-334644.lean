import Mathlib

/-!
# Differentiating $(x-1)(x-g)\dotsb(x-g^{d-1})Q(x)$

Source: https://mathoverflow.net/questions/334644
Credit: @Aryan-Poonacha

Seva asks: How large can the degree of $Q$ be under these assumptions?
I leave out the variant imposing the derivative conditions only through $K < \deg Q$.
The question had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own. Degrees in the maximum range over nonzero polynomials.
-/

namespace OMA.S_mo_334644

open Polynomial

universe u

theorem main : ∀ {K : Type u} [Field K] [CharZero K]
    (g : K) (hg : g ≠ 0) (horder : ∀ j : ℕ, 0 < j → g ^ j ≠ 1)
    (d m : ℕ) (hd : 0 < d) (hm : 1 < m) (hmd : 2 * m < d),
    let f : K[X] := ∏ i ∈ Finset.range d, (X - C (g ^ i))
    IsGreatest {q : ℕ | ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree = q ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ q → ∃ P R : K[X],
        (derivative^[k]) (Q * f) = P * f + R ∧ R.degree < (m : WithBot ℕ)} 0 := by
  sorry

end OMA.S_mo_334644
