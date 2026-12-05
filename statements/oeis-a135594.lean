import Mathlib

/-!
# Bala's exponential continued fraction for the secant transform

A135594 is Vladeta Jovovic's signed binomial transform of the positive secant
numbers, divided by powers of two. Peter Bala conjectured this exponential
continued fraction in 2019. Its h-th partial numerator vanishes at zero, so a
depth-n truncation suffices to read the coefficient of degree n. The second
conclusion gives a counterexample to Bala's separate proposal from 2023 that
the terms starting with index one have period dividing the totient of every
modulus other than a power of two. Here the totient of 25 is 20.
-/

namespace OMA.S_oeis_a135594
open Finset PowerSeries
open scoped PowerSeries

noncomputable def secant (i : ℕ) : ℚ :=
  ((2*i).factorial:ℚ)*PowerSeries.coeff (2*i) (PowerSeries.cos ℚ)⁻¹

noncomputable def seq (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n+1), (-1:ℚ)^(n-i)*(n.choose i:ℚ)*secant i)/2^n

noncomputable def eExp (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.rescale a (PowerSeries.exp ℚ)

noncomputable def cfTail (depth h : ℕ) : ℚ⟦X⟧ :=
  match depth with
  | 0 => PowerSeries.C (1/2:ℚ)
  | d+1 => (2-(1-eExp (-4*(h+1:ℚ)))*cfTail d (h+1))⁻¹

theorem main :
    (∀ n, PowerSeries.coeff n (2*eExp (-1)*cfTail n 0) = seq n/(n.factorial:ℚ)) ∧
    (seq 1=0 ∧ ∃m:ℤ, seq 21=(m:ℚ) ∧ m%25=20) ∧
    ¬ ∃ d:ℕ, d ∣ Nat.totient 25 ∧ ∀ n:ℕ, 1≤n →
      ∃ z:ℤ, seq (n+d)=seq n+25*(z:ℚ) := by
  sorry

end OMA.S_oeis_a135594
