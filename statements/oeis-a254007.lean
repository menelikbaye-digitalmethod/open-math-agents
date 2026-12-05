import Mathlib

/-!
# A254007: Cardinality of the set of equivalence classes of the set X_n of finite integer sequences {x_1 = 0, x_2, ..., x_n} satisfying |x_k - x_{k+1}| = 1, where two such sequences are deemed equivalent if they are permutations of each other.

Source: https://oeis.org/A254007 (OEIS Foundation, CC BY-SA 4.0)
Credit: @EmadY

Entry (John J. Harrison), offset 0. Data: 1, 1, 2, 4, 7, 13, 22, 40, 66, 118, 192, 338, ...
David Radcliffe (May 03 2015), in the formula section:
  G.f.: ((1-x)^3 * (1+x)^2 * (1+x-x^2)) / ((1-x-x^2) * (1-2*x^2)^2) (conjectured).

Formalization notes:
* A sequence x_1, ..., x_n is `x : Fin n → ℤ`, with `x ⟨k - 1, _⟩` the term x_k. It lies in X_n
  when its first term is 0 (when n >= 1) and consecutive terms differ by exactly 1.
* Two sequences of the same length are permutations of each other exactly when they have the
  same multiset of terms, `Multiset.map x Finset.univ.val`. So the equivalence classes of X_n
  correspond to the multisets of terms of the sequences in X_n, and a(n) is the number of such
  multisets.
* For n = 0, X_0 holds only the empty sequence, so a(0) = 1, as in the entry.
* This reading reproduces the data of the entry (brute force for n <= 16).
* The g.f. is Sum_{n >= 0} a(n) x^n. Its denominator has constant term 1, so the conjecture is
  stated as denominator times series equals numerator, in the formal power series ring over the
  integers.
-/

namespace OMA.S_oeis_a254007

open PowerSeries

/-- The sequence `x_1, ..., x_n` lies in X_n: it starts at 0 and consecutive terms differ by
exactly 1. -/
def InX {n : ℕ} (x : Fin n → ℤ) : Prop :=
  (∀ h : 0 < n, x ⟨0, h⟩ = 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → |x i - x j| = 1

/-- A254007(n): the number of equivalence classes of X_n, that is, the number of distinct
multisets of terms of the sequences in X_n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {M : Multiset ℤ | ∃ x : Fin n → ℤ, InX x ∧ Multiset.map x Finset.univ.val = M}

/-- Radcliffe's conjectured generating function for A254007. -/
theorem main :
    (1 - X - X ^ 2) * (1 - 2 * X ^ 2) ^ 2 * mk (fun n => (a n : ℤ)) =
      ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X - X ^ 2) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a254007
