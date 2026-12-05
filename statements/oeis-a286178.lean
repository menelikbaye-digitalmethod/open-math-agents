import Mathlib

/-!
# A286178: Denominator of Sum_{i=1..n}(A285388(i)*A285389(i+1))/(A285388(i+1)*A285389(i))

Source: https://oeis.org/A286178
Author of the entry: Ralf Steiner, May 04 2017.

Conjecture (from the entry): "Conjecture: the factorization of a(n) contains all primes
5 < p < 2*(n+1)^2."

Formalization notes.
* A285388(n) and A285389(n) are the numerator and the denominator of
  (1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k, as in their %N and %F lines; they are the
  numerator and denominator of a rational number in lowest terms (`Rat.num`, `Rat.den`).
* Offset 1: `a n` is the denominator (`Rat.den`, lowest terms) of the rational sum over
  i = 1..n of (A285388(i)*A285389(i+1))/(A285388(i+1)*A285389(i)).
* "The factorization of a(n) contains the prime p" is read as p divides a(n). The conjecture
  is stated for every n >= 1 and every prime p with 5 < p < 2*(n+1)^2.
-/

namespace OMA.S_oeis_a286178

/-- A285388(n): numerator of (1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k. -/
noncomputable def A285388 (n : ℕ) : ℤ :=
  ((∑ k ∈ Finset.range (n ^ 2), ((Nat.choose (2 * k) k : ℚ) / 4 ^ k)) / n).num

/-- A285389(n): denominator of (1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k. -/
noncomputable def A285389 (n : ℕ) : ℕ :=
  ((∑ k ∈ Finset.range (n ^ 2), ((Nat.choose (2 * k) k : ℚ) / 4 ^ k)) / n).den

/-- A286178(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc 1 n,
    ((A285388 i * A285389 (i + 1) : ℚ) / (A285388 (i + 1) * A285389 i))).den

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → 5 < p → p < 2 * (n + 1) ^ 2 → p ∣ a n := by
  sorry

end OMA.S_oeis_a286178
