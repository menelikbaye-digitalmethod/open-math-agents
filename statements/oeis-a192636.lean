import Mathlib

/-!
# A192636: Powerful sums of two powerful numbers.

A number is *powerful* if it is 1 or every prime in its factorization occurs
to a power at least 2. Sequence A192636 lists the numbers which are both
powerful and a sum of two powerful numbers:
8, 9, 16, 25, 32, 36, 64, 72, 81, 100, 108, 121, 125, 128, 144, 169, ...

Conjecture (Browning & Valckenborgh, Conjecture 1 and equation (14)):
a(n) ~ k * n^2, where k ≈ 0.139485255. Their Theorems 1 and 2 establish
upper and lower asymptotic bounds.

Formalization notes:
- `Powerful n` is `1 ≤ n` and (`n = 1` or every prime factor occurs with
  exponent ≥ 2, via `Nat.factorization`).
- A term is a powerful number which is a sum of two powerful numbers; the
  existential over the summands is bounded by `n` (both summands are ≤ n),
  so the predicate is decidable.
- The constant is stated in the interval-existential form used by other
  merged statements with inexact constants: there exists k in
  [0.139485, 0.139486) with a(n) ~ k * n^2. The source gives k only
  approximately (0.139485255), so no exact closed form is asserted.
- The definition was verified numerically against OEIS: it reproduces the
  first 55 terms exactly. The ratio a(n)/n^2 decreases slowly
  (0.405 at n = 55, 0.276 at n = 700) toward the conjectured k.

Source: https://oeis.org/A192636
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a192636

open Filter Topology Asymptotics

/-- A number is powerful if it is 1 or every prime factor occurs with
exponent at least 2. -/
def Powerful (n : ℕ) : Prop :=
  1 ≤ n ∧ (n = 1 ∨ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p)

/-- `mem n` holds iff `n` is a term of A192636: `n` is powerful and a sum
of two powerful numbers. -/
def mem (n : ℕ) : Prop :=
  Powerful n ∧ ∃ a ∈ Finset.range (n + 1), ∃ b ∈ Finset.range (n + 1),
    Powerful a ∧ Powerful b ∧ a + b = n

instance : DecidablePred Powerful := fun n => by
  unfold Powerful
  infer_instance

instance : DecidablePred mem := fun n => by
  unfold mem
  infer_instance

/-- `a n` is the n-th term of A192636, in OEIS 1-indexing. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth mem (n - 1)

theorem main : ∃ k : ℝ, 0.139485 ≤ k ∧ k < 0.139486 ∧
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => k * n ^ 2) := by
  sorry

end OMA.S_oeis_a192636
