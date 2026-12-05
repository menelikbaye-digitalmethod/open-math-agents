import Mathlib

/-!
# A189034: Positions of 0 in the zero-one sequence s based on the lower Wythoff sequence

Source: https://oeis.org/A189034
Author of the entry: Clark Kimberling, Apr 15 2011.

Name (from the entry): "Positions of 0 in the zero-one sequence s based on the sequence lower
Wythoff sequence p: s(p(k))=s(k); s(q(k))=1-s(k); s(1)=0, q=(upper Wythoff sequence)."

Conjecture (from the entry): "It is conjectured at A095076 that the zero-sequence s is A095076."
(A095076: parity of 1-fibits in the Zeckendorf expansion; the conjecture there is by
Clark Kimberling, Apr 15 2011.)

Formalization notes.
* `p k = ⌊k φ⌋` is the lower Wythoff sequence A000201 and `q k = ⌊k φ^2⌋` the upper Wythoff
  sequence A001950, for k ≥ 1, with `φ` the golden ratio.
* `zpar m` is A095076(m): the number of terms of the Zeckendorf representation of m
  (Mathlib's `Nat.zeckendorf m` lists the indices of the Fibonacci numbers used), mod 2.
* Offsets: s starts at s(1) = 0 while A095076 has offset 0 with A095076(0) = 0, and the
  identification in the data is s(n) = A095076(n-1) (positions of 0 in s are 1, 5, 7, 8, ...
  and zeros of A095076 are at 0, 4, 6, 7, ...). So "s is A095076" is stated as
  s(n) = zpar(n-1) for n ≥ 1.
* The rules s(1) = 0, s(p(k)) = s(k), s(q(k)) = 1 - s(k) (k ≥ 1) determine s, since the lower
  and upper Wythoff sequences partition the positive integers. The statement says both that
  `n ↦ zpar (n-1)` obeys these rules and that every s : ℕ → ℕ obeying them agrees with it
  at every n ≥ 1.
-/

namespace OMA.S_oeis_a189034

open Real

/-- Lower Wythoff sequence A000201: floor(k * phi). -/
noncomputable def p (k : ℕ) : ℕ := ⌊(k : ℝ) * goldenRatio⌋₊

/-- Upper Wythoff sequence A001950: floor(k * phi^2). -/
noncomputable def q (k : ℕ) : ℕ := ⌊(k : ℝ) * goldenRatio ^ 2⌋₊

/-- A095076(m): parity of the number of 1-fibits in the Zeckendorf expansion of m. -/
def zpar (m : ℕ) : ℕ := (Nat.zeckendorf m).length % 2

/-- The rules defining the zero-one sequence s of A189034. -/
def Rules (s : ℕ → ℕ) : Prop :=
  s 1 = 0 ∧ (∀ k : ℕ, 1 ≤ k → s (p k) = s k) ∧ (∀ k : ℕ, 1 ≤ k → s (q k) = 1 - s k)

theorem main :
    Rules (fun n => zpar (n - 1)) ∧
      ∀ s : ℕ → ℕ, Rules s → ∀ n : ℕ, 1 ≤ n → s n = zpar (n - 1) := by
  sorry

end OMA.S_oeis_a189034
