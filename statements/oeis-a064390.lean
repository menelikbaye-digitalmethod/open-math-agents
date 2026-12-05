import Mathlib

/-!
# OEIS A064390: exceptional exponents of double-error-correcting binary cyclic codes

Source: https://oeis.org/A064390
Credit: @journeyseeker29-dotcom

A064390 lists the numbers `2^k (2^n + 1)` and `2^k (4^n - 2^n + 1)`. The comment: "Call `m`
exceptional if the binary cyclic code of length `2^k - 1` with zeros `w` and `w^m` (`w` primitive in
`GF(2^k)`) is double-error-correcting for infinitely many `k`. It is conjectured that this sequence
(with the powers of 2 omitted) gives all exceptional `m`'s." This is the conjecture of Janwa,
McGuire and Wilson (J. Algebra 178 (1995)); it was proved by F. Hernando and G. McGuire, "Proof of a
conjecture on the sequence of exceptional numbers, classifying cyclic codes and APN functions",
J. Algebra 343 (2011), 78–92 (arXiv:0903.2016): the exceptional odd exponents are exactly the Gold
numbers `2^n + 1` and the Kasami–Welch numbers `4^n - 2^n + 1`. So this is a known result.

Reading choices:
* The code: words `c : Fin (2^k - 1) → ZMod 2` with `∑ c_i w^i = 0` and `∑ c_i w^(m i) = 0` in
  `GaloisField 2 k`, for a primitive `(2^k - 1)`-th root of unity `w`. "Double-error-correcting"
  means minimum distance `≥ 5`: every nonzero codeword has weight at least 5 (for two zeros this is
  the same as distance exactly 5, the definition used by Hernando–McGuire).
* `w` is existentially quantified; any two primitive elements give equivalent (permuted) codes, so
  this does not matter.
* Even `m` and powers of 2 (the OEIS normalisation): `w^(2^j t) = (w^t)^(2^j)` is a Frobenius
  conjugate, and for binary `c_i` we have `∑ c_i (w^t)^(i 2^j) = (∑ c_i w^(t i))^(2^j)`, so `m` and its
  odd part `t` give the same code; for `m = 2^j` the code is the Hamming code (distance 3). Hence the
  statement for all `m` not a power of 2 is equivalent to the odd case proved in the paper.
* Numerical sanity check (via the equivalent APN property of `x^m`, Carlet–Charpin–Zinoviev): for
  `m ≤ 60` and `3 ≤ k ≤ 11`, the members (3, 5, 6, 9, 10, 12, 13, …, 57) are APN for every `k` coprime
  to their parameter, the others only sporadically for small `k`.
-/

namespace OMA.S_oeis_a064390

/-- The binary cyclic code of length `2^k - 1` with zeros `w` and `w^m` is double-error-correcting
(minimum distance at least 5) for some primitive `w ∈ GF(2^k)`. -/
def DoubleErrorCorrecting (m k : ℕ) : Prop :=
  ∃ w : GaloisField 2 k, IsPrimitiveRoot w (2 ^ k - 1) ∧
    ∀ c : Fin (2 ^ k - 1) → ZMod 2, c ≠ 0 →
      (∑ i, algebraMap (ZMod 2) (GaloisField 2 k) (c i) * w ^ (i : ℕ)) = 0 →
      (∑ i, algebraMap (ZMod 2) (GaloisField 2 k) (c i) * w ^ (m * (i : ℕ))) = 0 →
      5 ≤ (Finset.univ.filter (fun i => c i ≠ 0)).card

/-- `m` is exceptional: double-error-correcting for infinitely many `k`. -/
def Exceptional (m : ℕ) : Prop := {k : ℕ | DoubleErrorCorrecting m k}.Infinite

/-- A064390 (Janwa–McGuire–Wilson conjecture, proved by Hernando–McGuire): a positive `m` that is not
a power of 2 is exceptional iff it is of the form `2^i (2^n + 1)` or `2^i (4^n - 2^n + 1)`. -/
theorem main : ∀ m : ℕ, 0 < m → (¬ ∃ j : ℕ, m = 2 ^ j) →
    (Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1)) := by
  sorry

end OMA.S_oeis_a064390
