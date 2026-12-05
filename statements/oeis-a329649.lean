import Mathlib

/-!
# OEIS A329649: b(D) = Sum_{i=1..D} Kronecker(D,i) i^2 for D congruent to 0 or 1 mod 4

Source: https://oeis.org/A329649
Credit: Sudharsan Rajendiran

Let `D = A042948(n)` be the `n`-th positive integer congruent to `0` or `1` mod `4`; then
`a(n) = b(D) := Sum_{i=1..D} Kronecker(D,i) i^2`, where `Kronecker(D,i)` is the Kronecker symbol.
The entry (Jianing Song, Nov 2019) states three conjectures:
(a) there are no zeros in the sequence;
(b) if `D` is not of the form `k^2`, `5 k^2` or `2^t` (`t` odd, `t > 1`), then `4 D` divides `b(D)`;
if `D = 5 k^2`, then `4 k^2` divides `b(D)`;
(c) for a fundamental discriminant `D > 1` (A003658),
`Sum_{k >= 1} Kronecker(D,k)/k^2 = Pi^2 b(D) / D^(5/2)`.

Conventions: since `n ↦ A042948(n)` is a bijection onto the positive `D` with `D % 4 = 0` or
`D % 4 = 1`, we quantify directly over such `D`. For `n ≥ 1` the Kronecker symbol is
`(D/2)^(v_2(n)) * J(D | m)` where `m` is the odd part of `n`, `J` is `jacobiSym`, and `(D/2)` is
`0` for even `D`, `1` for `D ≡ ±1 (mod 8)` and `-1` for `D ≡ ±3 (mod 8)`. A positive fundamental
discriminant is a squarefree `D ≡ 1 (mod 4)`, or `D = 4 m` with `m` squarefree and
`m ≡ 2, 3 (mod 4)`. In (c) the series is stated with `HasSum` over `k + 1`, `k : ℕ`, in `ℝ`, and
`D^(5/2)` is written `D^2 * sqrt D`.
-/

namespace OMA.S_oeis_a329649

/-- The Kronecker symbol `(D/2)`. -/
def kron2 (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1

/-- The Kronecker symbol `(D/n)` for `n ≥ 1`: `(D/2)^(v_2 n)` times the Jacobi symbol of `D`
over the odd part of `n`. -/
def kronecker (D : ℤ) (n : ℕ) : ℤ :=
  kron2 D ^ (n.factorization 2) * jacobiSym D (n / 2 ^ (n.factorization 2))

/-- `b(D) = Sum_{i=1..D} Kronecker(D,i) i^2`. -/
def b (D : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 D, kronecker D i * (i : ℤ) ^ 2

/-- `D` is a term of A042948: a positive integer congruent to `0` or `1` mod `4`. -/
def IsDisc (D : ℕ) : Prop :=
  0 < D ∧ (D % 4 = 0 ∨ D % 4 = 1)

/-- `D` is a positive fundamental discriminant (the terms of A003658 together with `1`). -/
def IsFundamental (D : ℕ) : Prop :=
  (D % 4 = 1 ∧ Squarefree D) ∨ (∃ m : ℕ, D = 4 * m ∧ Squarefree m ∧ (m % 4 = 2 ∨ m % 4 = 3))

theorem main :
    (∀ D : ℕ, IsDisc D → b D ≠ 0) ∧
    (∀ D : ℕ, IsDisc D → ¬ IsSquare D → (¬ ∃ k : ℕ, D = 5 * k ^ 2) →
      (¬ ∃ t : ℕ, Odd t ∧ 1 < t ∧ D = 2 ^ t) → (4 * D : ℤ) ∣ b D) ∧
    (∀ k : ℕ, 1 ≤ k → (4 * k ^ 2 : ℤ) ∣ b (5 * k ^ 2)) ∧
    (∀ D : ℕ, 1 < D → IsFundamental D →
      HasSum (fun k : ℕ => (kronecker D (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2)
        (Real.pi ^ 2 * (b D : ℝ) / ((D : ℝ) ^ 2 * Real.sqrt D))) := by
  sorry

end OMA.S_oeis_a329649
