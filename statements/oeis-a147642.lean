import Mathlib

/-!
# OEIS A147642: numbers C which generate successive records of the ABC merit function, admitting only C that are powers of 23

Source: https://oeis.org/A147642
-- Credit: @max-otc

Triples (A,B,C) satisfy A+B=C and gcd(A,B)=1, with A, B positive. The merit is
L(A,B,C) = log(C) / log(rad(A*B*C)), where rad is the squarefree kernel (A007947).
Only C of the form 23^x (x ≥ 1) are admitted. C = 23^x is a record if some admissible
triple for C has a merit strictly larger than that of every admissible triple for every
smaller admitted C' = 23^y (1 ≤ y < x). The sequence (offset 1) lists these records in
increasing order, and its listed data are 23, 529, 12167, 6436343.

Claim formalized: the records C ≤ 6436343 are exactly 23, 529, 12167 and 6436343,
that is, these are the first four terms.

Conventions: `rad n` is the product of the prime factors of `n`; `merit A B` is
`Real.log (A+B) / Real.log (rad (A*B*(A+B)))`.
-/

namespace OMA.S_oeis_a147642

/-- The squarefree kernel: the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The merit of the triple `(A, B, A+B)`: `log C / log rad(A*B*C)` with `C = A+B`. -/
noncomputable def merit (A B : ℕ) : ℝ :=
  Real.log ((A + B : ℕ) : ℝ) / Real.log ((rad (A * B * (A + B)) : ℕ) : ℝ)

/-- `(A, B, C)` is an admissible triple: `A, B > 0`, `A + B = C`, `gcd(A, B) = 1`. -/
def IsPair (A B C : ℕ) : Prop := 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B

/-- `23^x` is a record: some admissible triple for `23^x` has merit strictly greater than
every admissible triple for each `23^y` with `1 ≤ y < x`. -/
def IsRecord (x : ℕ) : Prop :=
  1 ≤ x ∧ ∃ A B : ℕ, IsPair A B (23 ^ x) ∧
    ∀ y : ℕ, 1 ≤ y → y < x → ∀ A' B' : ℕ, IsPair A' B' (23 ^ y) → merit A' B' < merit A B

theorem main :
    {C : ℕ | (∃ x : ℕ, IsRecord x ∧ C = 23 ^ x) ∧ C ≤ 6436343} =
      ({23, 529, 12167, 6436343} : Set ℕ) := by
  sorry

end OMA.S_oeis_a147642
