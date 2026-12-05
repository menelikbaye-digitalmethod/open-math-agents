import Mathlib

/-!
# A192851: Integers n such that 6n, 36n, and 216n fall between pairs of twin primes, that is, 6n-1, 6n+1, 36n-1, 36n+1, 216n-1, and 216n+1 are prime.

Source: https://oeis.org/A192851
Credit: @sobrien032

Definition (Andrea Raffetti, 2011): the sequence lists, in increasing order, the integers
`n` for which all six displayed values are positive primes. The values are computed in
`ℤ`. An integer is a positive prime if it is the image of a natural prime in `ℤ`.
The condition `0 < n` is automatic for members because `6n - 1` must be a positive
prime. The offset entry is `1,1`: the enumeration starts at index 1, and that first
term is already greater than 1 (it is 2). The claim concerns the set of values,
so there is no need to define an indexed term.

Charles R Greathouse IV's comment (July 24, 2011):
"Infinite under Dickson's conjecture."

Dickson's conjecture is read in its standard one-variable form. For every finite family
of integer linear forms `a i * n + b i` with positive leading coefficients, assume
that for every prime `p` some integer input avoids divisibility by `p` in every form.
Then all the forms take positive prime values simultaneously at infinitely many
positive integer inputs. The OEIS claim is the implication from this conjecture to
infinitude of the set of values of A192851.
-/

namespace OMA.S_oeis_a192851

/-- A prime in the usual positive sense, represented as an integer. -/
def PositivePrime (z : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) = z

/-- The set of integers listed in A192851. -/
def members : Set ℤ :=
  {n | 0 < n ∧
    PositivePrime (6 * n - 1) ∧ PositivePrime (6 * n + 1) ∧
    PositivePrime (36 * n - 1) ∧ PositivePrime (36 * n + 1) ∧
    PositivePrime (216 * n - 1) ∧ PositivePrime (216 * n + 1)}

/-- Dickson's conjecture for arbitrary finite families of integer linear forms. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i, ¬ (p : ℤ) ∣ a i * n + b i) →
    {n : ℤ | 0 < n ∧ ∀ i, PositivePrime (a i * n + b i)}.Infinite

/-- The sequence has infinitely many terms under Dickson's conjecture. -/
theorem main : DicksonConjecture → members.Infinite := by
  sorry

end OMA.S_oeis_a192851
