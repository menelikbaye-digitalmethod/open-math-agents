import Mathlib

/-!
# A308092: the binary weights of the self-describing sum sequence are weakly increasing

Source: https://oeis.org/A308092
Credit: @ivillar

Status: known result (Matthew Scroggs, Jun 2019; conjecture of Peter Kagey, May 2019)

A308092 (offset 1): the sum of the first n terms of the sequence is the concatenation of the first n
bits of the sequence read as binary, with a(1) = 1; data 1, 2, 3, 7, 14, 28, 56, 112, 224, ...
(in binary 1, 10, 11, 111, 1110, ...). The bits of the sequence are the binary representations of
its terms, written one after the other.

Conjecture (Peter Kagey, May 12 2019): the number of 1's in the binary representation of each
term is weakly increasing, i.e., A000120(a(n)) >= A000120(a(n-1)). The entry notes that this was
proved by Matthew Scroggs (Peter Kagey, Jun 19 2019).

Formalization: `binary x` is the binary representation of x, most significant bit first (0 is the
single bit 0), `stream a n` is the concatenation of the binary representations of
a(1), ..., a(n), and `readBinary` reads a list of bits as a binary number. Since every term has at
least one bit, the first n bits of the sequence are the first n entries of `stream a n`.
`IsA308092 a` is the definition of the entry: a(1) = 1, and for every n ≥ 1 the sum
a(1) + ... + a(n) is the number read from the first n bits. This determines the sequence (each new
term is forced by the earlier ones). `main` states, for every sequence with this property, that
A000120(a(n-1)) ≤ A000120(a(n)) for every n ≥ 2, with A000120 counted as the number of digits 1
in `Nat.digits 2`.
-/

namespace OMA.S_oeis_a308092

/-- The binary representation of x, most significant bit first; 0 is the single bit 0. -/
def binary (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The bits of a(1), ..., a(n), written one after the other. -/
def stream (a : ℕ → ℕ) (n : ℕ) : List ℕ :=
  ((List.range n).map (fun i => binary (a (i + 1)))).flatten

/-- The number whose binary representation, most significant bit first, is the list l. -/
def readBinary (l : List ℕ) : ℕ := Nat.ofDigits 2 l.reverse

/-- The defining property of A308092: a(1) = 1, and the sum of the first n terms is the number
read from the first n bits of the sequence. -/
def IsA308092 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, a i = readBinary ((stream a n).take n)

/-- A000120(x): the number of 1's in the binary representation of x. -/
def ones (x : ℕ) : ℕ := (Nat.digits 2 x).count 1

/-- The number of 1's in binary of the terms of A308092 is weakly increasing. -/
theorem main : ∀ a : ℕ → ℕ, IsA308092 a → ∀ n : ℕ, 2 ≤ n → ones (a (n - 1)) ≤ ones (a n) := by
  sorry

end OMA.S_oeis_a308092
