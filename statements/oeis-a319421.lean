import Mathlib

/-!
# A319421: Triangle read by rows: T(n,k) (1 <= k <= n) = one-half of the number of binary vectors of length n and cuts-resistance k.

Source: https://oeis.org/A319421
Credit: @kristianstoyl

Comment of A319421 (N. J. A. Sloane, the author of the entry, Sep 23 2018), verbatim:
  Conjecture (Sloane): Sum_{i = 1..n} i * T(n,i) = A189391(n).

The sequences involved.
* A319416: Cuts-resistance of n: number of applications of Lenormand's "raboter" map needed to
  transform the binary expansion of n to the empty string. From its comments: "If S is a binary
  string with successive runs of lengths b,c,d,e,..., the "raboter" map sends S to the binary
  string with successive runs of lengths b-1,c-1,d-1,e-1,... Runs of length 0 are omitted". For
  A319421 the same count is applied to all 2^n binary vectors of length n (leading zeros
  allowed, see A319420).
* A319421 (offset 1, rows 1; 1, 1; 1, 2, 1; 1, 4, 2, 1; 1, 6, 6, 2, 1; 1, 10, 11, 7, 2, 1; ...).
* A189391 (offset 0, data 0, 1, 3, 8, 19, 44, 98, 216, 467, 1004, ...): The minimum possible
  value for the apex of a triangle of numbers whose base consists of a permutation of the
  numbers 0 to n, and each number in a higher row is the sum of the two numbers directly below
  it.

Formalisation. A binary vector is a `List Bool`. `raboter` deletes the first bit of every
maximal constant run, which shortens every run by 1 and drops the runs of length 1.
`resistance w` is the number of applications of `raboter` needed to reach the empty list
(`steps` carries a fuel bound equal to the length; every application to a nonempty list deletes
at least one bit, so the fuel never runs out). `count n k` is the number of the 2^n vectors of
length n, enumerated as the functions `Fin n → Bool`, whose cuts-resistance is k, and
T(n,k) = count n k / 2 as a rational number (the count is even for n >= 1, because
complementing all bits does not change the cuts-resistance). `apex n f` is the top entry of the
triangle of sums with base f 0, ..., f n, `score n σ` is that apex for the base
σ(0), ..., σ(n), and A189391(n) is the least value of `score n σ` over all permutations σ of
{0, ..., n}. The definitions of `raboter`, `steps`, `resistance`, `apex` and `score` are those of
the statement of the companion conjecture in A189391 (statements/oeis-a189391.lean).

The conjecture is stated for every row n >= 1 of the triangle. The sum is over 1 <= i <= n
exactly as written (the cuts-resistance of a vector of length n >= 1 lies between 1 and n).
There is no natural subtraction.

Data check (Lean evaluation and an independent script). `count n k / 2` reproduces all 78 DATA
terms of A319421 (rows n = 1..12), and each of those counts is even. The minimum of the apex
over all permutations of {0, ..., n} was computed by exhaustive search for n = 0..8 and equals
the DATA of A189391. The conjectured identity was confirmed for the rows n = 1..12 against the
DATA of A189391.
-/

namespace OMA.S_oeis_a319421

/-- Keep a bit exactly when it repeats its predecessor. -/
def keepRepeats : Bool → List Bool → List Bool
  | _, [] => []
  | a, b :: w => if a = b then b :: keepRepeats b w else keepRepeats b w

/-- Lenormand's raboter map: delete the first bit of every maximal constant run. -/
def raboter : List Bool → List Bool
  | [] => []
  | b :: w => keepRepeats b w

/-- Number of applications of `raboter` needed to reach the empty list, with a fuel bound. -/
def steps : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, b :: w => 1 + steps n (raboter (b :: w))

/-- The cuts-resistance of a binary vector. Every application of `raboter` to a nonempty list
deletes at least one bit, so the length is enough fuel. -/
def resistance (w : List Bool) : ℕ := steps w.length w

/-- The number of binary vectors of length n with cuts-resistance k. -/
def count (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Bool => resistance (List.ofFn w) = k)).card

/-- A319421: T(n,k) is one-half of the number of binary vectors of length n and
cuts-resistance k. -/
def T (n k : ℕ) : ℚ := (count n k : ℚ) / 2

/-- Form n successive rows by summing adjacent entries; the base is f 0, ..., f n. -/
def apex : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | n + 1, f => apex n (fun i => f i + f (i + 1))

/-- The apex of the triangle whose base is the permutation σ of 0, ..., n. -/
def score (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  apex n (fun i => if h : i < n + 1 then (σ ⟨i, h⟩).val else 0)

/-- A189391(n): the minimum possible apex over all permutations of 0, ..., n. -/
noncomputable def A189391 (n : ℕ) : ℕ :=
  sInf (Set.range (fun σ : Equiv.Perm (Fin (n + 1)) => score n σ))

/-- Sloane's conjecture: Sum_{i = 1..n} i * T(n,i) = A189391(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * T n i = (A189391 n : ℚ) := by
  sorry

end OMA.S_oeis_a319421
