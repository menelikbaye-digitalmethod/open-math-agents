import Mathlib

/-!
# A364367: ballot-admissible (3,n) Fibonaccian strings are counted by A004148

Source: https://oeis.org/A364367

Name (from the entry): An irregular triangle read by rows, the 4th row-symmetric Fibonaccian
triangle: T(n,k) is the Whitney number of level k of the (4,n)-th symmetric Fibonaccian lattice.

The conjecture, from the comments of the entry (Robert G. Donnelly and Molly W. Dunkum, Jul 20 2023):

  For integers m and n (m >= 2, n > 0), let L be the set of n-tuples S=(S(1),...,S(n)) with each
  S(j) in {(j-1)*m+1,(j-1)*m+2,...,j*m} and such that S has no consecutive integers. [...]
  In terms of Fibonaccian strings, an element S = (S(1),...,S(n)) in L is ballot-admissible iff for
  any integer q between 1 and n (inclusive) and any integer r between 1 and m-1 (inclusive), the
  following integer quantity is nonnegative:
  Sum_{k=n+1-q..n}([n+1-k is odd]*([r+(k-1)*m = S(k)] - [r+(k-1)*m+1 = S(k)])
                  + [n+1-k is even]*([k*m-r = S(k)]-[k*m+1-r = S(k)])),
  where [] denotes the Iverson bracket. [...] when m=3, the sizes of the sets of ballot-admissible
  tableaux conjecturally agree with A004148.

This is Conjecture 6.3 of R. G. Donnelly, M. W. Dunkum, S. V. Liskova and A. Nance, Symmetric
Fibonaccian distributive lattices and representations of the special linear Lie algebras,
arXiv:2012.14991 (Involve 16:2 (2023)): for all positive integers k, the set of ballot-admissible
tableaux of the Fibonacci ribbon shape (equivalently, the ballot-admissible (3,k) Fibonaccian
strings) and the set of topside peakless Motzkin paths from (0,0) to (k,0) are equinumerous; these
paths are enumerated by A004148 (comment of Emeric Deutsch in A004148: Enumerates peak-less Motzkin
paths of length n; data 1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423, ..., offset 0).

Status: recorded in the entry as a conjecture. A proof, with an explicit bijection, is given by
M. Tenn, A bijection between peakless Motzkin paths and LR tableaux, arXiv:2608.13401 (2026).

Formalization notes.
* An n-tuple S = (S(1),...,S(n)) is a function `S : Fin n → ℕ` with S(j) = `S ⟨j - 1, _⟩`; so for
  `j : Fin n` the condition S(j+1) in {j*m+1, ..., (j+1)*m} reads `j * m + 1 ≤ S j ≤ (j + 1) * m`.
  S has no consecutive integers: no two entries differ by 1, i.e. `S i + 1 ≠ S j` for all i, j.
* `entry S k` is S(k) for 1 <= k <= n (1-based, as in the formula); it is only used for such k.
* `iv p` is the Iverson bracket [p] in ℤ, and `ballotSum m n S q r` is the integer quantity of the
  entry, summed over k = n+1-q, ..., n exactly as written (natural-number subtractions in it are
  exact here: q <= n, k <= n, 1 <= k and r <= m-1).
* A topside Motzkin path of length n from (0,0) to (n,0) is identified with the word of its steps
  U = (1,1), L = (1,0), D = (1,-1), recorded as the sequence `w : Fin n → ℤ` of the vertical
  increments (U = 1, L = 0, D = -1). Topside: every height after the first i steps (i <= n) is
  nonnegative; it ends on the x-axis: the total increment is 0; peakless: an up step is never
  immediately followed by a down step. `A004148 n` is the number of these paths (the set M(n) of
  the paper), so A004148(0) = 1 (the empty path). By the first-return decomposition these numbers
  satisfy the recurrence in the name of A004148, a(n+1) = a(n) + Sum_{k=1..n-1} a(k)*a(n-1-k), with
  a(0) = 1, so this is the sequence A004148 (as in its comment quoted above).
* The conjecture is stated for all n (the case n = 0, where L is the singleton of the empty tuple
  as in the entry and A004148(0) = 1, is included; the paper states it for positive n).
-/

namespace OMA.S_oeis_a364367

/-- `S` (the tuple (S(1),...,S(n)), with S(j+1) = `S j`) is an (m,n) Fibonaccian string:
S(j) lies in {(j-1)*m+1, ..., j*m} for every j and S has no consecutive integers. -/
def IsFibonaccian (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  (∀ j : Fin n, j.val * m + 1 ≤ S j ∧ S j ≤ (j.val + 1) * m) ∧ ∀ i j : Fin n, S i + 1 ≠ S j

/-- The entry S(k) of the tuple, for 1-based indices 1 ≤ k ≤ n. -/
def entry {n : ℕ} (S : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : k - 1 < n then S ⟨k - 1, h⟩ else 0

/-- The Iverson bracket [p], as an integer. -/
def iv (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- The integer quantity of the entry:
Sum_{k=n+1-q..n}([n+1-k is odd]*([r+(k-1)*m = S(k)] - [r+(k-1)*m+1 = S(k)])
                + [n+1-k is even]*([k*m-r = S(k)]-[k*m+1-r = S(k)])). -/
def ballotSum (m n : ℕ) (S : Fin n → ℕ) (q r : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (n + 1 - q) n,
    (iv (Odd (n + 1 - k)) * (iv (r + (k - 1) * m = entry S k) - iv (r + (k - 1) * m + 1 = entry S k)) +
      iv (Even (n + 1 - k)) * (iv (k * m - r = entry S k) - iv (k * m + 1 - r = entry S k)))

/-- Ballot-admissibility: the quantity is nonnegative for all q in 1..n and r in 1..m-1. -/
def IsBallotAdmissible (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  ∀ q ∈ Finset.Icc 1 n, ∀ r ∈ Finset.Icc 1 (m - 1), 0 ≤ ballotSum m n S q r

/-- `w` (the vertical increments of the steps: U = 1, L = 0, D = -1) is a topside peakless Motzkin
path of length n from (0,0) to (n,0). -/
def IsTopsidePeaklessMotzkin (n : ℕ) (w : Fin n → ℤ) : Prop :=
  (∀ j : Fin n, w j = 1 ∨ w j = 0 ∨ w j = -1) ∧
    (∀ i : ℕ, i ≤ n → 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), w j) ∧
    ∑ j, w j = 0 ∧
    ∀ j k : Fin n, k.val = j.val + 1 → ¬ (w j = 1 ∧ w k = -1)

/-- A004148(n): the number of topside peakless Motzkin paths of length n. -/
noncomputable def A004148 (n : ℕ) : ℕ :=
  Set.ncard {w : Fin n → ℤ | IsTopsidePeaklessMotzkin n w}

/-- Conjecture 6.3 of Donnelly, Dunkum, Liskova and Nance, as stated in A364367: the number of
ballot-admissible (3,n) Fibonaccian strings is A004148(n). -/
theorem main : ∀ n : ℕ,
    Set.ncard {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n := by
  sorry

end OMA.S_oeis_a364367
