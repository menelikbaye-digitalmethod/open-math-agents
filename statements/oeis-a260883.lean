import Mathlib

/-!
# A260883: number of m-shape ordered set partitions

Source: https://oeis.org/A260883

Conjecture (Petros Hadjicostas, Aug 02 2019), as stated in the entry:
For n >= 0, let P be the set of all possible lists (a_1, ..., a_n) of nonnegative integers
such that a_1*1 + a_2*2 + ... + a_n*n = n. Consider terms of the form
multinomial(n*m, m*[1,..., 1, 2,..., 2,..., n,..., n]) * multinomial(a_1 + ... + a_n, [a_1,..., a_n]),
where in the list [1,..., 1, 2,..., 2,..., n,..., n] the number 1 occurs a_1 times, 2 occurs
a_2 times, ..., and n occurs a_n times. Summing these terms over P we get A(m, n) provided m >= 1.

Formalization notes.
* %N: A(m, n) is the number of m-shape ordered set partitions; %C: a set partition of m-shape
  is a partition of a set of cardinality m*n whose block sizes are m times the parts of an
  integer partition of n, and it is ordered if the positions of the blocks count.
* For m >= 1 an ordered set partition of `Fin (m * n)` into k blocks is encoded, as usual, by
  its block-label map `g : Fin (m * n) → Fin k`, block i being the fiber of i. The m-shape
  condition says every block is nonempty and has size divisible by m (the sizes then sum to
  m*n, so they are m times the parts of a partition of n). Every block has at least m
  elements, so k ranges over `0..n`.
* For m = 0 the entry says the count is the number of ordered partitions of n (A101880),
  the sum over integer partitions of n of (number of parts)!. We write integer partitions of n
  by their multiplicity vectors, exactly the set `P n` below. This row is not part of the
  conjecture (which assumes m >= 1); it is included so that `A` matches the whole array.
* `P n`: the list (a_1, ..., a_n) is `a : Fin n → ℕ` with `a j = a_(j+1)`. Each a_i is at
  most n, so restricting the entries to `0..n` loses nothing.
* multinomial(n*m, m*[1^a_1, 2^a_2, ...]) is `Nat.multinomial` over the index type
  `Σ j : Fin n, Fin (a j)` (the entry m*(j+1) repeated a_(j+1) times), whose sum is n*m;
  multinomial(a_1 + ... + a_n, [a_1, ..., a_n]) is `Nat.multinomial univ a`.
* Data checked (scratch file): A(0, 0..5) = 1, 1, 3, 9, 35, 161; A(1, 0..4) = 1, 1, 3, 13, 75;
  A(2, 0..3) = 1, 1, 7, 121; A(3, 0..2) = 1, 1, 21; A(4, 0..1) = 1, 1; A(5, 0) = 1, which are the
  first 21 terms of the antidiagonal reading.
-/

namespace OMA.S_oeis_a260883

/-- Ordered m-shape set partitions of `Fin (m * n)` into `k` blocks, as block-label maps:
every block (fiber) is nonempty and has size divisible by `m`. -/
def orderedShape (m n k : ℕ) : Finset (Fin (m * n) → Fin k) :=
  Finset.univ.filter fun g => ∀ i : Fin k,
    0 < (Finset.univ.filter fun x => g x = i).card ∧
      m ∣ (Finset.univ.filter fun x => g x = i).card

/-- Lists (a_1, ..., a_n) of nonnegative integers with a_1*1 + ... + a_n*n = n;
`a j` stands for a_(j+1). -/
def P (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter
    fun a => ∑ j, (j.val + 1) * a j = n

/-- The array A(m, n) of A260883. -/
def A (m n : ℕ) : ℕ :=
  if m = 0 then ∑ a ∈ P n, (∑ j, a j).factorial
  else ∑ k ∈ Finset.range (n + 1), (orderedShape m n k).card

theorem main : ∀ m n : ℕ, 1 ≤ m →
    A m n = ∑ a ∈ P n,
      Nat.multinomial (Finset.univ : Finset (Σ j : Fin n, Fin (a j)))
          (fun x => m * (x.1.val + 1)) *
        Nat.multinomial Finset.univ a := by
  sorry

end OMA.S_oeis_a260883
