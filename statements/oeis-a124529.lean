import Mathlib

/-!
# OEIS A124529: a(n) = Sum_{k=0..n} k!*A124526(n+k,k) equals the diagonal sums Sum_{k=0..n} A124418(n+k,k) of the triangle of set partitions by blocks with both odd and even entries

Source: https://oeis.org/A124529 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A124529: a(n) = Sum_{k=0..n} k!*A124526(n+k,k) for n>=0.
(Paul D. Hanna, Nov 08 2006; offset 0; data 1, 2, 6, 29, 190, 1562, 15457, 179034, ...)
The conjecture, as the entry gives it:
  Equals diagonal sums of triangle A124418: a(n) = Sum_{k=0..n} A124418(n+k,k) for n>=0 (conjecture).

Formalization notes:
* The entry defines a(n) from the triangle A124526, whose entry defines it by
  T(n,k) = A049020([n/2],k)*A049020([(n+1)/2],k), where A049020(n,k) = Sum_{i=0..n} S2(n,i)*C(i,k)
  and S2 are the Stirling numbers of the second kind. Here `A049020`, `A124526` and `a` are these
  three formulas, with [x] the floor (natural-number division by 2) and S2 the Stirling numbers
  of the second kind of Mathlib, `Nat.stirlingSecond` (S2(0,0) = 1, S2(n+1,0) = S2(0,k+1) = 0,
  S2(n+1,k+1) = (k+1)*S2(n,k+1) + S2(n,k)), which are the numbers the entry's formula
  S2(n,k) = (1/k!)*Sum_{j=0..k} (-1)^(k-j)*C(k,j)*j^n gives.
* A124418(n,k) is, by its entry, the number of partitions of the set {1,2,...,n} having exactly
  k blocks that contain both odd and even entries. Here a partition of {1,...,n} is a
  `Finpartition (Finset.Icc 1 n)`: a finite set of nonempty, pairwise disjoint subsets (the
  blocks, `P.parts`) whose union is {1,...,n}; `A124418 n k` counts those in which exactly k
  blocks contain an odd number and an even number.
* The conjecture is stated for every n >= 0, both sums over k = 0..n, as an equality of natural
  numbers.
* The proof file proves the entry's first listed terms a(0) = 1, a(1) = 2, a(2) = 6, a(3) = 29
  from this definition as controls.
-/

namespace OMA.S_oeis_a124529

/-- A049020(n,k) = Sum_{i=0..n} S2(n,i)*C(i,k). -/
def A049020 (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), Nat.stirlingSecond n i * Nat.choose i k

/-- A124526: T(n,k) = A049020([n/2],k)*A049020([(n+1)/2],k). -/
def A124526 (n k : ℕ) : ℕ := A049020 (n / 2) k * A049020 ((n + 1) / 2) k

/-- A124529: a(n) = Sum_{k=0..n} k!*A124526(n+k,k). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k.factorial * A124526 (n + k) k

/-- A124418: T(n,k) is the number of partitions of the set {1,2,...,n} having exactly k blocks
that contain both odd and even entries. -/
noncomputable def A124418 (n k : ℕ) : ℕ :=
  Nat.card {P : Finpartition (Finset.Icc 1 n) //
    (P.parts.filter fun B => (∃ x ∈ B, Odd x) ∧ (∃ x ∈ B, Even x)).card = k}

/-- The conjecture: a(n) = Sum_{k=0..n} A124418(n+k,k) for n >= 0. -/
theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), A124418 (n + k) k := by
  sorry

end OMA.S_oeis_a124529
