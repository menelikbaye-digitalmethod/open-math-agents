import Mathlib

/-!
# A229608: Square array of primes in which each prime p is followed by the least prime > 2p

Source: https://oeis.org/A229608
Author of the entry: Clark Kimberling, Sep 26 2013.

Conjectures (from the entry): "Conjectures: (row 1) = A055496, (column 1) = A193507, and for
each row r(k), the limit of r(k)/2^k exists."

Formalization notes.
* %N: "Square array read by antidiagonals downwards: each row starts with the least prime
  not in a previous row, and each prime p in a row is followed by the least prime > 2*p."
  Rows and columns are indexed from 1 (offset 1,1); `T m k` is the k-th term of row m.
* `nextp p` is the least prime > 2p. `chain s k` is the (k+1)-th term of the row that starts
  with s (k counts from 0). `starts m` lists the first terms of rows 1..m: the next start is
  the least prime that is not a term of any of the (infinite) earlier rows. A prime may occur
  in two rows (127 is in rows 3 and 8 of the entry's data), as the definition allows.
* A055496: a(1) = 2, a(n) = smallest prime > 2*a(n-1).
* A193507 (Ramanujan primes of the second kind): a(n) is the smallest prime p such that
  pi(x) - pi(x/2) >= n for every prime x >= p. For a natural number x, pi(x/2) with real x/2
  equals pi(floor(x/2)), so natural division is used; pi is monotone, so the natural
  subtraction does not truncate.
* "the limit of r(k)/2^k exists" is read as convergence of the real sequence T(m,k)/2^k,
  as k -> infinity, to a real limit, for every row m >= 1.
* The three conjectures form a conjunction.
-/

namespace OMA.S_oeis_a229608

open Filter Topology

/-- The least prime greater than 2p. -/
noncomputable def nextp (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ 2 * p < q}

/-- `chain s k`: the row starting with s, read from index 0. -/
noncomputable def chain (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => nextp (chain s k)

/-- The first terms of rows 1..m, in order. -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | m + 1 => starts m ++
      [sInf {q : ℕ | q.Prime ∧ ∀ s ∈ starts m, ∀ k, chain s k ≠ q}]

/-- T(m,k), the k-th term of row m (m, k >= 1). -/
noncomputable def T (m k : ℕ) : ℕ := chain ((starts m).getLastD 0) (k - 1)

/-- A055496: a(1) = 2, a(n) = smallest prime > 2*a(n-1). -/
noncomputable def A055496 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => nextp (A055496 (n + 1))

/-- A193507: smallest prime p with pi(x) - pi(x/2) >= n for all primes x >= p. -/
noncomputable def A193507 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ x : ℕ, x.Prime → p ≤ x →
    n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}

theorem main :
    (∀ k : ℕ, 1 ≤ k → T 1 k = A055496 k) ∧
    (∀ m : ℕ, 1 ≤ m → T m 1 = A193507 m) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ L : ℝ, Tendsto (fun k : ℕ => (T m k : ℝ) / 2 ^ k) atTop (𝓝 L)) := by
  sorry

end OMA.S_oeis_a229608
