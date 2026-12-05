import Mathlib

/-!
# A101481: Column 0 of triangular matrix T=A101479, in which row n equals row (n-1) of T^(n-1)
followed by '1'.

Source: https://oeis.org/A101481
Credit: @Squee451

Data (offset 0): 1, 1, 1, 3, 19, 191, 2646, 46737, 1003150, 25330125, 735180292, ...

Conjecture (Benedict W. J. Irwin, Nov 29 2016, in the entry's formula section): a(n) is described
by a series of nested sums,
a(2) = Sum_{i=1..1} 1,
a(3) = Sum_{i=1..1+1} Sum_{j=1..i} 1,
a(4) = Sum_{i=1..1+2} Sum_{j=1..i+1} Sum_{k=1..j} 1,
a(5) = Sum_{i=1..1+3} Sum_{j=1..i+2} Sum_{k=1..j+1} Sum_{l=1..k} 1,

Conventions.
* Rows and columns of T are numbered from 0, row 0 is `[1]`, and row n+1 is row n of the matrix
  power T^n followed by 1. `triangle n` is the leading block of T with rows and columns 0..n
  (entries above the diagonal are 0); row n of T^n only involves that block. `a n` is the entry
  of T in row n, column 0.
* The pattern of the four displayed formulas is: for n ≥ 2 there are n - 1 summation variables;
  the first runs from 1 to 1 + (n - 2), and each later one runs from 1 to the previous variable
  plus n - 3, n - 4, ..., 0. With `nested 0 r = 1` and
  `nested (d + 1) r = Sum_{u = 1..r} nested d (u + d - 1)` (written below with `i = u - 1` over
  `Finset.range r`), that nested sum is `nested (n - 1) (n - 1)`.
* The statement is the general pattern for all n ≥ 2 together with the four displayed formulas,
  written out literally.
-/

namespace OMA.S_oeis_a101481

/-- The leading block of T with rows and columns `0..n`. -/
def triangle : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ
  | 0 => fun _ _ => 1
  | n + 1 => fun i j =>
      if hi : i.val < n + 1 then
        if hj : j.val < n + 1 then triangle n ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < n + 1 then (triangle n ^ n) (Fin.last n) ⟨j.val, hj⟩ else 1

/-- `a(n)`: the entry of T in row `n`, column 0. -/
def a (n : ℕ) : ℕ := triangle n (Fin.last n) 0

/-- The nested sums: `nested d r` has `d` summation signs. -/
def nested : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, r => ∑ i ∈ Finset.range r, nested d (i + d)

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n = nested (n - 1) (n - 1)) ∧
    (a 2 = ∑ _i ∈ Finset.Icc (1 : ℕ) 1, (1 : ℕ)) ∧
    (a 3 = ∑ i ∈ Finset.Icc (1 : ℕ) (1 + 1), ∑ _j ∈ Finset.Icc (1 : ℕ) i, (1 : ℕ)) ∧
    (a 4 = ∑ i ∈ Finset.Icc (1 : ℕ) (1 + 2), ∑ j ∈ Finset.Icc (1 : ℕ) (i + 1),
      ∑ _k ∈ Finset.Icc (1 : ℕ) j, (1 : ℕ)) ∧
    (a 5 = ∑ i ∈ Finset.Icc (1 : ℕ) (1 + 3), ∑ j ∈ Finset.Icc (1 : ℕ) (i + 2),
      ∑ k ∈ Finset.Icc (1 : ℕ) (j + 1), ∑ _l ∈ Finset.Icc (1 : ℕ) k, (1 : ℕ)) := by
  sorry

end OMA.S_oeis_a101481
