import Mathlib

/-!
# Number of K-generators of an algebra: the formulas proposed for linear Nakayama algebras

Source: https://mathoverflow.net/questions/375298

Let `A` be a representation-finite quiver algebra with `n` simple modules. A basic module `M`
with `n` indecomposable summands `M_i` is a *K-generator* when the dimension vectors of the `M_i`
are linearly independent over `ℤ` (the question defines the notion by this independence); the
*K-number* of `A` is the number of K-generators. The question asks for the K-numbers of the
other Dynkin types (Question 1) and of the linear Nakayama algebras (Question 2). It proposes
two explicit formulas, and this file states exactly these two:

* for `kQ` with `Q` of Dynkin type `A_n`, the K-number 'should be given by (n+1)^(n-1)'
  (the number of `n` linearly independent `0/1`-vectors of length `n` whose ones form one block);
* for the Nakayama algebras with Kupisch series `[n, n, n-1, n-2, ..., 2, 1]` the K-numbers
  'start with 8, 75, 864, 12005 and might be given by A071720'.

## Conventions

* A linear Nakayama algebra with `n` simple modules `S_0, ..., S_{n-1}` has Kupisch series
  `[c_0, ..., c_{n-1}]` (so `c_{n-1} = 1`): `c_i` is the length of the indecomposable projective
  `P_i`, whose composition factors are `S_i, S_{i+1}, ..., S_{i+c_i-1}`.
  The series `[n, n-1, ..., 2, 1]` (`kupischA n`) is the path algebra of the linearly oriented
  quiver of type `A_n`; the series `[n, n, n-1, ..., 2, 1]` (`kupischB n`, `n + 1` simple
  modules) is the algebra `kA_{n+1}` modulo the longest path.
* The indecomposable modules of such an algebra are its uniserial modules. We name the one with
  composition factors `S_i, S_{i+1}, ..., S_j` by the pair `(i, j)` with `i ≤ j`; it exists
  exactly when its length `j - i + 1` is at most `c_i`, i.e. `j < i + c_i` (and `j < n`).
  Its dimension vector is the indicator vector of `{i, ..., j}` in `ℤ^n`: a `0/1` vector whose
  ones form one block. Different pairs are different (non-isomorphic) indecomposables.
* A basic module with `n` indecomposable summands is a set of `n` such pairs, and
  `KNumber n c` counts the `n`-element sets of indecomposables whose dimension vectors
  (a family in `ℤ^n`, literally `LinearIndependent ℤ`) are linearly independent over `ℤ`.
* `A071720 m = (m - 2) * m ^ (m - 3)` is the closed form of OEIS A071720, the number of
  spanning trees of the complete graph on `m` nodes minus an edge (`m > 1`; the terms for
  `m = 2, 3, 4, ...` are `0, 1, 8, 75, 864, 12005, ...`). We use it only for `m = n + 2 ≥ 3`,
  where no truncated subtraction occurs. The K-number of `[n, n, n-1, ..., 1]` is compared with
  `A071720 (n + 2)`, so that the terms `8, 75, 864, 12005` of the question are the values at
  `n = 2, 3, 4, 5`; `n = 1` (the series `[1, 1]`, a semisimple algebra, K-number `1`) is
  included, and `n ≥ 1` throughout.

## Not formalized

Question 1 (formulas for the types `D_n`, `E_n`; the data `D_4 -> 315`, `D_5 -> 7712`; whether
these are 'type D_n parking function numbers') and the general question 2 (the K-number of
every linear Nakayama algebra) ask for formulas that the source does not state, and the type
`D`, `E` data would need Gabriel's theorem. The remark 'the even Fibonacci numbers appear' for
`[2, 2, ..., 2, 1]` is not a precise claim and is not stated.
-/

namespace OMA.S_mo_375298

/-- The indecomposable modules of the linear Nakayama algebra with `n` simple modules and
Kupisch series `c`: the pairs `(i, j)` with `i ≤ j` and `j < i + c i`, standing for the uniserial
module with composition factors `S_i, ..., S_j` (of length `j - i + 1 ≤ c i`). -/
def indecomposables (n : ℕ) (c : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 ≤ x.2 ∧ (x.2 : ℕ) < (x.1 : ℕ) + c x.1

/-- The dimension vector of the uniserial module `(i, j)`: the indicator vector of the block
`{i, ..., j}` (every composition factor `S_k`, `i ≤ k ≤ j`, occurs once). -/
def dimVec (n : ℕ) (x : Fin n × Fin n) : Fin n → ℤ :=
  fun k => if x.1 ≤ k ∧ k ≤ x.2 then 1 else 0

open Classical in
/-- The K-number: the number of `n`-element sets `M` of indecomposable modules (the basic modules
with `n` indecomposable summands) whose dimension vectors are linearly independent over `ℤ`. -/
noncomputable def KNumber (n : ℕ) (c : Fin n → ℕ) : ℕ :=
  (((indecomposables n c).powersetCard n).filter
    fun M : Finset (Fin n × Fin n) => LinearIndependent ℤ fun m : M => dimVec n m.1).card

/-- The Kupisch series `[n, n-1, ..., 2, 1]` (`n` simple modules): the hereditary algebra
`kQ` for `Q` of type `A_n` with linear orientation. -/
def kupischA (n : ℕ) : Fin n → ℕ := fun i => n - i

/-- The Kupisch series `[n, n, n-1, ..., 2, 1]` (`n + 1` simple modules). -/
def kupischB (n : ℕ) : Fin (n + 1) → ℕ := fun i => if (i : ℕ) = 0 then n else n + 1 - i

/-- OEIS A071720 in closed form: `a(m) = (m - 2) * m^(m - 3)` for `m > 1`. -/
def A071720 (m : ℕ) : ℕ := (m - 2) * m ^ (m - 3)

/-- The first terms of A071720 are the numbers `8, 75, 864, 12005` listed in the question. -/
example : [A071720 4, A071720 5, A071720 6, A071720 7] = [8, 75, 864, 12005] := by decide

/-- The K-number of type `A_n` is `(n+1)^(n-1)`, and the K-number of the Nakayama algebra with
Kupisch series `[n, n, n-1, ..., 2, 1]` is the term `A071720 (n + 2)`, i.e. `8, 75, 864, 12005,
...` for `n = 2, 3, 4, 5, ...`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → KNumber n (kupischA n) = (n + 1) ^ (n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → KNumber (n + 1) (kupischB n) = A071720 (n + 2)) := by
  sorry

end OMA.S_mo_375298
