import Mathlib

/-!
# A271942: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having width k (n>=2, k>=1).

Source: https://oeis.org/A271942
Credit: @xor2k

Chaz Reid (Nov 19 2026), in the comments of A271942:
  Column k is row k-1 of A145904, the Hilbert transform of A001263: the formula in A001263 gives
  T(m+k,k) = Sum_{j=1..k} A001263(k,j)*binomial(m+k-j-1,k-1), the coefficient of x^(m-1) in
  N_k(x)/(1-x)^k, where N_k(x) = Sum_{j=1..k} A001263(k,j)*x^(j-1). So the rows read backwards are
  the antidiagonals of A145904. Since the semiperimeter of a bargraph is its width plus its number
  of up steps, T(n,k) = A273350(n,n-k), so A145904 and A273350 are the same array, as conjectured
  there.

The last clause refers to the comment of Alois P. Heinz (Jun 04 2016) in A145904 and A273350:
This seems to be a duplicate of A273350 (resp. A145904). All linked claims of the comment are
stated, as one conjunction.

Conventions:
* A bargraph is given by its nonempty list of column heights, all positive. Its boundary is the
  closed lattice path along the columns; with h_0 = h_(k+1) = 0 for a bargraph of width k, the
  perimeter is 2k plus the vertical length, the sum of |h_i - h_(i-1)| over i = 1..k+1, and the
  semiperimeter is half the perimeter. The up steps of the boundary are the sum of the rises
  max(0, h_i - h_(i-1)) over i = 1..k (truncated subtraction of natural numbers).
* `T n k` is A271942 (bargraphs of semiperimeter n and width k), `B n k` is A273350 (bargraphs of
  semiperimeter n with k up steps), both as cardinalities of sets of height lists.
* `narayana n k` is A001263, C(n-1,k-1)*C(n,k-1)/k (exact division).
* Hilbert transform as defined in A145905: for a lower triangular array L(n,k), n,k >= 0, the
  square array whose n-th row has generating function R(n,x)/(1-x)^(n+1), R(n,x) = Sum_k
  L(n,k) x^k. A145904 is the Hilbert transform of A001263, which has offset 1, so
  L(n,k) = A001263(n+1,k+1). `hilbert n m` is the entry in row n, column m (n, m >= 0), the
  coefficient of x^m in a formal power series over the rationals.
* A145904 is read by antidiagonals: the antidiagonal d is hilbert d 0, hilbert (d-1) 1, ...,
  hilbert 0 d (this reading order reproduces the DATA). The rows of A271942 read backwards are
  T n (n-1), T n (n-2), ..., T n 1; the j-th of these (j from 0) is T n (n-1-j).
* Column k of A271942 consists of T (m+k) k for m >= 1 (T n k = 0 for n <= k); row k-1 of A145904
  consists of hilbert (k-1) (m-1) for m >= 1.
* A145904 and A273350 are the same array: the antidiagonal d of A145904 is row d+2 of A273350 in
  the same order, hilbert (d-j) j = B (d+2) (j+1) for 0 <= j <= d. Both sequences then agree term
  by term.

Numerical check: a Python copy of these definitions reproduces the DATA of A271942 (91 terms),
A273350 (66 terms), A145904 (55 terms) and A001263 (66 terms): identical in all terms compared.
First terms of A271942: 1, 1, 1, 1, 3, 1, 1, 5, 6, 1, 1, 7, 16, 10, 1, 1, 9, 31, 40, 15.
-/

namespace OMA.S_oeis_a271942

open PowerSeries

/-- Sum of the rises max(0, a - b) along a list of heights, starting from height b. -/
def risesFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | b, a :: t => (a - b) + risesFrom a t

/-- Number of up steps of the bargraph with column heights l (h_0 = 0). -/
def upSteps (l : List ℕ) : ℕ := risesFrom 0 l

/-- Vertical length of the boundary from height b along the list, ending with the drop to 0:
the sum of |h_i - h_(i-1)|, written as (a - b) + (b - a) in natural numbers. -/
def vertFrom : ℕ → List ℕ → ℕ
  | b, [] => b
  | b, a :: t => (a - b) + (b - a) + vertFrom a t

/-- Perimeter of the bargraph with column heights l. -/
def perimeter (l : List ℕ) : ℕ := 2 * l.length + vertFrom 0 l

/-- Semiperimeter of the bargraph with column heights l. -/
def semiperimeter (l : List ℕ) : ℕ := perimeter l / 2

/-- A bargraph: a nonempty list of positive column heights. -/
def IsBargraph (l : List ℕ) : Prop := l ≠ [] ∧ ∀ x ∈ l, 0 < x

/-- A271942: the number of bargraphs of semiperimeter n having width k. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | IsBargraph l ∧ l.length = k ∧ semiperimeter l = n}

/-- A273350: the number of bargraphs of semiperimeter n having k up steps. -/
noncomputable def B (n k : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | IsBargraph l ∧ semiperimeter l = n ∧ upSteps l = k}

/-- A001263: the Narayana numbers C(n-1,k-1)*C(n,k-1)/k. -/
def narayana (n k : ℕ) : ℕ := (n - 1).choose (k - 1) * n.choose (k - 1) / k

/-- Row polynomial R(n,x) of the lower triangular array L(n,k) = A001263(n+1,k+1). -/
noncomputable def rowPoly (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (n + 1), (narayana (n + 1) (k + 1) : ℚ) • X ^ k

/-- A145904, the Hilbert transform of A001263: row n has g.f. R(n,x)/(1-x)^(n+1). -/
noncomputable def hilbert (n m : ℕ) : ℚ :=
  coeff m (rowPoly n * ((1 - X : PowerSeries ℚ) ^ (n + 1))⁻¹)

/-- The polynomial N_k(x) = Sum_{j=1..k} A001263(k,j)*x^(j-1) of the comment. -/
noncomputable def NPoly (k : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.Icc 1 k, (narayana k j : ℚ) • X ^ (j - 1)

/-- Reid's comment: column k of A271942 is row k-1 of A145904, with the Narayana formula and the
coefficient description; the rows read backwards are the antidiagonals of A145904;
T(n,k) = A273350(n,n-k); A145904 and A273350 are the same array. -/
theorem main :
    (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      (T (m + k) k : ℚ) = hilbert (k - 1) (m - 1) ∧
      T (m + k) k = ∑ j ∈ Finset.Icc 1 k, narayana k j * (m + k - j - 1).choose (k - 1) ∧
      (T (m + k) k : ℚ) = coeff (m - 1) (NPoly k * ((1 - X : PowerSeries ℚ) ^ k)⁻¹)) ∧
    (∀ n j : ℕ, 2 ≤ n → j ≤ n - 2 → (T n (n - 1 - j) : ℚ) = hilbert (n - 2 - j) j) ∧
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → T n k = B n (n - k)) ∧
    (∀ d j : ℕ, j ≤ d → hilbert (d - j) j = (B (d + 2) (j + 1) : ℚ)) := by
  sorry

end OMA.S_oeis_a271942
