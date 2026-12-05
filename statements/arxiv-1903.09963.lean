import Mathlib

/-!
# A Note on the Exponents of Primitive Companion Matrices

Source: M. Nej and A. Satyanarayana Reddy, https://arxiv.org/abs/1903.09963

`C_n` is the set of (0,1) companion matrices of the polynomials `x^n - ∑_{i=0}^{n-1} a_i x^i`
with `a_i ∈ {0,1}`: the entries `a_{i,i+1}` (for `1 ≤ i ≤ n-1`) are `1`, the last row is
`(a_{n,i})_{1 ≤ i ≤ n} = (a_{i-1})`, and every other entry is `0`. A nonnegative matrix `A` is
primitive if `A^m > 0` (entrywise) for some positive integer `m`; the least such `m` is the
exponent `exp(A)`. `CP_n` is the set of primitive matrices in `C_n`, and
`E(CP_n) = {m : some A ∈ CP_n has exp(A) = m}`.

For `A ∈ C_n` let `V_1 = {i ∈ [1,n] : a_{n,i} = 0}` and let `m(V_1)` be the largest size of a
block of consecutive integers contained in `V_1` (`m(∅) = 0`).

The paper's Theorem 2.4: if `A ∈ CP_n` has positive trace, then `exp(A) = n + m(V_1)`.
Its Corollary 2.5(1): `[n, 2(n-1)] ⊂ E(CP_n)` (the paper works with `n ≥ 2`).

Lean conventions: indices are `Fin n` (0-based), so paper index `i` is `i - 1` here and the
last row is the row of index `n - 1`; the coefficient `a_{j}` sits in column `j`. Matrices
have entries in `ℕ`, so `A^m > 0` means every entry of `A ^ m` is positive.
-/

namespace OMA.S_arxiv_1903_09963

/-- The (0,1) companion matrix of `x^n - ∑_{j<n} a_j x^j`: ones on the superdiagonal and the
last row `(a_0, …, a_{n-1})`. -/
def companion (n : ℕ) (a : Fin n → Bool) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if i.val + 1 = j.val then 1 else if i.val + 1 = n ∧ a j = true then 1 else 0

/-- `A` is primitive: some positive power of `A` is entrywise positive. -/
def IsPrimitive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < (A ^ m) i j

/-- `e` is the exponent of `A`: the least positive `m` with `A ^ m` entrywise positive. -/
def HasExponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (e : ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ ∀ i j, 0 < (A ^ m) i j} e

/-- `m(V_1)`: the largest length `k` of a block `s, s+1, …, s+k-1` of consecutive column
indices on which the last row `a` vanishes (`0` if there is none). -/
noncomputable def maxZeroRun (n : ℕ) (a : Fin n → Bool) : ℕ :=
  sSup {k : ℕ | ∃ s : ℕ, ∀ t < k, ∃ h : s + t < n, a ⟨s + t, h⟩ = false}

/-- The exponent set `E(CP_n)` of the primitive (0,1) companion matrices of order `n`. -/
def exponentSet (n : ℕ) : Set ℕ :=
  {e : ℕ | ∃ a : Fin n → Bool, IsPrimitive (companion n a) ∧ HasExponent (companion n a) e}

/-- Theorem 2.4 and Corollary 2.5(1) of arXiv:1903.09963. -/
theorem main :
    (∀ (n : ℕ) (a : Fin n → Bool), IsPrimitive (companion n a) →
      0 < (companion n a).trace → HasExponent (companion n a) (n + maxZeroRun n a)) ∧
    (∀ n : ℕ, 2 ≤ n → Set.Icc n (2 * (n - 1)) ⊆ exponentSet n) := by
  sorry

end OMA.S_arxiv_1903_09963
