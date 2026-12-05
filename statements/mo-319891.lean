import Mathlib

/-!
# MathOverflow 319891: a sign condition on structure constants of sl(n)

Source: https://mathoverflow.net/questions/319891
Credit: Sudharsan Rajendiran

Let `ẽ, f̃` be the images of the standard generators `e, f` of `sl(2)` under the principal embedding
`σ_n : sl(2) → sl(n)`: `ẽ` has entries `ẽ_(i,i+1) = i` and `f̃` has entries `f̃_(j+1,j) = n - j`
(1-based indices). For `1 ≤ k ≤ n-1`, `f_k` is the lowest weight vector of `ad` supported on the
`k`-th subdiagonal with positive integer entries, least entry `1`; explicitly its entry in row `i`,
column `i - k` is `(k+1)⋯(n-i+k)/(n-i)! = C(n-i+k, k)`. Put `v_(k,j) = (ad ẽ)^(k+j) f_k`
(`|j| ≤ k`), a basis of `sl(n)`. The asker writes
`[f_(n-1), v_(n-1-k, n-1-j)] = ∑_(l=j)^(n-1) c_(l,j,k) v_(l,-j)` and wants to show that `c_(i,i,i-1)`
and `c_(i,i-1,i-1)` are nonzero and of the same sign (e.g. `c_(n-1,n-1,n-2) = 2(n-1)` and
`c_(n-1,n-2,n-2) = 2`). We state this claim for all `n ≥ 2` and `1 ≤ i ≤ n-1`.

Conventions: matrices are `Matrix (Fin n) (Fin n) ℚ` with 0-based indices (row `r`, column `s`
correspond to `r+1`, `s+1` above); all entries and structure constants are rational, so working
over `ℚ` instead of `ℂ` changes nothing. The bracket is `A * B - B * A`. Since the `v_(l,-j)` for
different `l` lie in different irreducible summands, the expansion coefficients are unique; we state
that the two expansions exist and that, for any such expansions, the product of the two coefficients
in question is positive (which means both are nonzero and of the same sign). For `j = i - 1 = 0`
the sum starts at `l = 1`, as `v_(l,0)` is only defined for `l ≥ 1`.
-/

namespace OMA.S_mo_319891

open Matrix

/-- The commutator bracket. -/
def br {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ := A * B - B * A

/-- `ẽ = σ_n(e)`: entry `r + 1` at position `(r, r + 1)` (0-based). -/
def eT (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (r : ℕ) + 1 = s then ((r : ℕ) + 1 : ℚ) else 0

/-- `f_k`: entry `C(n - (r+1) + k, k)` at position `(r, r - k)` (0-based), i.e. on the `k`-th
subdiagonal. -/
def fk (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (r : ℕ) = s + k then ((Nat.choose (n - ((r : ℕ) + 1) + k) k : ℕ) : ℚ)
    else 0

/-- `v_(k,j) = (ad ẽ)^(k+j) f_k`. -/
def v (n k : ℕ) (j : ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (fun M => br (eT n) M)^[(k + j).toNat] (fk n k)

/-- The expansion `[f_(n-1), v_(n-i, n-1-i)] = ∑_(l=i)^(n-1) a_l v_(l,-i)` (coefficients `c_(l,i,i-1)`). -/
def Exp1 (n i : ℕ) (a : ℕ → ℚ) : Prop :=
  br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i)) =
    ∑ l ∈ Finset.Icc i (n - 1), a l • v n l (-(i : ℤ))

/-- The expansion `[f_(n-1), v_(n-i, n-i)] = ∑_(l) b_l v_(l,-(i-1))` (coefficients `c_(l,i-1,i-1)`). -/
def Exp2 (n i : ℕ) (b : ℕ → ℚ) : Prop :=
  br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - i)) =
    ∑ l ∈ Finset.Icc (max (i - 1) 1) (n - 1), b l • v n l (-((i : ℤ) - 1))

theorem main :
    ∀ n i : ℕ, 2 ≤ n → 1 ≤ i → i ≤ n - 1 →
      ((∃ a, Exp1 n i a) ∧ (∃ b, Exp2 n i b)) ∧
        ∀ a b : ℕ → ℚ, Exp1 n i a → Exp2 n i b → 0 < a i * b i := by
  sorry

end OMA.S_mo_319891
