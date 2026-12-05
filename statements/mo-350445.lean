import Mathlib

/-!
# A single-binomial Pfaffian for bounded shifted plane partitions

Source: https://mathoverflow.net/questions/350445 (Sam Hopkins).
Owner: RGerhardt-Pressmind.

We use the *published* enumeration in Hopkins--Lai, Theorem 2.2
(https://arxiv.org/abs/2007.05381) to represent the number being counted.
For an even number of rows their Pfaffian is Pf(A J Aᵀ), with the matrices below.
An odd length is padded by one zero part exactly as in that theorem. The
cardinality is nonnegative, so it equals the nonnegative square root of the
determinant. The fresh formula uses the absolute Pfaffian of a larger skew
matrix: its entries have magnitude zero, one or a single binomial coefficient.
The theorem proves the stronger identity of the two integer determinants.

The link from the established compact Pfaffian to the combinatorial count is
the cited enumeration theorem, not an axiom added to the Lean environment.
-/

namespace OMA.S_mo_350445

open Matrix

/-- Zero-based row and endpoint indices. A zero part is the optional final
padding row, for which the binomial convention gives one only at h = 0. -/
def singleBinomial {n : ℕ} (lam : Fin n → ℕ) (m : ℕ) :
    Matrix (Fin n) (Fin (m+n)) ℤ := fun i k =>
  if k.val ≤ m+i.val then
    let h := m+i.val-k.val
    if lam i = 0 then (if h = 0 then 1 else 0)
    else ((lam i-1+h).choose h : ℤ)
  else 0

def upperOnes (s : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  fun i j => if i < j then 1 else if j < i then -1 else 0

/-- Expanded skew matrix with index sets rows, endpoints, and endpoint partners. -/
def expanded {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℤ) :
    Matrix (Fin n ⊕ (Fin s ⊕ Fin s)) (Fin n ⊕ (Fin s ⊕ Fin s)) ℤ :=
  fromBlocks 0 (fromCols A 0) (fromRows (-A.transpose) 0)
    (fromBlocks 0 1 (-1) (upperOnes s))

/-- The nonnegative enumeration given by the published Stembridge formula
(Hopkins--Lai, Theorem 2.2), using Pf(M)^2 = det M. -/
noncomputable def sppViaStembridge {n : ℕ} (lam : Fin n → ℕ) (m : ℕ) : ℕ :=
  let A := singleBinomial lam m
  Nat.sqrt (A * upperOnes (m+n) * A.transpose).det.toNat

/-- For every strict shape and each height, the larger single-binomial matrix
has determinant equal to the square of the published counting Pfaffian.
The algebraic identity also applies to the all-empty base case. -/
theorem main : ∀ (n m : ℕ) (lam : Fin n → ℕ), Even n → StrictAnti lam →
    let A := singleBinomial lam m
    sppViaStembridge lam m = Nat.sqrt (expanded A).det.toNat ∧
      (expanded A).det = (A * upperOnes (m+n) * A.transpose).det := by
  sorry

end OMA.S_mo_350445
