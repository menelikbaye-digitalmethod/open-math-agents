import Mathlib

/-!
# Top eigenvector of a block matrix and the top eigenvectors of its blocks

Source: https://mathoverflow.net/questions/319173
Credit: @t1c1

The asker writes a nonnegative symmetric M = [A B; B^T C] (A of size k) as the sum of
[A 0; 0 0], [0 B; B^T 0] and [0 0; 0 C], takes the largest eigenvalues lA, lB, lC of these three
matrices with nonnegative eigenvectors a, b, c, and reports that lA a + lB b + lC c points close to
the top eigenvector e of M, with equality if M is the adjacency matrix of a complete graph.
`main` states that equality claim: for the complete graph on n vertices and every split
0 < k < n, the vector lA a + lB b + lC c is a scalar multiple of e. Eigenvectors are unit vectors
(otherwise the direction of the combination is not determined); a vanishes on the last n - k
coordinates and c on the first k, as in the question.
-/

namespace OMA.S_mo_319173

open Matrix

/-- The diagonal block of `M` on the indices below `k`, padded with zeros: the matrix
`[A 0; 0 0]` of the question. -/
def blockA {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val < k ∧ j.val < k then M i j else 0

/-- The two off-diagonal blocks of `M`, padded with zeros: the matrix `[0 B; B^T 0]`. -/
def blockB {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i.val < k ∧ k ≤ j.val) ∨ (k ≤ i.val ∧ j.val < k) then M i j else 0

/-- The diagonal block of `M` on the indices at least `k`, padded with zeros: the matrix
`[0 0; 0 C]`. -/
def blockC {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if k ≤ i.val ∧ k ≤ j.val then M i j else 0

/-- `l` is the largest eigenvalue of `P`, and `v` is a nonnegative unit eigenvector of `P`
for `l`. -/
def IsTopEigvec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v : Fin n → ℝ) : Prop :=
  P *ᵥ v = l • v ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i ^ 2 = 1 ∧
    ∀ (μ : ℝ) (w : Fin n → ℝ), w ≠ 0 → P *ᵥ w = μ • w → μ ≤ l

theorem main :
    ∀ (n k : ℕ), 0 < k → k < n →
    ∀ (lM lA lB lC : ℝ) (e a b c : Fin n → ℝ),
      IsTopEigvec ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) lM e →
      IsTopEigvec (blockA k ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ)) lA a →
      (∀ i : Fin n, k ≤ i.val → a i = 0) →
      IsTopEigvec (blockB k ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ)) lB b →
      IsTopEigvec (blockC k ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ)) lC c →
      (∀ i : Fin n, i.val < k → c i = 0) →
      ∃ t : ℝ, lA • a + lB • b + lC • c = t • e := by
  sorry

end OMA.S_mo_319173
