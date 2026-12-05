import Mathlib

/-!
# Schur-Horn theorem for principal submatrices

Source: https://mathoverflow.net/questions/415111 (Nathaniel Johnston, 1 February 2022)

The classical Schur-Horn theorem states that a Hermitian matrix has diagonal entries `d` and
eigenvalues `λ` if and only if `λ ≻ d` (majorization). This conjecture asks whether the
analogous equivalence holds for `k × k` principal minors and `k`-fold products of eigenvalues:
given `1 ≤ k ≤ n` and vectors `d, λ` of length `Nat.choose n k`, does there exist an `n × n`
Hermitian matrix whose multiset of `k × k` principal minors equals `d` and whose multiset of
`k`-fold eigenvalue products equals `λ` if and only if `λ ≻ d`?

Conventions:
* Complex Hermitian matrices `Matrix (Fin n) (Fin n) ℂ` (`A.IsHermitian`), whose `k × k`
  principal minors are real (so we record `.det.re`).
* Majorization `x ≻ y` compares descending-sorted prefix sums (`List.take m`) together with total
  sum equality.
-/

namespace OMA.S_mo_415111

open scoped Classical

/-- A `k × k` principal minor of a complex matrix `A`, indexed by a `k`-element subset `S`. -/
noncomputable def principalMinor {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (S : {S : Finset (Fin n) // S.card = k}) : ℝ :=
  (A.submatrix ((↑) : ↥S.1 → Fin n) ((↑) : ↥S.1 → Fin n)).det.re

/-- The multiset of all `k × k` principal minors of `A`. -/
noncomputable def minorMultiset {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Multiset ℝ :=
  Finset.univ.val.map (principalMinor A (k := k))

/-- The multiset of all `k`-fold products of eigenvalues of a Hermitian matrix `A`. -/
noncomputable def eigProdMultiset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) : Multiset ℝ :=
  Finset.univ.val.map fun S : {S : Finset (Fin n) // S.card = k} =>
    ∏ i ∈ S.1, hA.eigenvalues i

/-- `x` majorizes `y`: every descending prefix sum of `y` is at most that of `x`, and their
total sums agree. -/
noncomputable def Majorizes {α : Type*} [Fintype α] (x y : α → ℝ) : Prop :=
  let sx := (Finset.univ.val.map x).sort (· ≥ ·)
  let sy := (Finset.univ.val.map y).sort (· ≥ ·)
  (∀ m : ℕ, (sy.take m).sum ≤ (sx.take m).sum) ∧ ∑ i, y i = ∑ i, x i

theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (d lam : {S : Finset (Fin n) // S.card = k} → ℝ),
        (∃ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
          minorMultiset A k = Finset.univ.val.map d ∧
          eigProdMultiset hA k = Finset.univ.val.map lam) ↔
        Majorizes lam d := by
  sorry

end OMA.S_mo_415111
