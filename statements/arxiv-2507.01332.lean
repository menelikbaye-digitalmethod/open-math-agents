import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Powerset

namespace OMA.S_arxiv_2507_01332

abbrev FiniteMatroid (n : ℕ) := Matroid (Fin n)

noncomputable def rankNat {n : ℕ} (M : FiniteMatroid n) : ℕ := M.eRank.toNat

noncomputable def flats {n : ℕ} (M : FiniteMatroid n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter (fun F => M.IsFlat (F : Set (Fin n)))

noncomputable def characteristic {n : ℕ} (M : FiniteMatroid n) : Polynomial ℤ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ M.E),
    (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ (rankNat M - (M.eRk (A : Set (Fin n))).toNat)

/-- Polynomial reversal at the specified rank. -/
noncomputable def reverseAt (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (r - j)

def IsInverseKLFamily {n : ℕ} (Q : FiniteMatroid n → Polynomial ℤ) : Prop :=
  ∀ M : FiniteMatroid n, M.Loopless →
    (rankNat M = 0 → Q M = 1) ∧
    (0 < rankNat M → 2 * (Q M).natDegree < rankNat M) ∧
    (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) (Q M) =
      ∑ F ∈ flats M,
        let R := M.restrict (F : Set (Fin n))
        let C := M.contract (F : Set (Fin n))
        (-1 : Polynomial ℤ) ^ rankNat R * Q R * reverseAt (rankNat C) (characteristic C)

noncomputable def inverseZ {n : ℕ} (Q : FiniteMatroid n → Polynomial ℤ)
    (M : FiniteMatroid n) : Polynomial ℤ :=
  let L := M.delete M.loops
  (-1 : Polynomial ℤ) ^ rankNat L *
    ∑ F ∈ flats L,
      let R := L.restrict (F : Set (Fin n))
      let C := L.contract (F : Set (Fin n))
      (-1 : Polynomial ℤ) ^ rankNat R * Q R * Polynomial.X ^ rankNat C *
        Polynomial.C ((characteristic C).coeff 0)

/-- Gao, Ruan and Xie, Conjecture 1.5, for inverse Z-polynomials. -/
theorem main :
    ∀ n : ℕ, ∃ Q : FiniteMatroid n → Polynomial ℤ, IsInverseKLFamily Q ∧
      ∀ M : FiniteMatroid n,
        let Y := inverseZ Q M
        (∀ i : ℕ, Y.coeff i * Y.coeff (i + 2) ≤ (Y.coeff (i + 1)) ^ 2) ∧
        (∀ i j k : ℕ, i < j → j < k → Y.coeff i ≠ 0 → Y.coeff k ≠ 0 → Y.coeff j ≠ 0) := by
  sorry

end OMA.S_arxiv_2507_01332
