import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_arxiv_2601_17314

abbrev GroundSubset (n : ℕ) := Finset (Fin n)

noncomputable def fixedFlats {n : ℕ} (M : Matroid (Fin n))
    (σ : Equiv.Perm (Fin n)) : Finset (GroundSubset n) := by
  classical
  exact Finset.univ.powerset.filter fun F => M.IsFlat (F : Set (Fin n)) ∧ F.image σ = F

def fixedInterval {n : ℕ} (L : Finset (GroundSubset n))
    (A B : GroundSubset n) : Finset (GroundSubset n) :=
  L.filter fun C => A ⊆ C ∧ C ⊆ B

noncomputable def relativeRank {n : ℕ} (M : Matroid (Fin n))
    (A B : GroundSubset n) : ℕ :=
  (M.eRk (B : Set (Fin n))).toNat - (M.eRk (A : Set (Fin n))).toNat

noncomputable def reverseAt (r : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (r + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ (r - i)

structure IntervalData (n : ℕ) where
  mobius : GroundSubset n → GroundSubset n → ℂ
  kl : GroundSubset n → GroundSubset n → Polynomial ℂ
  signedInverseKL : GroundSubset n → GroundSubset n → Polynomial ℂ

/-- Character evaluation turns equivariant convolution into a sum over fixed flats. -/
def ValidIntervalData {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (D : IntervalData n) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
    let r := relativeRank M A B
    (∑ C ∈ fixedInterval L A B, D.mobius A C) = (if A = B then 1 else 0) ∧
    (A = B → D.kl A B = 1) ∧
    (A ≠ B → ∀ i : ℕ, r ≤ 2 * i → (D.kl A B).coeff i = 0) ∧
    reverseAt r (D.kl A B) =
      (∑ C ∈ fixedInterval L A B,
        (∑ E ∈ fixedInterval L A C,
          Polynomial.C (D.mobius A E) * Polynomial.X ^ relativeRank M E C) * D.kl C B) ∧
    (∑ C ∈ fixedInterval L A B, D.kl A C * D.signedInverseKL C B) =
      (if A = B then 1 else 0)

noncomputable def inverseZValue {n : ℕ} (M : Matroid (Fin n))
    (L : Finset (GroundSubset n)) (D : IntervalData n) : Polynomial ℂ := by
  classical
  let A : GroundSubset n := Finset.univ.filter fun x => x ∈ M.closure ∅
  let B : GroundSubset n := Finset.univ
  exact (-1 : Polynomial ℂ) ^ relativeRank M A B *
    ∑ C ∈ fixedInterval L A B, D.signedInverseKL A C *
      Polynomial.X ^ relativeRank M C B * Polynomial.C (D.mobius C B)

def IsHonestCharacter {W : Type} [Group W] (χ : W → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : W →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    ∀ w : W, Matrix.trace (ρ w).val = χ w

/-- Gao, Li and Xie, Conjecture 1.4. -/
theorem main :
    ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
      M.E = Set.univ → ∀ σ : W →* Equiv.Perm (Fin n),
      (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
      ∃ D : W → IntervalData n,
        (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
        let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
        ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
          IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w) := by
  sorry

end OMA.S_arxiv_2601_17314
