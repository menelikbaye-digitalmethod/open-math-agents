import Mathlib

/-!
# A swap bound for LLL on a real lattice basis
Source: https://mathoverflow.net/questions/431780
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_431780

open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def prefixDet {n : ℕ} (B : Mat n) (j : Fin n) : ℝ :=
  let A := B.submatrix id (fun k : Fin j.val => (⟨k.val,lt_trans k.isLt j.isLt⟩ : Fin n))
  (A.transpose * A).det
noncomputable def potential {n : ℕ} (B : Mat n) : ℝ := ∏ j : Fin n, prefixDet B j
def exchange {n : ℕ} (B : Mat n) (i j : Fin n) : Mat n := B.submatrix id (Equiv.swap i j)
def reduce {n : ℕ} (B : Mat n) (i j : Fin n) (k : ℤ) : Mat n :=
  fun row col => if col = j then B row j - (k : ℝ)*B row i else B row col
/-- The inequality compares the affected prefix Gram determinants. It is the
failed Lovász test at adjacent positions, indexed from zero. -/
inductive Run {n : ℕ} (δ : ℝ) (B : Mat n) : Mat n → ℕ → Prop where
  | initial : Run δ B B 0
  | size {A s} (h : Run δ B A s) (i j : Fin n) (hij : i < j) (k : ℤ) :
      Run δ B (reduce A i j k) s
  | swap {A s} (h : Run δ B A s) (i j : Fin n) (hij : i.val+1=j.val)
      (test : prefixDet (exchange A i j) j < δ*prefixDet A j) :
      Run δ B (exchange A i j) (s+1)
def Coercive {n : ℕ} (B : Mat n) (lam : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, lam * (∑ i, (x i)^2) ≤ ∑ i, (B.mulVec x i)^2
theorem main : ∀ (n : ℕ) (B : Mat n), B.det ≠ 0 →
  (∃ lam : ℝ, 0 < lam ∧ Coercive B lam) ∧
    ∀ lam δ : ℝ, 0 < lam → Coercive B lam → (1 : ℝ)/4 < δ → δ < 1 →
    ∀ (A : Mat n) (s : ℕ), Run δ B A s →
      lam ^ (n*(n-1)/2) ≤ potential A ∧ potential A ≤ δ^s * potential B := by
  sorry

end OMA.S_mo_431780
