import Mathlib

/-!
# An inverse eigenvalue problem on Jacobi matrices

Source: https://mathoverflow.net/questions/13128
Credit: @RGerhardt-Pressmind

Indexing begins at zero so that the level zero and the parity prescription
are compatible. The signed reciprocal derivatives in the source all have
the same sign, so their absolute values give the same condition for equality.
A spectrum is given as a finite increasing list. The request to determine the
largest modulus and exhibit a spectrum is stated as a uniform computation
of both outputs from the size, since no general formula is proposed.
-/
namespace OMA.S_mo_13128

def Valid (N : ℕ) (v : List ℕ) : Prop :=
  v.length = N ∧ v.head? = some 0 ∧ StrictMono v.get ∧
  ∀ i : Fin v.length, v.get i % 2 = i.val % 2

def weight (v : List ℕ) (i : Fin v.length) : ℚ :=
  (∏ j ∈ Finset.univ.erase i, |(v.get i : ℚ) - v.get j|)⁻¹

def mass (v : List ℕ) (M r : ℕ) : ℚ :=
  ∑ i : Fin v.length, if v.get i % M = r then weight v i else 0

def Balanced (v : List ℕ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ r s : Fin M, mass v M r = mass v M s

def Feasible (N M : ℕ) : Prop := ∃ v, Valid N v ∧ Balanced v M

theorem main : ∃ solve : ℕ → ℕ × List ℕ, Computable solve ∧
    ∀ N : ℕ, 0 < N →
      Valid N (solve N).2 ∧ Balanced (solve N).2 (solve N).1 ∧
      ∀ m : ℕ, Feasible N m → m ≤ (solve N).1 := by
  sorry

end OMA.S_mo_13128
