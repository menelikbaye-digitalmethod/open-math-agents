import Mathlib

namespace OMA.S_mo_327503

abbrev BlockIndex {n : ℕ} (sizes : Fin n → ℕ) := Σ i, Fin (sizes i)

/-- The original row coordinates, with a conjugate copy inside each block row. -/
def regroup {n : ℕ} (sizes : Fin n → ℕ) :=
  Equiv.sigmaSumDistrib (fun i => Fin (sizes i)) (fun i => Fin (sizes i))

def jordan {n : ℕ} (sizes : Fin n → ℕ) (ev : Fin n → ℂ) :
    Matrix (BlockIndex sizes) (BlockIndex sizes) ℂ :=
  fun p q => if p.1 ≠ q.1 then 0 else if p.2.val = q.2.val then ev p.1
    else if p.2.val + 1 = q.2.val then 1 else 0

def paired {r c : Type*} (M : Matrix r c ℂ) : Matrix (r ⊕ r) (c ⊕ c) ℂ :=
  Matrix.fromBlocks M 0 0 (M.map (starRingEnd ℂ))

theorem main : ∀ (n m : ℕ) (sizes : Fin n → ℕ) (lengths : Fin m → ℕ)
    (ev : Fin m → ℂ) (A : Matrix (BlockIndex sizes) (BlockIndex sizes) ℂ)
    (V : Matrix (BlockIndex sizes) (BlockIndex lengths) ℂ)
    (W : Matrix (BlockIndex lengths) (BlockIndex sizes) ℂ),
    V * W = 1 → W * V = 1 → A = V * jordan lengths ev * W →
    let e := regroup sizes
    let r := Equiv.refl (BlockIndex lengths ⊕ BlockIndex lengths)
    let Ae := (paired A).submatrix e e
    let Ve := (paired V).submatrix e r
    let We := (paired W).submatrix r e
    let Je := Matrix.fromBlocks (jordan lengths ev) 0 0
      (jordan lengths (fun i => star (ev i)))
    Ve * We = 1 ∧ We * Ve = 1 ∧ Ae = Ve * Je * We := by
  sorry

end OMA.S_mo_327503
