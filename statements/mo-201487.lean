import Mathlib

/-!
# A block factorization for the six-band voxel matrix

MathOverflow 201487 asks how to reduce the inversion of the concrete
5,242,880-square matrix with offsets 1, 512 and 262144 to smaller matrices.
After separating even and odd coordinates and swapping the column blocks,
elimination with a unit lower bidiagonal pivot leaves a half-size Schur complement.
https://mathoverflow.net/questions/201487
-/

namespace OMA.S_mo_201487

open Matrix

def atOffset (k i j : ℕ) : Prop := i + k = j ∨ j + k = i

instance (k i j : ℕ) : Decidable (atOffset k i j) := by
  unfold atOffset
  infer_instance

def bands (n a b : ℕ) : Matrix (Fin (n * 2)) (Fin (n * 2)) ℚ :=
  fun i j => if atOffset 1 i j ∨ atOffset (2 * a) i j ∨ atOffset (2 * b) i j then 1 else 0

def evenBands (n a b : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if atOffset a i j ∨ atOffset b i j then 1 else 0

def pivot (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0

def parityOrder (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n * 2) where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun i := if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
    else .inr ⟨i.val / 2, by omega⟩
  left_inv i := by
    cases i with
    | inl i =>
      dsimp only
      rw [if_pos (show (2 * i.val) % 2 = 0 by omega)]
      apply congrArg Sum.inl
      apply Fin.ext
      change (2 * i.val) / 2 = i.val
      omega
    | inr i =>
      dsimp only
      rw [if_neg (show (2 * i.val + 1) % 2 ≠ 0 by omega)]
      apply congrArg Sum.inr
      apply Fin.ext
      change (2 * i.val + 1) / 2 = i.val
      omega
  right_inv i := by
    dsimp only
    by_cases h : i.val % 2 = 0
    · rw [if_pos h]
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · rw [if_neg h]
      apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega

theorem main :
    let n := 2621440
    let A := bands n 256 131072
    let T := evenBands n 256 131072
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  sorry

end OMA.S_mo_201487
