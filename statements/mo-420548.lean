import Mathlib

namespace OMA.S_mo_420548

/-- Three explicit permutations of seven sheets. -/
def A : Equiv.Perm (Fin 7) where
  toFun := ![0, 2, 1, 5, 6, 4, 3]
  invFun := ![0, 2, 1, 6, 5, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def B : Equiv.Perm (Fin 7) where
  toFun := ![3, 1, 5, 2, 6, 0, 4]
  invFun := ![5, 1, 3, 0, 6, 2, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def C : Equiv.Perm (Fin 7) where
  toFun := ![3, 5, 1, 6, 2, 0, 4]
  invFun := ![5, 2, 4, 0, 6, 1, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The seven nonzero vectors of the three-dimensional binary vector space. -/
def points : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![1,1,0], ![0,0,1], ![1,0,1], ![0,1,1], ![1,1,1]]

def MA : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1,1,0; 0,1,1; 0,0,1]
def MB : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0,0,1; 0,1,1; 1,0,0]
def MC : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0,0,1; 0,1,1; 1,1,1]
/-- https://mathoverflow.net/questions/420548
A concrete degree-seven permutation tuple satisfies the genus-one monodromy
relation with two equal seven-cycle branch permutations, and the branch cycle
acts transitively. This is finite monodromy data only: no algebraic cover,
branch points, or the generated group identification is asserted. The listed
permutations are also verified to arise from invertible binary matrices.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    A * B * A⁻¹ * B⁻¹ * C * C = 1 ∧ C ^ 7 = 1 ∧
    (∀ k : Fin 7, k ≠ 0 → (C ^ k.val) 0 ≠ 0) ∧
    (∀ i : Fin 7, ∃ k : Fin 7, (C ^ k.val) 0 = i) ∧
    (∀ i, MA.mulVec (points i) = points (A i) ∧
      MB.mulVec (points i) = points (B i) ∧ MC.mulVec (points i) = points (C i)) ∧
    MA.det = 1 ∧ MB.det = 1 ∧ MC.det = 1 := by
  sorry

end OMA.S_mo_420548