import Mathlib

/-!
# Binary matrices with prescribed diagonal of their cube

Source: https://mathoverflow.net/questions/298147
Credit: @marcusbuffett

Fix a vertex k. Enumerate the binary entries outside row k and the loop at k to obtain C. For each C the displayed equations are linear in the remaining bits of row k. Their binary solutions give the completions. Natural-number arithmetic ensures that the cube is a nonnegative integer matrix.
-/

namespace OMA.S_mo_298147

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def fixedPart {n : ℕ} (A : Mat n) (k : Fin n) : Mat n :=
  fun i j => if i = k ∧ j ≠ k then 0 else A i j

def rowPart {n : ℕ} (A : Mat n) (k : Fin n) : Mat n :=
  fun i j => if i = k ∧ j ≠ k then A i j else 0

theorem main : ∀ (n : ℕ) (A : Mat n) (k : Fin n) (b : Fin n → ℕ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    ((A ^ 3).diag = b ↔
      let C := fixedPart A k
      let R := rowPart A k
      ∀ i, (C ^ 3 + C^2 * R + C * R * C + R * C^2) i i = b i) := by sorry

end OMA.S_mo_298147
