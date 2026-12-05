import Mathlib

/-!
# A criterion for nonnegative traces over rectangular diagonal blocks

Source: https://mathoverflow.net/questions/452881
Credit: @marcusbuffett

The row and column labels specify which block each index belongs to, allowing
empty blocks. The diagonal selector D retains precisely the free coordinates
in the columnwise vectorization of the block matrix. Test positive
semidefiniteness of the selected Kronecker product once for all block choices.
-/

namespace OMA.S_mo_452881

open Matrix
open scoped Kronecker

theorem main : ∀ (m n s : ℕ) (r : Fin m → Fin s) (c : Fin n → Fin s)
    (H : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
    H.IsSymm → S.IsSymm →
    let D := diagonal (fun p : Fin n × Fin m => if r p.2 = c p.1 then (1 : ℝ) else 0)
    (∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ i j, r i ≠ c j → A i j = 0) →
      0 ≤ (A.transpose * H * A * S).trace) ↔ (D * (S ⊗ₖ H) * D).PosSemidef := by sorry

end OMA.S_mo_452881
