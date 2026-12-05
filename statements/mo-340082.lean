import Mathlib

namespace OMA.S_mo_340082

/-- A Latin rectangle over one common palette, with distinct symbols on
its main diagonal. The palette may have any size at least the longer side. -/
def RainbowLatin (m n p : ℕ) (fill : Fin m → Fin n → Fin p) : Prop :=
  (∀ i, Function.Injective (fill i)) ∧
  (∀ j, Function.Injective (fun i => fill i j)) ∧
  Function.Injective (fun k : Fin (min m n) =>
    fill (Fin.castLE (min_le_left _ _) k) (Fin.castLE (min_le_right _ _) k))

theorem main : ∀ m n p : ℕ, 0 < m → 0 < n → m ≠ n → max m n ≤ p →
    ∃ fill : Fin m → Fin n → Fin p, RainbowLatin m n p fill := by
  sorry

end OMA.S_mo_340082
