import Mathlib
/-! # Failure of faithfully flat descent in this situation
https://mathoverflow.net/questions/514164

For the smooth affine line over a point and its structure bundle, take the diagonal divisor. Choose the second defining section by pulling the first back along the swap, not by independently rescaling it. For every constant choice of frame the resulting ratio is forced and fails the triple-product identity. The structure bundle itself does descend (the identity is a different datum). -/
namespace OMA.S_mo_514164
open MvPolynomial
abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ
def cocycle (u : (R 2)ˣ) : Prop :=
    rename (![0,1] : Fin 2 → Fin 3) (u : R 2) * rename (![1,2] : Fin 2 → Fin 3) (u : R 2) = rename (![0,2] : Fin 2 → Fin 3) (u : R 2)
theorem main : Prime (X 0 - X 1 : R 2) ∧ cocycle 1 ∧
    ∀ c : ℂ, c ≠ 0 → let s : R 2 := C c * (X 0 - X 1)
      ∃! u : (R 2)ˣ, rename (Equiv.swap (0 : Fin 2) 1) s = ↑u * s ∧ ¬ cocycle u := by sorry
end OMA.S_mo_514164
