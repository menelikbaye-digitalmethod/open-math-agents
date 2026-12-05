import Mathlib

/-!
# Eigenvalue bounds for a scaled saddle-point block matrix

Source: https://mathoverflow.net/questions/377940
Credit: @marcusbuffett

The eigenvalues lie in two explicit families of disks. The upper-block
centers and radii scale with α. The lower-block disks are centered at zero
and their radii scale with β. The bounds include complex eigenvalues when
the two real parameters have opposite signs.
-/

namespace OMA.S_mo_377940

open Matrix

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ), m < n → A.PosDef →
    let T := Matrix.fromBlocks (a • A) (a • B.transpose) (b • B) (0 : Matrix (Fin m) (Fin m) ℝ)
    ∀ z : ℂ, Module.End.HasEigenvalue (T.map Complex.ofReal).toLin' z →
      (∃ i : Fin n, ‖z - ((a * A i i : ℝ) : ℂ)‖ ≤
        |a| * ((∑ j ∈ Finset.univ.erase i, |A i j|) + ∑ j, |B j i|)) ∨
      (∃ k : Fin m, ‖z‖ ≤ |b| * ∑ j, |B k j|) := by sorry

end OMA.S_mo_377940
