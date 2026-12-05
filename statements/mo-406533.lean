import Mathlib

/-!
# Smallest eigenvalue of Laplacian of periodic lattice after removing a vertex

Source: https://mathoverflow.net/questions/406533

The regulated lattice eigenvalues are precisely the real roots of a
scalar equation affine in the regulator. Its two coefficients are
the unregulated characteristic determinant and a single diagonal
cofactor, both independent of the regulator. The smallest real root
therefore gives the smallest eigenvalue for any regulator strength.
-/

namespace OMA.S_mo_406533

open Matrix
open scoped Classical

def lattice (N : ℕ) [NeZero N] : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  fun u v => (if u = v then 4 else 0) -
    (if v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨
        v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1) then 1 else 0)

theorem main : ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ (a : ZMod N × ZMod N) (s z : ℝ),
    let L := lattice N
    let P : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ := z • 1 - L
    let D := Matrix.single a a s
    z ∈ spectrum ℝ (L + D) ↔ P.det - s * P.adjugate a a = 0 := by
  sorry

end OMA.S_mo_406533
