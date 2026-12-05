import Mathlib

/-!
# Exact off-diagonal energy change in a parallel Jacobi stage

Source: https://mathoverflow.net/questions/77434/convergence-speed-of-jacobi-eigenvalue-algorithm-for-parallel-orderingbrent-luk
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For real symmetric four-by-four matrices, we verify the energy
identity for the two pivots in one disjoint-pair stage. The first
stage pairs coordinates 1,2 and 3,4. The same identity applies to
later stages after relabelling. No multi-sweep rate is asserted.
-/

namespace OMA.S_mo_77434

def residual (a d b c s : ℝ) : ℝ :=
  (c^2-s^2)*b + c*s*(d-a)

def crossBlock (x y z w c s u v : ℝ) : ℝ :=
  ((c*x+s*z)*u+(c*y+s*w)*v)^2 +
  (-(c*x+s*z)*v+(c*y+s*w)*u)^2 +
  ((-s*x+c*z)*u+(-s*y+c*w)*v)^2 +
  (-(-s*x+c*z)*v+(-s*y+c*w)*u)^2

theorem main : ∀ (a d b e f g x y z w c s u v : ℝ) (hleft : c^2+s^2=1) (hright : u^2+v^2=1) (h₁ : residual a d b c s = 0) (h₂ : residual e f g u v = 0),
    let before := 2*(b^2+g^2+x^2+y^2+z^2+w^2)
    let after := 2*((residual a d b c s)^2+(residual e f g u v)^2+
      crossBlock x y z w c s u v)
    after = before - 2*(b^2+g^2) := by
  sorry

end OMA.S_mo_77434
