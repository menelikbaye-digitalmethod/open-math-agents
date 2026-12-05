import Mathlib

/-!
# The lower bound on finite 2-adic complexity from an algebraic root

Source: https://arxiv.org/abs/2504.09933

Zhixiong Chen and Arne Winterhof, *On the Nth 2-adic Complexity of Binary
Sequences Identified with Algebraic 2-adic Integers*, Theorem 1 (v1),
lower-bound part. The reduction `x` of the 2-adic root modulo `2 ^ N`
is the residue specified by the first `N` bits. The bound holds for
every rational representation `p / q` of that residue, including a
minimal one. The logarithmic inequality is written using natural logs.
-/

namespace OMA.S_arxiv_2504_09933

theorem main : ∀ (d N : ℕ) (a : Fin (d + 1) → ℤ) (p q : ℤ)
    (x : ZMod (2 ^ N)),
    0 < q →
    (∀ t : ℚ, (∑ i, (a i : ℚ) * t ^ i.val) ≠ 0) →
    (∑ i, (a i : ZMod (2 ^ N)) * x ^ i.val) = 0 →
    (q : ZMod (2 ^ N)) * x = (p : ZMod (2 ^ N)) →
    let H : ℤ := ∑ i, |a i|
    let M : ℤ := max |p| |q|
    (2 : ℤ) ^ N ≤ H * M ^ d ∧
      (N : ℝ) * Real.log 2 ≤ Real.log (H : ℝ) + (d : ℝ) * Real.log (M : ℝ) := by sorry

end OMA.S_arxiv_2504_09933
