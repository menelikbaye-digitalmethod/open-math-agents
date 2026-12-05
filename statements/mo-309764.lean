import Mathlib
open Set

namespace OMA.S_mo_309764

/-- In the one-dimensional split `(0,2)=(0,1)∪{1}∪(1,2)`, the datum
`u(x)=x` has the explicit extension `v(x)=1-|x-1|`. It agrees with `u` on the
first subinterval, vanishes at both outer endpoints, and is 1-Lipschitz. This
is one concrete case of MathOverflow 309764; Sobolev-space and trace machinery
are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let v : ℝ → ℝ := fun x => 1 - |x-1|
    v 0 = 0 ∧ v 2 = 0 ∧ (∀ x ∈ Icc 0 1, v x = x) ∧
      ∀ x y, dist (v x) (v y) ≤ dist x y := by
  sorry

end OMA.S_mo_309764