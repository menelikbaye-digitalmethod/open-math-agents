import OMAStatements.S_mo_106066
import Mathlib

-- Problem: MO 106066, the generalized distributivity law for the q-product (disproof).
-- Upstream: formal-conjectures statements/mo-106066.lean:0 (declaration OMA.S_mo_106066.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The affirmative reading fails at `q = 0`, where `x ⊗_0 y = x + y - 1`. For every `p`,
`2 ⊗_p 1 = 2` (for `p = 1` this is `2 * 1`; otherwise `(2^(1-p) + 1 - 1)^(1/(1-p)) = 2`), so at
`x = 2`, `y = z = 1` the law would read `2 ⊗_0 2 = 3 = 2 + 2 = 4`. -/

namespace MO106066Aux

open OMA.S_mo_106066

theorem q0 : qprod 0 2 (1 + 1) = 3 := by
  simp only [qprod]
  norm_num

theorem qp (p : ℝ) : qprod p 2 1 = 2 := by
  unfold qprod
  split_ifs with hp
  · norm_num
  · have hs : (1 - p) ≠ 0 := by
      intro h
      apply hp
      linarith
    rw [Real.one_rpow, add_sub_cancel_right, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hs, Real.rpow_one]

theorem refute : ¬ (∀ q : ℝ, ∃ p : ℝ, ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
    qprod q x (y + z) = qprod p x y + qprod p x z) := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  have h1 := hp 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  rw [q0, qp] at h1
  norm_num at h1

end MO106066Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106066.main) := MO106066Aux.refute
