import OMAStatements.S_oeis_a122437

open OMA.S_oeis_a122437

theorem OMA.solution : type_of% @OMA.S_oeis_a122437.main := by
  intro h n hn d hdrop
  have hfirst := (h n hn d).mp hdrop
  cases d with
  | zero =>
    have hlt := hfirst.1
    change 3 ^ 0 < 2 ^ 0 at hlt
    norm_num at hlt
  | succ d =>
    let u := oddSteps n (d + 1)
    have hupper : 3 ^ u < 2 ^ (d + 1) := hfirst.1
    have hprev : 2 ^ d ≤ 3 ^ oddSteps n d := by
      by_contra! hlt
      have hle : d + 1 ≤ d := hfirst.2 hlt
      omega
    have hu : oddSteps n d ≤ u := Nat.le_add_right _ _
    have hlower := hprev.trans (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
    have hsix : 6 ^ u = 3 ^ u * 2 ^ u := by
      rw [show (6 : ℕ) = 3 * 2 by decide, mul_pow]
    have hlog : Nat.log 2 (6 ^ u) = d + u := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rw [pow_add, hsix]
        exact Nat.mul_le_mul_right _ hlower
      · rw [show d + u + 1 = (d + 1) + u by omega, pow_add, hsix]
        exact Nat.mul_lt_mul_of_pos_right hupper (by positivity)
    exact ⟨u, by change d + 1 + u = Nat.log 2 (6 ^ u) + 1; omega⟩
