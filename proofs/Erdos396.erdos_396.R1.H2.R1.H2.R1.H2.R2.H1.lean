import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2

/-! Compute both remainders directly from the gap between the two factors. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro i c p r hc hi ⟨hpr, hgap, hp, hr⟩
  dsimp only
  let g := c * (r - p)
  change g < p at hgap
  change p ≤ 2 * g at hp
  change 2 * g ≤ r at hr
  have split : p + (r - p) = r := by omega
  constructor
  · have eq : c * p * r + i = (g * p + i) + p ^ 2 * c := by
      dsimp [g]
      nth_rw 1 [← split]
      ring
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    · nlinarith only [Nat.mul_le_mul_right p hp, Nat.zero_le i]
    · nlinarith only [Nat.mul_le_mul_right p (Nat.succ_le_of_lt hgap), hi]
  · have sum : c * p * r + g * r = r ^ 2 * c := by
      calc
        _ = c * (p + (r - p)) * r := by dsimp [g]; ring
        _ = _ := by rw [split]; ring
    have complement : g * r + (r - g) * r = r ^ 2 := by
      rw [← Nat.add_mul, show g + (r - g) = r by omega, pow_two]
    have blocks : r ^ 2 * (c - 1) + r ^ 2 = r ^ 2 * c := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show c - 1 + 1 = c by omega]
    have eq : c * p * r + i = ((r - g) * r + i) + r ^ 2 * (c - 1) := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    · nlinarith only [Nat.mul_le_mul_right r (show r ≤ 2 * (r - g) by omega), Nat.zero_le i]
    · nlinarith only [Nat.mul_le_mul_right r (show r - g + 1 ≤ r by omega), show i < r by omega]
