import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2

/-!
# 25-adic congruence and cyclotomic prime-divisor restriction for `Φ₅(v + 25 s³, v) = 5 t³`

Reduces `BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2` (the second Poonen equation (13)
branch, where the difference `d = 25 s³` is divisible by `25` and the quartic cofactor equals
`5 t³` with `5 ∤ t`) by proving in `H1` that any solution satisfies the exact 25-adic congruence
`t ^ 3 % 25 = v ^ 4 % 25`, every prime `p ∣ t` satisfies `p % 5 = 1`, `t % 10 = 1`, and `11 ≤ t`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-- 25-adic congruence and cyclotomic prime-divisor restriction for `Φ₅(v + 25 m, v) = 5 t³` with
`Nat.Coprime (25 * m) v` and `¬ 5 ∣ t`. -/
def H1 : Prop :=
  ∀ {v m t : ℕ}, 0 < v → 0 < m → Nat.Coprime (25 * m) v → ¬ 5 ∣ t →
    let d := 25 * m
    5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = 5 * t ^ 3 →
    t ^ 3 % 25 = v ^ 4 % 25 ∧ (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) ∧ t % 10 = 1 ∧ 11 ≤ t

/-- Remaining Poonen equation (13) `25 s³` branch with the 25-adic congruence, cyclotomic prime
divisor restriction, `t % 10 = 1`, and `11 ≤ t`. -/
def H2 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 0 < t → Nat.Coprime (25 * s ^ 3) v → ¬ 5 ∣ t →
    (if s % 3 = 0 then v % 9 = 1 ∨ v % 9 = 8
     else v % 9 = 3 * s ^ 3 % 9 ∨ (v + s ^ 3) % 9 = 0) →
    t ^ 3 % 25 = v ^ 4 % 25 → (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) → t % 10 = 1 → 11 ≤ t →
    let d := 25 * s ^ 3
    (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) ≠ 5 * t ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro hcyc hrem v s t hv hs ht hcop h5t hmod
  dsimp only
  intro heq
  have hm_pos : 0 < s ^ 3 := pow_pos hs 3
  obtain ⟨h25, hp5, ht10, ht11⟩ := hcyc hv hm_pos hcop h5t heq
  exact hrem hv hs ht hcop h5t hmod h25 hp5 ht10 ht11 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
