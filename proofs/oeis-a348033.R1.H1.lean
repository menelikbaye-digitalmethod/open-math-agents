import OMAReductions.R_oeis_a348033_R1

/-!
Step oeis-a348033.R1.H1: an even superperfect number is a power of two
(Suryanarayana, 1969).

Write `x = 2 ^ r * m` with `m` odd; `r ≥ 1` since `x` is even. Put `Q = 2 ^ (r + 1) - 1 ≥ 3`.
Then `σ x = Q * σ m`. The multiples `σ m * d` of `σ m` by the divisors `d` of `Q` are
divisors of `Q * σ m`, so `σ (σ x) ≥ σ m * σ Q ≥ σ m * (Q + 1) = σ m * 2 ^ (r + 1)`.
If `m > 1` then `σ m ≥ m + 1`, so `σ (σ x) ≥ (m + 1) * 2 ^ (r + 1) > 2 * x`, against
`σ (σ x) = 2 * x`. Hence `m = 1` and `x = 2 ^ r`.
-/

open ArithmeticFunction OMA.R_oeis_a348033_R1 in
theorem OMA.solution : OMA.R_oeis_a348033_R1.H1 := by
  intro x hx _hev hsp
  obtain ⟨r, m, hm, rfl⟩ := factor_two_pow x (by omega)
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  · exfalso
    -- `r ≥ 1`, as `2 ^ r * m` is even while `m` is odd
    have hr : r ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at _hev
      exact (Nat.not_even_iff_odd.mpr hm) _hev
    have hcop : Nat.Coprime (2 ^ r) m :=
      Nat.Coprime.pow_left r (Nat.coprime_two_left.mpr hm)
    have hfour : 4 ≤ 2 ^ (r + 1) := by
      have h := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ r + 1 by omega)
      omega
    -- `σ m ≥ m + 1` and `σ Q ≥ Q + 1 = 2 ^ (r + 1)`
    have hsm : m + 1 ≤ sigma 1 m := sigma_gt_self hm1
    have hsQ : 2 ^ (r + 1) ≤ sigma 1 (2 ^ (r + 1) - 1) := by
      have h := sigma_gt_self (n := 2 ^ (r + 1) - 1) (by omega)
      omega
    -- `σ m * σ Q ≤ σ (Q * σ m) = σ (σ x) = 2 * x`
    have hkey : sigma 1 m * sigma 1 (2 ^ (r + 1) - 1)
        ≤ sigma 1 ((2 ^ (r + 1) - 1) * sigma 1 m) :=
      sigma_mul_ge_mul_sigma (a := 2 ^ (r + 1) - 1) (k := sigma 1 m) (by omega)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow] at hsp
    rw [hsp] at hkey
    have hlow : (m + 1) * 2 ^ (r + 1) ≤ sigma 1 m * sigma 1 (2 ^ (r + 1) - 1) :=
      Nat.mul_le_mul hsm hsQ
    have hexp : (m + 1) * 2 ^ (r + 1) = 2 * (2 ^ r * m) + 2 ^ (r + 1) := by ring
    omega
  · have hm0 : 0 < m := hm.pos
    have hmeq : m = 1 := by omega
    exact ⟨r, by rw [hmeq, mul_one]⟩
