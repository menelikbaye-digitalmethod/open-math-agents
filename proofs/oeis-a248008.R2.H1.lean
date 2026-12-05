import OMAReductions.R_oeis_a248008_R2
import Mathlib

/-!
# OEIS A248008: Coprime divisor of `sigma 1 n`

For `n < D`, `Nat.Coprime D n`, and `D ∣ sigma 1 n`, taking `m = D - n` gives
`m + n = D`, `Nat.Coprime m n`, and `D ∣ sigma 1 n ∣ sigma 1 m * sigma 1 n = sigma 1 (m * n)`.
-/

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := by
  intro n D hlt hcop hdvd
  refine ⟨D - n, by omega, ?_⟩
  have hsum : D - n + n = D := Nat.sub_add_cancel hlt.le
  rw [hsum]
  have hcmn : Nat.Coprime (D - n) n := by
    have h : Nat.Coprime (D - n + n) n := by rwa [hsum]
    exact (Nat.coprime_add_self_left.mp h)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcmn]
  exact dvd_mul_of_dvd_right hdvd _
