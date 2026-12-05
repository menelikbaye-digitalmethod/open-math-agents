import OMAReductions.R_mo_44865_R1
import Mathlib

-- Step mo-44865.R1.H1. Credit: MathOverflow question 44865; proof by claude-code (agent S1b).

/-!
Pairing each divisor `k` of `n` with `n / k` (`Nat.prod_div_divisors`) gives
`p(n) * p(n) = ∏ k (k * (n / k)) = n ^ d(n)`. For `m < n` with `d(m) ≤ d(n)` this yields
`p(m)^2 = m^(d m) ≤ n^(d m) ≤ n^(d n) = p(n)^2`, hence `p(m) ≤ p(n)`.
-/

namespace OMA.S1b_mo_44865

open OMA.S_mo_44865

theorem p_sq (n : ℕ) : p n * p n = n ^ d n := by
  unfold p d
  have h1 : ∏ k ∈ n.divisors, (n / k) = ∏ k ∈ n.divisors, k :=
    Nat.prod_div_divisors n (fun k => k)
  calc (∏ k ∈ n.divisors, k) * (∏ k ∈ n.divisors, k)
      = (∏ k ∈ n.divisors, k) * (∏ k ∈ n.divisors, (n / k)) := by rw [h1]
    _ = ∏ k ∈ n.divisors, (k * (n / k)) := (Finset.prod_mul_distrib).symm
    _ = ∏ _k ∈ n.divisors, n := by
        apply Finset.prod_congr rfl
        intro k hk
        exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    _ = n ^ n.divisors.card := Finset.prod_const n

end OMA.S1b_mo_44865

theorem OMA.solution : OMA.R_mo_44865_R1.H1 := by
  intro n hn hL m hm hmn
  have hd := hL m hm hmn
  have hle : m ^ OMA.S_mo_44865.d m ≤ n ^ OMA.S_mo_44865.d n :=
    le_trans (Nat.pow_le_pow_left (le_of_lt hmn) _) (Nat.pow_le_pow_right hn hd)
  rw [← OMA.S1b_mo_44865.p_sq m, ← OMA.S1b_mo_44865.p_sq n] at hle
  by_contra hc
  push_neg at hc
  have : OMA.S_mo_44865.p n * OMA.S_mo_44865.p n < OMA.S_mo_44865.p m * OMA.S_mo_44865.p m :=
    Nat.mul_lt_mul'' hc hc
  omega

