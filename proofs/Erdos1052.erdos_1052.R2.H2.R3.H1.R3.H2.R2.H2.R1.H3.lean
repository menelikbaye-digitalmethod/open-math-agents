import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

/-! Along a descent `p = x0 > x1 > ... > xk = q` with each `x(i+1)` in `S` (odd primes) dividing `1 + x(i)`,
the first step gives `2 * x1 ≤ 1 + p` (an odd divisor of the even `1 + p`), and later points are smaller,
so `2 * q ≤ 1 + p` once `q < p`; then `13 ≤ p`. Likewise the odd `p` divides the even `1 + r`, so
`2 * p ≤ 1 + r`, `25 ≤ r`, and `25, 26, 27, 28` are not prime, so `29 ≤ r`. -/

namespace DescentFloors

/-- An odd divisor `z` of an even number `n + 1` satisfies `2 * z ≤ n + 1`. -/
theorem two_mul_le_of_odd_dvd (z n : ℕ) (hz : Odd z) (hn : Even (1 + n)) (hd : z ∣ 1 + n) :
    2 * z ≤ 1 + n := by
  have h2 : 2 ∣ 1 + n := even_iff_two_dvd.mp hn
  have hcop : Nat.Coprime 2 z := (Nat.coprime_two_left).mpr hz
  have h2z : 2 * z ∣ 1 + n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  exact Nat.le_of_dvd (by omega) h2z

/-- Every point `y` reached from an odd `p` by the descent is `p` itself or satisfies `2 * y ≤ 1 + p`. -/
theorem descent_floor (S : Finset ℕ) (p y : ℕ) (hp : Odd p)
    (hS : ∀ x ∈ S, x.Prime ∧ 3 ≤ x)
    (h : Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) p y) :
    y = p ∨ 2 * y ≤ 1 + p := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail y z _ hyz ih =>
    obtain ⟨hzS, hzy, hzd⟩ := hyz
    right
    rcases ih with rfl | hle
    · have hzodd : Odd z := (hS z hzS).1.odd_of_ne_two (by have := (hS z hzS).2; omega)
      have hev : Even (1 + y) := by
        rw [add_comm]; exact hp.add_one
      exact two_mul_le_of_odd_dvd z y hzodd hev hzd
    · omega

end DescentFloors

open DescentFloors in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  intro S r p q hr hp hq hq7 hqp hpr hpd hS hreach
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have h2q : 2 * q ≤ 1 + p := by
    rcases descent_floor S p q hpodd hS hreach with h | h
    · omega
    · exact h
  have hev : Even (1 + r) := by
    rw [add_comm]; exact hrodd.add_one
  have h2p : 2 * p ≤ 1 + r := two_mul_le_of_odd_dvd p r hpodd hev hpd
  refine ⟨h2q, by omega, h2p, ?_⟩
  by_contra hlt
  have h25 : 25 ≤ r := by omega
  interval_cases r <;> norm_num at hr
