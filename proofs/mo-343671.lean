import OMAStatements.S_mo_343671
import Mathlib

/-!
Proof of mo-343671. Write `s(n) = σ(n)`. By multiplicativity, `s(2^k o) = (2^(k+1) - 1) s(o)`
for odd `o`, which gives `s(2m) + 2 [m even] s(m/2) = 3 s(m)`. Now
`A(y) + S(y) = 2 ∑_{n ≤ y, n even} s(n) = 2 ∑_{j ≤ y/2} s(2j)`, and with `N = ⌊4x⌋`,
`⌊4x⌋/2 = ⌊2x⌋`, `⌊2x⌋/2 = ⌊x⌋`, `∑_{j ≤ ⌊2x⌋} s(2j) = 3 S(2x) - 2 S(x)`.
-/

open OMA.S_mo_343671 ArithmeticFunction

namespace OMA.P_mo_343671

/-- `σ` as an integer-valued function. -/
def s (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ)

theorem s_two_pow (k : ℕ) : s (2 ^ k) = 2 ^ (k + 1) - 1 := by
  unfold s
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  push_cast
  have := geom_sum_mul (2 : ℤ) (k + 1)
  norm_num at this
  exact this

theorem s_mul (k o : ℕ) (ho : Odd o) : s (2 ^ k * o) = (2 ^ (k + 1) - 1) * s o := by
  unfold s
  have hc : Nat.Coprime (2 ^ k) o :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ho)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  rw [← s, s_two_pow]

theorem key (m : ℕ) : s (2 * m) + 2 * (if Even m then s (m / 2) else 0) = 3 * s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s]
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have h2 : 2 * (2 ^ k * o) = 2 ^ (k + 1) * o := by ring
  rw [h2, s_mul _ _ ho, s_mul _ _ ho]
  rcases k with _ | k
  · have : ¬ Even (2 ^ 0 * o) := by simpa using Nat.not_even_iff_odd.2 ho
    rw [if_neg this]
    ring
  · have he : Even (2 ^ (k + 1) * o) := ⟨2 ^ k * o, by ring⟩
    rw [if_pos he]
    have hd : 2 ^ (k + 1) * o / 2 = 2 ^ k * o := by
      have : 2 ^ (k + 1) * o = 2 * (2 ^ k * o) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hd, s_mul _ _ ho]
    ring

theorem ev (f : ℕ → ℤ) : ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, (if Even n then f (n / 2) else 0) = ∑ j ∈ Finset.Icc 1 (N / 2), f j
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), ev f N]
    rcases Nat.even_or_odd N with hN | hN
    · have h1 : ¬ Even (N + 1) := by rw [Nat.even_add_one]; exact not_not.2 hN
      have h2 : (N + 1) / 2 = N / 2 := by obtain ⟨r, rfl⟩ := hN; omega
      rw [if_neg h1, h2, add_zero]
    · have h1 : Even (N + 1) := Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hN)
      have h2 : (N + 1) / 2 = N / 2 + 1 := by obtain ⟨r, rfl⟩ := hN; omega
      rw [if_pos h1, h2, Finset.sum_Icc_succ_top (by omega)]

theorem A_add_S (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (-1) ^ n * s n + ∑ n ∈ Finset.Icc 1 N, s n =
      2 * ∑ j ∈ Finset.Icc 1 (N / 2), s (2 * j) := by
  rw [← ev (fun j => s (2 * j)) N, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_pos hn, hn.neg_one_pow, Nat.two_mul_div_two_of_even hn]; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 hn), hn.neg_one_pow]; ring

theorem sum_double (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, s (2 * j) =
      3 * ∑ j ∈ Finset.Icc 1 M, s j - 2 * ∑ j ∈ Finset.Icc 1 (M / 2), s j := by
  rw [← ev s M, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := key j
  linarith

end OMA.P_mo_343671

open OMA.P_mo_343671 in
theorem OMA.solution : type_of% @OMA.S_mo_343671.main := by
  intro x
  have h1 : ⌊4 * x⌋₊ / 2 = ⌊2 * x⌋₊ := by
    rw [← Nat.floor_div_natCast]; congr 1; push_cast; ring
  have h2 : ⌊2 * x⌋₊ / 2 = ⌊x⌋₊ := by
    rw [← Nat.floor_div_natCast]; congr 1; push_cast; ring
  have hA := A_add_S ⌊4 * x⌋₊
  rw [h1, sum_double, h2] at hA
  unfold A S
  change ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, (-1) ^ n * s n =
    -∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, s n + 6 * ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, s n -
      4 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, s n
  linarith
