import OMAReductions.R_oeis_a064807_R1
import Mathlib

namespace OMA.R_oeis_a064807_R1_H2_R2

open ArithmeticFunction

private theorem three_dvd_sigma (n : ℕ) (hn : n % 3 = 2) : 3 ∣ sigma 1 n := by
  have hlocal : ∀ x y : ZMod 3, x * y = 2 → x + y = 0 := by decide
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 3) + ((n / d : ℕ) : ZMod 3) = 0 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod n 3, hn]
    rfl
  have hsum := Finset.sum_eq_zero hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  exact (show ∀ x : ZMod 3, x + x = 0 → x = 0 by decide) _ hsum

private theorem coprime_two_odd {m : ℕ} (hm : Odd m) : Nat.Coprime 2 m := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  obtain ⟨w, hw⟩ := hm
  omega

private theorem sigma_two_mul {m : ℕ} (hm : Odd m) : sigma 1 (2 * m) = 3 * sigma 1 m := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprime_two_odd hm),
    (show sigma 1 2 = 3 by decide)]

private theorem sigma_four_mul {m : ℕ} (hm : Odd m) : sigma 1 (4 * m) = 7 * sigma 1 m := by
  have hcop : Nat.Coprime 4 m := (coprime_two_odd hm).pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, (show sigma 1 4 = 7 by decide)]

/-- When the exact power of two dividing the original number is two or four, one of the remaining cases
requires an odd multiperfect number of even abundancy in these residues. -/
def H1 : Prop :=
  ∀ m j : ℕ, Odd m → (m % 9 = 2 ∨ m % 9 = 4) → sigma 1 m ≠ 2 * j * m

/-- The case with a factor of seven is now an equation on an odd argument. -/
def H2 : Prop :=
  ∀ t j : ℕ, Odd t → t % 9 = 8 → sigma 1 (7 * t) ≠ 12 * j * t

section

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a064807_R1.H2 := by
  intro h₁ h₂ n _ hmult heven _
  obtain ⟨k, hk⟩ := hmult
  have he : 2 ∣ n := by
    obtain ⟨w, hw⟩ := heven
    omega
  have two_case (hr : n % 9 = 4 ∨ n % 9 = 8) (h4 : ¬ 4 ∣ n) : False := by
    let m := n / 2
    have hn2 : n = 2 * m := (Nat.mul_div_cancel' he).symm
    have hodd : Odd m := ⟨m / 2, by omega⟩
    have hres : m % 9 = 2 ∨ m % 9 = 4 := by omega
    have hsum : 3 * sigma 1 m = n * k := by rw [← sigma_two_mul hodd, ← hn2, hk]
    have hd : 3 ∣ n * k := hsum ▸ dvd_mul_right 3 (sigma 1 m)
    have hk3 : 3 ∣ k := ((show Nat.Prime 3 by decide).dvd_mul.mp hd).resolve_left (by omega)
    obtain ⟨j, rfl⟩ := hk3
    have heq : 3 * sigma 1 m = 3 * (2 * j * m) := hsum.trans (by rw [hn2]; ring)
    exact h₁ m j hodd hres (by omega)
  refine ⟨fun hr => by_contra fun hn => two_case (Or.inl hr) hn, ?_⟩
  intro hr
  by_contra h8
  by_cases h4 : 4 ∣ n
  · let m := n / 4
    have hn4 : n = 4 * m := (Nat.mul_div_cancel' h4).symm
    have hodd : Odd m := ⟨m / 2, by omega⟩
    have hm9 : m % 9 = 2 := by omega
    have hsum : 7 * sigma 1 m = n * k := by rw [← sigma_four_mul hodd, ← hn4, hk]
    by_cases hm7 : 7 ∣ m
    · have hs3 : 3 ∣ sigma 1 m := three_dvd_sigma m (by omega)
      have hd3 : 3 ∣ n * k := hsum ▸ dvd_mul_of_dvd_right hs3 7
      have hk3 : 3 ∣ k := ((show Nat.Prime 3 by decide).dvd_mul.mp hd3).resolve_left (by omega)
      obtain ⟨j, rfl⟩ := hk3
      obtain ⟨t, ht⟩ := hm7
      have htOdd : Odd t := by
        obtain ⟨w, hw⟩ := hodd
        exact ⟨t / 2, by omega⟩
      have ht9 : t % 9 = 8 := by omega
      have heq : 7 * sigma 1 (7 * t) = 7 * (12 * j * t) := by
        calc
          7 * sigma 1 (7 * t) = n * (3 * j) := by rw [← ht, hsum]
          _ = 7 * (12 * j * t) := by rw [hn4, ht]; ring
      exact h₂ t j htOdd ht9 (by omega)
    · have hn7 : ¬ 7 ∣ n := by
        rw [hn4]
        exact fun h => ((show Nat.Prime 7 by decide).dvd_mul.mp h).elim (by decide) hm7
      have hd7 : 7 ∣ n * k := hsum ▸ dvd_mul_right 7 (sigma 1 m)
      have hk7 : 7 ∣ k := ((show Nat.Prime 7 by decide).dvd_mul.mp hd7).resolve_left hn7
      obtain ⟨j, rfl⟩ := hk7
      have heq : 7 * sigma 1 m = 7 * (2 * (2 * j) * m) := hsum.trans (by rw [hn4]; ring)
      exact h₁ m (2 * j) hodd (Or.inl hm9) (by omega)
  · exact two_case (Or.inr hr) h4

end

end OMA.R_oeis_a064807_R1_H2_R2
