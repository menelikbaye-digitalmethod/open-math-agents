import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1
-- The right side has 7 and 41 to the first power only (P is a set of primes other than 2, 3).
-- On the left 7 divides 41 + 1 and 41 divides 1 + 3^764, so a second p with 7 | p + 1, or any p
-- with 41 | p + 1, would put a square on the left. The chain residues then follow modulo 15
-- (2^e = 2 forces e = 1 mod 4), modulo 32 (e >= 5) and modulo 7 (2^e has period 3).

namespace A7E1052C

lemma rhs_not_sq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (l : ℕ) (hl : l.Prime) (hlP : l ∈ P)
    (h2 : l ≠ 2) (h3 : l ≠ 3) (m : ℕ) : ¬ l ^ 2 ∣ 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p := by
  intro h
  rw [← Finset.mul_prod_erase P (fun p => p) hlP] at h
  have h' : l * l ∣ l * (2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P.erase l, p) := by
    rw [← sq]
    convert h using 1
    ring
  have h'' := (mul_dvd_mul_iff_left hl.ne_zero).mp h'
  rcases (Nat.Prime.dvd_mul hl).mp h'' with h4 | h4
  · rcases (Nat.Prime.dvd_mul hl).mp h4 with h5 | h5
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h5))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h5))
  · obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finset_prod_iff hl.prime _).mp h4
    have hqP := Finset.mem_of_mem_erase hq
    have hql := Finset.ne_of_mem_erase hq
    exact hql ((Nat.prime_dvd_prime_iff_eq hl (hP q hqP)).mp hlq).symm

lemma pow_mod_period (a n k e : ℕ) (hn : 1 < n) (h : a ^ k % n = 1) :
    a ^ e % n = a ^ (e % k) % n := by
  conv_lhs => rw [← Nat.div_add_mod e k, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (a ^ k) (e / k) n, h, one_pow, Nat.one_mod_eq_one.mpr (by omega),
    one_mul, Nat.mod_mod]

end A7E1052C

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m hm hm2 P hP h3 h41 h7 heq
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have part1 : ∀ p ∈ P, p ≠ 41 → p % 7 ≠ 6 := by
    intro p hp hp41 hp7
    have hsub : ({p, 41} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact h41
    have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun q => q + 1) hsub
    rw [Finset.prod_pair hp41] at hdiv
    have h49 : 7 ^ 2 ∣ (p + 1) * (41 + 1) := by
      obtain ⟨c, hc⟩ : 7 ∣ p + 1 := by omega
      exact ⟨c * 6, by rw [hc]; ring⟩
    have hL : 7 ^ 2 ∣ (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ q ∈ P, (q + 1) :=
      (h49.trans hdiv).trans (dvd_mul_left _ _)
    rw [heq] at hL
    exact A7E1052C.rhs_not_sq P hPp 7 (by norm_num) h7 (by norm_num) (by norm_num) m hL
  refine ⟨part1, ?_, ?_⟩
  · intro p hp hp41
    have h1 : p + 1 ∣ ∏ q ∈ P, (q + 1) := Finset.dvd_prod_of_mem (fun q => q + 1) hp
    have h3764 : 3 ^ 764 % 41 = 40 := by
      rw [show (764 : ℕ) = 8 * 95 + 4 from rfl, pow_add, pow_mul, Nat.mul_mod,
        Nat.pow_mod (3 ^ 8) 95 41]
      norm_num
    have h2 : 41 ∣ 1 + 3 ^ 764 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, h3764]
    have h3' : 41 ∣ p + 1 := by omega
    have hL : 41 ^ 2 ∣ (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ q ∈ P, (q + 1) := by
      rw [sq, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h2 (h3'.trans h1)) _
    rw [heq] at hL
    exact A7E1052C.rhs_not_sq P hPp 41 (by norm_num) h41 (by norm_num) (by norm_num) m hL
  · intro x y z e hx hy hz hx15 hy15 hz15 hxy hyz he1
    clear heq
    have hy7 : y % 7 ≠ 6 := part1 y hy (by omega)
    have hz7 : z % 7 ≠ 6 := part1 z hz (by omega)
    have hxprime := hPp x hx
    have h2e15 := A7E1052C.pow_mod_period 2 15 4 e (by norm_num) (by norm_num)
    have h2e7 := A7E1052C.pow_mod_period 2 7 3 e (by norm_num) (by norm_num)
    have hm15 : (1 + y) % 15 = (2 ^ e % 15) * (z % 15) % 15 := by rw [hyz, Nat.mul_mod]
    have hm7 : (1 + y) % 7 = (2 ^ e % 7) * (z % 7) % 7 := by rw [hyz, Nat.mul_mod]
    have he4 : e % 4 = 1 := by
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h
      · rw [h] at h2e15
        norm_num at h2e15
        rw [h2e15] at hm15
        clear * - hm15 hy15 hz15
        omega
      · exact h
      · rw [h] at h2e15
        norm_num at h2e15
        rw [h2e15] at hm15
        clear * - hm15 hy15 hz15
        omega
      · rw [h] at h2e15
        norm_num at h2e15
        rw [h2e15] at hm15
        clear * - hm15 hy15 hz15
        omega
    have he5 : 5 ≤ e := by clear * - he4 he1; omega
    have h32 : 2 ^ 5 ∣ 1 + y := by
      rw [hyz]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 he5) z
    norm_num at h32
    have hy7' : y % 7 ≠ 4 := by
      intro h
      have h7x : 7 ∣ x := by clear * - h hxy; omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hxprime).mp h7x
      clear * - this hx15
      omega
    have hx960 : x % 960 = 61 := by clear * - hxy hy15 h32; omega
    have hy480 : y % 480 = 31 := by clear * - hy15 h32; omega
    have hx74 : x % 7 ≠ 4 := by clear * - hxy hy7; omega
    refine ⟨he5, he4, hx960, hy480, hx74, hy7', ?_, ?_⟩
    · intro h
      rw [h] at h2e7
      norm_num at h2e7
      rw [h2e7] at hm7
      clear * - hm7 hz7
      omega
    · intro h
      rw [h] at h2e7
      norm_num at h2e7
      rw [h2e7] at hm7
      clear * - hm7 hz7
      omega
