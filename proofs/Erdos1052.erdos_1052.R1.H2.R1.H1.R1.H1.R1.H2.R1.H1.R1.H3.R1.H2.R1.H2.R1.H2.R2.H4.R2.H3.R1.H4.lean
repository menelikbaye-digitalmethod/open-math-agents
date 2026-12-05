import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R2.H3.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2504, so 2^2504 + 1 divides 2^a + 1.
-- Forced simple primes of n: 541579 <- 26766067896961 (prime factor of 2^2504 + 1); 24711139 <- 26766067896961 (prime factor of 2^2504 + 1).
-- Contradiction: 5 divides both 541579 + 1 and 24711139 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private lemma pow_ne_one_of_dvd_pow {P : ℕ} (a : ZMod P) {q z k E R : ℕ} (hq : q.Prime)
    (hz : z.Prime) (hqx : q ∣ z ^ k) (hE : (P - 1) / z = E) (hR : a ^ E = ((R : ℕ) : ZMod P))
    (hne : ((R : ℕ) : ZMod P) ≠ 1) : a ^ ((P - 1) / q) ≠ 1 := by
  have h1 := (Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqx)
  subst h1
  rw [hE, hR]
  exact hne

theorem prime_26766067896961 : Nat.Prime 26766067896961 := by
  refine lucas_primality 26766067896961 (17 : ZMod 26766067896961) ?_ (fun q hq hd => ?_)
  · rw [show 26766067896961 - 1 = 26766067896960 from by norm_num]
    reduce_mod_char
  · have e : 26766067896961 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 7 ^ 1, 181 ^ 1, 313 ^ 1, 35153 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_dvd_pow 17 (z := 2) (k := 7) hq (by norm_num) hqx
        (E := 13383033948480) (R := 26766067896960) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 3) (k := 1) hq (by norm_num) hqx
        (E := 8922022632320) (R := 21016528702515) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 5) (k := 1) hq (by norm_num) hqx
        (E := 5353213579392) (R := 7276506031301) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 7) (k := 1) hq (by norm_num) hqx
        (E := 3823723985280) (R := 26630128778330) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 181) (k := 1) hq (by norm_num) hqx
        (E := 147878828160) (R := 10210182444069) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 313) (k := 1) hq (by norm_num) hqx
        (E := 85514593920) (R := 1091592468981) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 17 (z := 35153) (k := 1) hq (by norm_num) hqx
        (E := 761416320) (R := 3524054623119) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))

/-- `a` is not an odd multiple of `2504` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2504 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2504 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2504 = (2 ^ 200) ^ 12 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26766067896961 : 26766067896961 ∈ P :=
    S2 26766067896961 prime_26766067896961 (by norm_num) (hnz (by norm_num)) (R 26766067896961 (by norm_num))
  have g541579 : 541579 ∈ P :=
    S1 541579 (by norm_num) (by norm_num) (hnz (by norm_num)) 26766067896961 g26766067896961 (by norm_num)
  have g24711139 : 24711139 ∈ P :=
    S1 24711139 (by norm_num) (by norm_num) (hnz (by norm_num)) 26766067896961 g26766067896961 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 541579 g541579 24711139 g24711139 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H3_R1.H4 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2504) = 2504 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2504 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2504) hD)
