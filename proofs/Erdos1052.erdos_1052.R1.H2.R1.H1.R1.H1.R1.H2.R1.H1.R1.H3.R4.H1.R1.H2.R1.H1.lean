import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H2.R1
-- Credit: @quenzburn (weakening wrapper). The proof of T4Src.sol below is the merged proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1 (PR #66892 by @kumagi), copied verbatim with its statement inlined; this step is that statement with extra hypotheses.


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 472, so 2^472 + 1 divides 2^a + 1.
-- Forced simple primes of n: 337 <- 673 <- 25342605037666235678081 (prime factor of 2^472 + 1).
-- Contradiction: 13 ^ 2 divides 337 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem lucasFromFactors {n : ℕ} (a : ZMod n) (ps : List (ℕ × ℕ))
    (factor : n - 1 = (ps.map fun (p, e) => p ^ e).prod) (full : a ^ (n - 1) = 1)
    (proper : ∀ pe ∈ ps, pe.1.Prime ∧ a ^ ((n - 1) / pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n a full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨p, e⟩, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨pp, hne⟩ := proper (p, e) hp
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq pp).mp (hq.dvd_of_dvd_pow hd)
  exact hne

theorem prime_231388057 : Nat.Prime 231388057 := by
  refine lucasFromFactors (5 : ZMod 231388057) [(2, 3), (3, 3), (1071241, 1)]
    (by decide) (by reduce_mod_char) ?_
  intro pe hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine lucasFromFactors (3 : ZMod 25342605037666235678081)
    [(2, 7), (5, 1), (59, 1), (41771, 1), (69439, 1), (231388057, 1)]
    (by decide) (by reduce_mod_char) ?_
  intro pe hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_231388057 | norm_num, by reduce_mod_char; decide⟩

/-- `a` is not an odd multiple of `472` when a power of `3` is the only repeated odd prime power. -/
theorem k_d472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 472 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 472 = (2 ^ 200) ^ 2 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25342605037666235678081 : 25342605037666235678081 ∈ P :=
    S2 25342605037666235678081 prime_25342605037666235678081 (by norm_num) (hnz (by norm_num)) (R 25342605037666235678081 (by norm_num))
  have g673 : 673 ∈ P :=
    S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 25342605037666235678081 g25342605037666235678081 (by norm_num)
  have g337 : 337 ∈ P :=
    S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)

end OMA.Helpers

theorem T4Src.sol :
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 944 = 472 → padicValNat 2 n ≤ A := by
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
  have hD : n.factorization 2 % (2 * 472) = 472 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 472) hD)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1.H1
  obtain ⟨A, hA⟩ := T4Src.sol
  refine ⟨A, ?_⟩
  intros
  apply hA <;> assumption
