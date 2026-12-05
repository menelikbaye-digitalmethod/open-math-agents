import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1
import Mathlib

open scoped Classical BigOperators

private lemma card_dvd_shift_three_le {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun q => 3 ∣ 1 + q)).card ≤ c.factorization 3 + 1 := by
  have hw : Nat.Prime 3 := by decide
  have hw2 : (3 : ℕ) ≠ 2 := by decide
  let u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  let P_S := ∏ p ∈ S, p
  have hu0 : u ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hsh0 : (∏ p ∈ S, (1 + p)) ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hPS0 : P_S ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).1.pos)).ne'
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h1_le : ∀ q ∈ S.filter (fun q => 3 ∣ 1 + q), 1 ≤ (1 + q).factorization 3 := by
    intro q hq
    have hd : 3 ^ 1 ∣ 1 + q := by simpa only [pow_one] using (Finset.mem_filter.mp hq).2
    exact (hw.pow_dvd_iff_le_factorization (by positivity)).mp hd
  have hcard_le : (S.filter (fun q => 3 ∣ 1 + q)).card ≤ (∏ q ∈ S, (1 + q)).factorization 3 := by
    calc (S.filter (fun q => 3 ∣ 1 + q)).card
        = ∑ _q ∈ S.filter (fun q => 3 ∣ 1 + q), 1 := by simp
      _ ≤ ∑ q ∈ S.filter (fun q => 3 ∣ 1 + q), (1 + q).factorization 3 := Finset.sum_le_sum h1_le
      _ ≤ ∑ q ∈ S, (1 + q).factorization 3 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
      _ = (∏ q ∈ S, (1 + q)).factorization 3 := by
          rw [← Nat.factorization_prod_apply (fun _ _ => by positivity)]
  have hlhs_le : (∏ q ∈ S, (1 + q)).factorization 3 ≤ ((2 * (2 ^ a * c)) * P_S).factorization 3 := by
    have hmul : (u * ∏ q ∈ S, (1 + q)).factorization 3 =
        u.factorization 3 + (∏ q ∈ S, (1 + q)).factorization 3 := by
      rw [Nat.factorization_mul hu0 hsh0, Finsupp.add_apply]
    change _ ≤ ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 3
    rw [← hbal, hmul]
    omega
  have h2ac : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ']; ring
  have hrhs_eq : ((2 * (2 ^ a * c)) * P_S).factorization 3 = c.factorization 3 + P_S.factorization 3 := by
    rw [h2ac, Nat.factorization_mul (by positivity) hPS0,
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hw2), zero_add]
  have hsq : Squarefree P_S :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hne =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx).1 (hS y hy).1).mpr hne))
      (fun x hx => (hS x hx).1.squarefree)
  have hPS_le1 : P_S.factorization 3 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ P_S.factorization 3 := by omega
    have hw2_dvd : 3 * 3 ∣ P_S := by
      simpa only [pow_two] using (hw.pow_dvd_iff_le_factorization hPS0).mpr hge2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 hw) hw2_dvd
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1.H1 := by
  intro c hc _hc2
  refine ⟨c.factorization 3 + 1, fun a S _ha _hScard _hSsub hS hbal => ?_⟩
  have hsub : S.filter (fun r => r ∣ 2 ^ a + 1 ∧ r % 3 = 2) ⊆ S.filter (fun r => 3 ∣ 1 + r) := by
    intro r hr
    obtain ⟨hrS, _, hrmod⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, ⟨(1 + r) / 3, by omega⟩⟩
  exact (Finset.card_le_card hsub).trans (card_dvd_shift_three_le hc hS hbal)
