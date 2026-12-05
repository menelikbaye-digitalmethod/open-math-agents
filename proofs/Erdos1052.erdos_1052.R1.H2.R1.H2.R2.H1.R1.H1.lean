import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Unitary Perfect Balance Equation and Prime Count Bound for 4 | v_2(n)

Proves `Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H1`: for any unitary perfect number `n`
with `4 ∣ padicValNat 2 n` and `S` the set of repeated odd primes of `n`, we have
`4 ≤ padicValNat 2 n`, the factored balance identity over `2`, `S`, and `P = (n.primeFactors.erase 2) \ S`,
and `S.card + P.card ≤ padicValNat 2 n + 1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self
  sum_udiv_of_isUnitaryPerfect)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn h4 S hS
  dsimp only
  set P := (n.primeFactors.erase 2) \ S
  have hn_pos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n := prod_eq_two_mul hn
  have hself : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := prod_primeFactors_pow_self hn0
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := by
    by_contra hn2
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      have h2f : ∀ r ∈ n.primeFactors, 2 ∣ 1 + r ^ n.factorization r := by
        intro r hr
        obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hr
        have hr2 : r ≠ 2 := fun heq => hn2 (heq ▸ hrd)
        obtain ⟨k, hk⟩ := (hrp.odd_of_ne_two hr2).pow (n := n.factorization r)
        exact ⟨k + 1, by omega⟩
      have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
        rw [← hprod]
        simpa [Finset.prod_const] using Finset.prod_dvd_prod_of_dvd _ _ h2f
      have hle : n.primeFactors.card ≤ (2 * n).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hn2] at hle
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with hc0 | hc1
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
      rw [hempty, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hpmem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpmem
      have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpd
      have h2le : 2 ≤ p ^ n.factorization p :=
        hpp.two_le.trans (Nat.le_self_pow (by omega) p)
      rw [hp_eq, Finset.prod_singleton] at hprod hself
      omega
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  have ha4 : 4 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) h4
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨hqp, hq2, hqsq⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
      ⟨hqp, (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hqsq, hn0⟩⟩
  have hPfac : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpE, hpnotS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hpE
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpmem
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    have h2 : ¬ 2 ≤ n.factorization p := fun hle => by
      have hsq : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hn0).mpr hle
      exact hpnotS ((hS p).mpr ⟨hpp, hp2, hsq⟩)
    omega
  have hdisj : Disjoint S P := disjoint_sdiff_self_right
  have hunion : S ∪ P = n.primeFactors.erase 2 := Finset.union_sdiff_of_subset hSsub
  have hbal : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    have hlhs : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
        (∏ p ∈ P, (1 + p)) = 2 * n := by
      have hP1 : ∏ p ∈ P, (1 + p) = ∏ p ∈ P, (1 + p ^ n.factorization p) :=
        Finset.prod_congr rfl (fun p hp => by rw [hPfac p hp, pow_one])
      rw [hP1, mul_assoc, ← Finset.prod_union hdisj, hunion, ← hfac2,
        Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) h2mem, hprod]
    have hrhs : 2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) =
        2 * n := by
      have hP2 : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p :=
        Finset.prod_congr rfl (fun p hp => by rw [hPfac p hp, pow_one])
      rw [hP2, pow_succ', mul_assoc, mul_assoc, ← Finset.prod_union hdisj, hunion, ← hfac2,
        Finset.mul_prod_erase n.primeFactors (fun r => r ^ n.factorization r) h2mem, hself]
    rw [hlhs, hrhs]
  have hcount : S.card + P.card ≤ padicValNat 2 n + 1 := by
    have hcard_eq : S.card + P.card = (n.primeFactors.erase 2).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hcard_eq]
    have h2e : ∀ r ∈ n.primeFactors.erase 2, 2 ∣ 1 + r ^ n.factorization r := by
      intro r hr
      obtain ⟨hr2, hrmem⟩ := Finset.mem_erase.mp hr
      have hrp : r.Prime := (Nat.mem_primeFactors.mp hrmem).1
      obtain ⟨k, hk⟩ := (hrp.odd_of_ne_two hr2).pow (n := n.factorization r)
      exact ⟨k + 1, by omega⟩
    have hpow : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
      have h1 : ∏ _r ∈ n.primeFactors.erase 2, (2 : ℕ) ∣
          ∏ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r) :=
        Finset.prod_dvd_prod_of_dvd _ _ h2e
      rw [Finset.prod_const] at h1
      have h2 : ∏ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r) ∣ 2 * n := by
        rw [← hprod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
      exact h1.trans h2
    have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac2] at hle
    omega
  exact ⟨ha4, hbal, hcount⟩
