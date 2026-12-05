import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H3.R1.H1.R41.H2: if p is the smallest odd prime factor of a unitary perfect n and p ∥ n, then
-- p + 1 is a power of 2. Indeed 1 + p divides σ*(n) = 2 n, so every odd prime q ∣ p + 1 divides
-- n; then p ≤ q ≤ (p + 1) / 2, which is impossible.
-- The lemma one_add_pow_dvd_two_mul is copied from reductions/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R1.lean.

namespace OMA.E1052R41H2

open Finset
open scoped BigOperators

lemma one_add_pow_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hn.2.ne'
  set Q := p ^ n.factorization p
  have hQ_pos : 0 < Q := pow_pos hp_pr.pos _
  have hQ_dvd : Q ∣ n := Nat.ordProj_dvd n p
  set m := n / Q
  have hnm : n = Q * m := (Nat.mul_div_cancel' hQ_dvd).symm
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  have hcop : Nat.Coprime Q m := by
    have hnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_pr hn0
    exact (hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left _
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  set Um := m.divisors.filter (fun u => Nat.Coprime u (m / u))
  have hsum_U : ∑ d ∈ U, d = 2 * n := by
    have hmem_n : n ∈ U := by
      simp only [U, Finset.mem_filter, Nat.mem_divisors, Nat.div_self hn.2]
      exact ⟨⟨dvd_rfl, hn0⟩, Nat.coprime_one_right n⟩
    have hprop : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hlt⟩, hd, hc⟩; exact ⟨hlt.ne, ⟨hd, hn0⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by rw [h, zero_dvd_iff] at hd; exact hd)
        exact ⟨⟨hd0, lt_of_le_of_ne (Nat.le_of_dvd hn.2 hd) hne⟩, hd, hc⟩
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hprop, hn.1] at h1
    omega
  have hU_eq : U = Um ∪ Um.image (fun u => Q * u) := by
    ext d
    simp only [U, Um, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcd⟩
      by_cases hpd : p ∣ d
      · right
        have hnd_nd : ¬ p ∣ n / d := fun h =>
          hp_pr.not_dvd_one (hcd.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hQ_dvd_d : Q ∣ d := by
          have hd0 : d ≠ 0 := fun h => hn0 (by rw [h, zero_dvd_iff] at hdn; exact hdn)
          have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.2 hdn) (Nat.pos_of_ne_zero hd0)).ne'
          have hfac : n.factorization p = d.factorization p := by
            conv_lhs => rw [← Nat.mul_div_cancel' hdn]
            rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnd_nd, add_zero]
          exact (hp_pr.pow_dvd_iff_le_factorization hd0).mpr (by omega)
        obtain ⟨u, rfl⟩ := hQ_dvd_d
        have hum : u ∣ m := (mul_dvd_mul_iff_left hQ_pos.ne').mp (hnm ▸ hdn)
        have hdiv_eq : Q * m / (Q * u) = m / u := Nat.mul_div_mul_left m u hQ_pos
        rw [hnm, hdiv_eq] at hcd
        exact ⟨u, ⟨⟨hum, hm0⟩, (Nat.coprime_mul_iff_left.mp hcd).2⟩, rfl⟩
      · left
        have hcopQd : Nat.Coprime Q d := (hp_pr.coprime_iff_not_dvd.mpr hpd).pow_left _
        have hdm : d ∣ m := hcopQd.symm.dvd_of_dvd_mul_left (hnm ▸ hdn)
        have hdiv_eq : n / d = Q * (m / d) := by rw [hnm, Nat.mul_div_assoc Q hdm]
        rw [hdiv_eq] at hcd
        exact ⟨⟨hdm, hm0⟩, (Nat.coprime_mul_iff_right.mp hcd).2⟩
    · rintro (⟨⟨hdm, _⟩, hcu⟩ | ⟨u, ⟨⟨hum, _⟩, hcu⟩, rfl⟩)
      · have hdn : d ∣ n := hdm.trans ⟨Q, by rw [hnm, mul_comm]⟩
        have hdiv_eq : n / d = Q * (m / d) := by rw [hnm, Nat.mul_div_assoc Q hdm]
        have hcop_dQ : Nat.Coprime d Q := (hcop.coprime_dvd_right hdm).symm
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_dQ.mul_right hcu⟩
      · have hdn : Q * u ∣ n := hnm ▸ mul_dvd_mul_left Q hum
        have hdiv_eq : n / (Q * u) = m / u := by rw [hnm, Nat.mul_div_mul_left m u hQ_pos]
        have hcop_Qm : Nat.Coprime Q (m / u) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hum)
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_Qm.mul_left hcu⟩
  have hdisj : Disjoint Um (Um.image (fun u => Q * u)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hdm, _⟩ := Finset.mem_filter.mp hd1
    have hdm' : d ∣ m := (Nat.mem_divisors.mp hdm).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd2
    have hp_ge1 : 1 ≤ n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hp_dvd_Q : p ∣ Q := dvd_pow_self p (by omega)
    have hp_dvd_m : p ∣ m := (hp_dvd_Q.trans (dvd_mul_right Q u)).trans hdm'
    exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_Q hp_dvd_m)
  have hsum_split : ∑ d ∈ U, d = (1 + Q) * ∑ u ∈ Um, u := by
    rw [hU_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hQ_pos h),
      ← Finset.mul_sum]
    ring
  exact ⟨∑ u ∈ Um, u, by rw [← hsum_U, hsum_split]⟩


end OMA.E1052R41H2

open OMA.E1052R41H2 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin he
  have hd := one_add_pow_dvd_two_mul hn hp
  rw [he, pow_one, add_comm] at hd
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.1 hp).2.2
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨q, hq, hqd, hqo⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hq2 : q ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.2 even_two) hqo
    have hco : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).2 hq2
    have hqn : q ∣ n := hco.dvd_of_dvd_mul_left (dvd_trans hqd hd)
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, hn0⟩
    have hle := hmin q hqmem hq2
    obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
    have h2 : q ∣ 2 * (k + 1) := by rw [show 2 * (k + 1) = p + 1 by omega]; exact hqd
    have hq' : q ∣ k + 1 := hco.dvd_of_dvd_mul_left h2
    have := Nat.le_of_dvd (by omega) hq'
    have := hpp.two_le
    omega
