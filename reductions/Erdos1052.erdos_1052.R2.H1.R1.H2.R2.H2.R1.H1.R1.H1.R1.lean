import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Split external-supplier repeated odd primes in Erdos problem 1052 into binary-supplied
and repeated-power-supplied branches while factoring out the sharp 2-adic valuation
lower bound 7 <= n.factorization 2 and proving the 2-adic budget and q-adic valuation
inequalities unconditionally.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-- Sharp 2-adic lower bound when at least four simple odd primes and a repeated odd prime >= 5 occur. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → (∃ q ∈ R, 5 ≤ q) → 7 ≤ n.factorization 2

/-- Binary-supplied external prime bound with 2-adic budget and q-adic valuation bound. -/
def H2 : Prop :=
  ∃ Qbin : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 7 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      q ∣ 2 ^ (n.factorization 2) + 1 →
      (2 ^ (n.factorization 2) + 1).factorization q +
        ∑ p ∈ S, (p + 1).factorization q ≤ n.factorization q →
      q ≤ Qbin

/-- Repeated-power-supplied external prime bound with distinctness, cardinality, and valuation bounds. -/
def H3 : Prop :=
  ∃ Qrep : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 2 ≤ R.card → 7 ≤ n.factorization 2 →
    S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      (∃ r ∈ R, r ≠ q ∧ 2 ≤ n.factorization r ∧ 2 * q ∣ 1 + r ^ (n.factorization r) ∧
        (1 + r ^ (n.factorization r)).factorization q +
          ∑ p ∈ S, (p + 1).factorization q ≤ n.factorization q) →
      q ≤ Qrep

theorem two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    S.card + R.card ≤ n.factorization 2 + 1 := by
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
    exact hsum_udiv
  have hfac_2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hn_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hfac_prod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization 2 =
      ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 := by
    rw [Nat.factorization_prod (fun x _ => by positivity), Finsupp.finsetSum_apply]
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact (Finset.mem_filter.mp hxR).2.2 (Finset.mem_filter.mp hxS).2.2
  have hsub : S ∪ R ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxR
    · exact (Finset.mem_filter.mp hxS).1
    · exact (Finset.mem_filter.mp hxR).1
  have hge1 : ∀ x ∈ S ∪ R, 1 ≤ (1 + x ^ n.factorization x).factorization 2 := by
    intro x hx
    have hx_pf : x ∈ n.primeFactors := hsub hx
    have hx2 : x ≠ 2 := by
      rcases Finset.mem_union.mp hx with hxS | hxR
      · exact (Finset.mem_filter.mp hxS).2.1
      · exact (Finset.mem_filter.mp hxR).2.1
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx_pf
    have hx_odd : Odd x := hxp.odd_of_ne_two hx2
    have hpow_odd : Odd (x ^ n.factorization x) := hx_odd.pow
    have h2dvd : 2 ∣ 1 + x ^ n.factorization x := by
      rcases hpow_odd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp h2dvd
  calc
    S.card + R.card = (S ∪ R).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ∑ _x ∈ S ∪ R, 1 := by simp
    _ ≤ ∑ x ∈ S ∪ R, (1 + x ^ n.factorization x).factorization 2 :=
      Finset.sum_le_sum hge1
    _ ≤ ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 :=
      Finset.sum_le_sum_of_subset hsub
    _ = n.factorization 2 + 1 := by rw [← hfac_prod, hprod, hfac_2n]

theorem external_plus_S_val_le {n q x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hx_pf : x ∈ n.primeFactors)
    (hx_notS : x ∉ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    (1 + x ^ n.factorization x).factorization q +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (p + 1).factorization q ≤ n.factorization q := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ y ∈ n.primeFactors, (1 + y ^ n.factorization y) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
    exact hsum_udiv
  have hfac_2n : (2 * n).factorization q = n.factorization q := by
    rw [Nat.factorization_mul (by decide) hn_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h =>
        hq2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one)), zero_add]
  have hfac_prod : (∏ y ∈ n.primeFactors, (1 + y ^ n.factorization y)).factorization q =
      ∑ y ∈ n.primeFactors, (1 + y ^ n.factorization y).factorization q := by
    rw [Nat.factorization_prod (fun y _ => by positivity), Finsupp.finsetSum_apply]
  have hsub : insert x S ⊆ n.primeFactors := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact hx_pf
    · exact (Finset.mem_filter.mp hyS).1
  have hS_congr : ∑ p ∈ S, (p + 1).factorization q =
      ∑ p ∈ S, (1 + p ^ n.factorization p).factorization q := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpfac : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
    rw [hpfac, pow_one, add_comm 1 p]
  have hx_notS' : x ∉ S := hx_notS
  calc
    (1 + x ^ n.factorization x).factorization q + ∑ p ∈ S, (p + 1).factorization q
        = (1 + x ^ n.factorization x).factorization q +
            ∑ p ∈ S, (1 + p ^ n.factorization p).factorization q := by rw [hS_congr]
    _ = ∑ y ∈ insert x S, (1 + y ^ n.factorization y).factorization q :=
          (Finset.sum_insert (f := fun y => (1 + y ^ n.factorization y).factorization q) hx_notS').symm
    _ ≤ ∑ y ∈ n.primeFactors, (1 + y ^ n.factorization y).factorization q :=
          Finset.sum_le_sum_of_subset hsub
    _ = n.factorization q := by rw [← hfac_prod, hprod, hfac_2n]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  rintro hV2 ⟨Qbin, hBin⟩ ⟨Qrep, hRep⟩
  refine ⟨max Qbin Qrep, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hq5 hqfac hpS hext
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have h7 : 7 ≤ n.factorization 2 := hV2 n hn hS4 ⟨q, hqR, hq5⟩
  have hbud : S.card + R.card ≤ n.factorization 2 + 1 := two_adic_budget hn
  obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  obtain ⟨hn_pos, _⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rcases hext with hq_bin | ⟨r, hrR, hq_r⟩
  · have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn_pos.ne'⟩
    have h2notS : 2 ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hval := external_plus_S_val_le hn hqp hq2 h2pf h2notS
    rw [add_comm 1 (2 ^ n.factorization 2)] at hval
    exact (hBin n hn hS4 h7 hbud q hqR hq5 hqfac hpS hq_bin hval).trans (le_max_left _ _)
  · obtain ⟨hr_pf, hr2, hr1⟩ := Finset.mem_filter.mp hrR
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
    have hrfac_ne0 : n.factorization r ≠ 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hr_pf
    have hrfac2 : 2 ≤ n.factorization r := by omega
    have hr_ne_q : r ≠ q := by
      intro hrq
      rw [hrq] at hq_r
      have hqdvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
      have hq1 : q ∣ 1 := (Nat.dvd_add_left hqdvd_pow).mp hq_r
      exact hqp.not_dvd_one hq1
    have hR2 : 2 ≤ R.card := by
      have hpair : ({r, q} : Finset ℕ) ⊆ R := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc
        2 = ({r, q} : Finset ℕ).card := (Finset.card_pair hr_ne_q).symm
        _ ≤ R.card := Finset.card_le_card hpair
    have h2_dvd_r : 2 ∣ 1 + r ^ n.factorization r := by
      have hpow_odd : Odd (r ^ n.factorization r) := (hrp.odd_of_ne_two hr2).pow
      rcases hpow_odd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 (((Nat.dvd_prime hqp).mp h).resolve_left (by decide)).symm
    have h2q_r : 2 * q ∣ 1 + r ^ n.factorization r := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_r hq_r
    have hr_notS : r ∉ S := fun h => hr1 (Finset.mem_filter.mp h).2.2
    have hval := external_plus_S_val_le hn hqp hq2 hr_pf hr_notS
    exact (hRep n hn hS4 hR2 h7 hbud q hqR hq5 hqfac hpS
      ⟨r, hrR, hr_ne_q, hrfac2, h2q_r, hval⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
