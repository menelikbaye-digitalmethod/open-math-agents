import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# External-Supplier versus Quadratic-Divisibility Decomposition (`R1`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1`

Splits uniquely supplied repeated odd primes `q >= 5` dividing `p + 1` (`p in S`) according to
whether `q` also divides an external unitary factor `2 ^ v_2(n) + 1` or `1 + r ^ v_r(n)` (`r in R`).
When no external unitary factor is divisible by `q`, uniqueness of `p in S` forces
`2 * q ^ (n.factorization q) ∣ p + 1` and `2 * q ^ 2 <= p + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-- External-supplier branch (`H1`): `q` divides `2 ^ (n.factorization 2) + 1` or `1 + r ^ (n.factorization r)` for some `r in R`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      (∃ p ∈ S, 2 * q ∣ p + 1) ∧
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))).card ≤ K1

/-- Pure single-simple-supplier branch (`H2`): `q` has no external supplier, forcing `2 * q ^ (n.factorization q) ∣ p + 1` and `2 * q ^ 2 <= p + 1`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)).card ≤ K2

/-- Combines the external-supplier bound and the pure single-supplier quadratic divisibility bound. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  set T1 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    (∃ p ∈ S, 2 * q ∣ p + 1) ∧
    (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))
  set T2 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)
  have hsub : T ⊆ T1 ∪ T2 := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard1, p, hpS, _, hq_dvd_p1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    obtain ⟨hp_pf, hp2, hpfac⟩ := Finset.mem_filter.mp hpS
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have h2_dvd_p1 : 2 ∣ p + 1 := by
      have hp_odd := hpp.eq_two_or_odd.resolve_left hp2
      omega
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 (((Nat.dvd_prime hqp).mp h).resolve_left (by decide)).symm
    have h2q_dvd_p1 : 2 * q ∣ p + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_dvd_p1
    by_cases hext : q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard1, ⟨p, hpS, h2q_dvd_p1⟩, hext⟩)
    · refine Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard1, p, hpS, ?_⟩)
      have hne2 : ¬ q ∣ 2 ^ (n.factorization 2) + 1 := fun h => hext (Or.inl h)
      have hneR : ∀ r ∈ R, ¬ q ∣ 1 + r ^ (n.factorization r) := fun r hr h => hext (Or.inr ⟨r, hr, h⟩)
      obtain ⟨hn_pos, _⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      have hprod_udiv : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
        exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
      have hqpow_dvd_n : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      have hqpow_dvd_prod : q ^ n.factorization q ∣
          ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) := by
        rw [hprod_udiv]
        exact dvd_mul_of_dvd_right hqpow_dvd_n 2
      have hsplit : (1 + p ^ n.factorization p) *
          (∏ x ∈ n.primeFactors.erase p, (1 + x ^ n.factorization x)) =
          ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
        Finset.mul_prod_erase n.primeFactors (fun x => 1 + x ^ n.factorization x) hp_pf
      rw [← hsplit, hpfac, pow_one, add_comm 1 p] at hqpow_dvd_prod
      have hnot_rest : ¬ q ∣ ∏ x ∈ n.primeFactors.erase p, (1 + x ^ n.factorization x) := by
        intro hd
        obtain ⟨x, hx, hqx⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hd
        obtain ⟨hx_ne, hx_pf⟩ := Finset.mem_erase.mp hx
        by_cases hx2 : x = 2
        · subst hx2
          rw [add_comm 1 (2 ^ n.factorization 2)] at hqx
          exact hne2 hqx
        · by_cases hxfac : n.factorization x = 1
          · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx_pf, hx2, hxfac⟩
            rw [hxfac, pow_one, add_comm 1 x] at hqx
            have hx_eq : x = p := Finset.card_le_one.mp (le_of_eq hcard1)
              x (Finset.mem_filter.mpr ⟨hxS, hqx⟩)
              p (Finset.mem_filter.mpr ⟨hpS, hq_dvd_p1⟩)
            exact hx_ne hx_eq
          · have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx_pf, hx2, hxfac⟩
            exact hneR x hxR hqx
      have hcop_rest : Nat.Coprime (q ^ n.factorization q)
          (∏ x ∈ n.primeFactors.erase p, (1 + x ^ n.factorization x)) :=
        (hqp.coprime_iff_not_dvd.mpr hnot_rest).pow_left _
      have hqpow_dvd_p1 : q ^ n.factorization q ∣ p + 1 :=
        hcop_rest.dvd_of_dvd_mul_right hqpow_dvd_prod
      have hcop2qpow : Nat.Coprime 2 (q ^ n.factorization q) := hcop2q.pow_right _
      have h2qpow_dvd_p1 : 2 * q ^ n.factorization q ∣ p + 1 :=
        hcop2qpow.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hqpow_dvd_p1
      have hle_p1 : 2 * q ^ n.factorization q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2qpow_dvd_p1
      have hpow_le : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos hqfac
      exact ⟨h2qpow_dvd_p1, by nlinarith⟩
  have h1c : T1.card ≤ K1 := hK1 n hn hS4
  have h2c : T2.card ≤ K2 := hK2 n hn hS4
  calc T.card
      ≤ (T1 ∪ T2).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    _ ≤ K1 + K2 := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1
