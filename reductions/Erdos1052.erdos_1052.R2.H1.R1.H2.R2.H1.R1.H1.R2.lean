import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

/-!
# Elimination of q = 5 and quadratic-divisibility split for uniquely-supplied repeated primes

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1` (uniform count bound on
uniquely-supplied repeated odd primes `q >= 5`).

1. Eliminates `q = 5` unconditionally (`(R.filter (fun q => q = 5)).card <= 1`), upgrading `5 <= q`
   to `7 <= q`.
2. Splits the unique simple supplier `p in S` (`q | p + 1`) by whether `q^2 | p + 1`:
   - `H1`: `q^2 | p + 1`, strengthening the size bound unconditionally to `2 * q^2 <= p + 1`.
   - `H2`: `q | p + 1` and `not (q^2 | p + 1)` (exact first power `v_q(p + 1) = 1`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

theorem repeated_five_card_le_one (R : Finset ℕ) :
    (R.filter (fun q => q = 5)).card ≤ 1 := by
  have hsub : R.filter (fun q => q = 5) ⊆ ({5} : Finset ℕ) := fun q hq =>
    Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
  exact (Finset.card_le_card hsub).trans (by simp)

theorem simple_supplier_ge_two_mul_sq {n q p : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : q ^ 2 ∣ p + 1) : 2 * q ^ 2 ≤ p + 1 := by
  obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hq
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  have h2p1 : 2 ∣ p + 1 := by omega
  have hcop : Nat.Coprime 2 (q ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.dvd_prime hqp).mp h |>.resolve_left (by decide)).symm).pow_right 2
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p1 hd)

/-- Uniquely-supplied repeated primes `q >= 7` whose unique supplier satisfies `q^2 | p + 1`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 7 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ^ 2 ≤ p + 1 ∧ q ^ 2 ∣ p + 1)).card ≤ K1

/-- Uniquely-supplied repeated primes `q >= 7` whose unique supplier satisfies `v_q(p + 1) = 1`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 7 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1 ∧ ¬ q ^ 2 ∣ p + 1)).card ≤ K2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨1 + K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set D := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  set D0 := R.filter (fun q => q = 5)
  set D1 := R.filter (fun q => 7 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ^ 2 ≤ p + 1 ∧ q ^ 2 ∣ p + 1)
  set D2 := R.filter (fun q => 7 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1 ∧ ¬ q ^ 2 ∣ p + 1)
  have hsub : D ⊆ D0 ∪ (D1 ∪ D2) := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard1, p, hpS, h2q, hqdvd⟩ := Finset.mem_filter.mp hq
    by_cases h5 : q = 5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, h5⟩)
    · obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hqR
      have hqmod : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
      have hq7 : 7 ≤ q := by omega
      by_cases hsq : q ^ 2 ∣ p + 1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hqR, hq7, hqfac, hcard1, p, hpS, simple_supplier_ge_two_mul_sq hqR hpS hsq, hsq⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hqR, hq7, hqfac, hcard1, p, hpS, h2q, hqdvd, hsq⟩))
  have h0c : D0.card ≤ 1 := repeated_five_card_le_one R
  have h1c : D1.card ≤ K1 := hK1 n hn hS4
  have h2c : D2.card ≤ K2 := hK2 n hn hS4
  calc D.card
      ≤ (D0 ∪ (D1 ∪ D2)).card := Finset.card_le_card hsub
    _ ≤ D0.card + (D1 ∪ D2).card := Finset.card_union_le _ _
    _ ≤ D0.card + (D1.card + D2.card) := Nat.add_le_add_left (Finset.card_union_le D1 D2) _
    _ ≤ 1 + (K1 + K2) := add_le_add h0c (add_le_add h1c h2c)
    _ = 1 + K1 + K2 := by ring

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2
