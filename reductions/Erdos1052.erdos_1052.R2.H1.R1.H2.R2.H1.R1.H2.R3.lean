import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

/-!
# Elimination of q = 5, 4*q second-supplier separation, and core multiplicity split

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2` (uniform count bound on
multiply-supplied repeated odd primes `q >= 5`).

1. Eliminates `q = 5` unconditionally (`(R.filter (fun q => q = 5)).card <= 1`), upgrading `5 <= q`
   to `7 <= q`.
2. From `2 <= (S.filter (fun p => q | p + 1)).card`, extracts distinct `p1 < p2` in `S` both with
   `2 * q | p_i + 1`, proving unconditionally `2 * q <= p1 + 1` and `4 * q <= p2 + 1`.
3. Splits the repeated core valuation `2 <= n.factorization q` into exact squares (`v_q = 2`)
   versus higher powers (`3 <= v_q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

theorem repeated_five_card_le_one_h2 (R : Finset ℕ) :
    (R.filter (fun q => q = 5)).card ≤ 1 := by
  have hsub : R.filter (fun q => q = 5) ⊆ ({5} : Finset ℕ) := fun q hq =>
    Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
  exact (Finset.card_le_card hsub).trans (by simp)

theorem two_mul_dvd_supplier {n q p : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hq
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  have h2p1 : 2 ∣ p + 1 := by omega
  have hcop : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.dvd_prime hqp).mp h |>.resolve_left (by decide)).symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2p1 hd

theorem ordered_suppliers_four_mul {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hcard : 2 ≤ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => q ∣ p + 1)).card) :
    ∃ p₁ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      ∃ p₂ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hcard)
  obtain ⟨haS, had⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hbd⟩ := Finset.mem_filter.mp hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨u, hu⟩ := two_mul_dvd_supplier hq haS had
    obtain ⟨v, hv⟩ := two_mul_dvd_supplier hq hbS hbd
    have hu1 : 1 ≤ u := by nlinarith
    have huv : u < v := by nlinarith
    have hv2 : 2 ≤ v := by omega
    exact ⟨a, haS, b, hbS, hlt, by nlinarith, by nlinarith, had, hbd⟩
  · obtain ⟨u, hu⟩ := two_mul_dvd_supplier hq hbS hbd
    obtain ⟨v, hv⟩ := two_mul_dvd_supplier hq haS had
    have hu1 : 1 ≤ u := by nlinarith
    have huv : u < v := by nlinarith
    have hv2 : 2 ≤ v := by omega
    exact ⟨b, hbS, a, haS, hgt, by nlinarith, by nlinarith, hbd, had⟩

/-- Multiply-supplied repeated odd primes `q >= 7` with exact square multiplicity `v_q(n) = 2`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 7 ≤ q ∧ n.factorization q = 2 ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1)).card ≤ K1

/-- Multiply-supplied repeated odd primes `q >= 7` with higher multiplicity `3 <= v_q(n)`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 7 ≤ q ∧ 3 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1)).card ≤ K2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨1 + K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set D := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  set D0 := R.filter (fun q => q = 5)
  set D1 := R.filter (fun q => 7 ≤ q ∧ n.factorization q = 2 ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1)
  set D2 := R.filter (fun q => 7 ≤ q ∧ 3 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1)
  have hsub : D ⊆ D0 ∪ (D1 ∪ D2) := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard2, _⟩ := Finset.mem_filter.mp hq
    by_cases h5 : q = 5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, h5⟩)
    · obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hqR
      have hqmod : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
      have hq7 : 7 ≤ q := by omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hlt, h2q, h4q, hd₁, hd₂⟩ := ordered_suppliers_four_mul hqR hcard2
      by_cases h2 : n.factorization q = 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hqR, hq7, h2, hcard2, p₁, hp₁, p₂, hp₂, hlt, h2q, h4q, hd₁, hd₂⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hqR, hq7, by omega, hcard2, p₁, hp₁, p₂, hp₂, hlt, h2q, h4q, hd₁, hd₂⟩))
  have h0c : D0.card ≤ 1 := repeated_five_card_le_one_h2 R
  have h1c : D1.card ≤ K1 := hK1 n hn hS4
  have h2c : D2.card ≤ K2 := hK2 n hn hS4
  calc D.card
      ≤ (D0 ∪ (D1 ∪ D2)).card := Finset.card_le_card hsub
    _ ≤ D0.card + (D1 ∪ D2).card := Finset.card_union_le _ _
    _ ≤ D0.card + (D1.card + D2.card) := Nat.add_le_add_left (Finset.card_union_le D1 D2) _
    _ ≤ 1 + (K1 + K2) := add_le_add h0c (add_le_add h1c h2c)
    _ = 1 + K1 + K2 := by ring

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3
