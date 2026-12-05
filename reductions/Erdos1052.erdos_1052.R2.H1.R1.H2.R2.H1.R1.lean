import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2
import Mathlib

/-!
Small-prime elimination (`q = 3`) and single-supplier versus multi-supplier decomposition
for repeated odd prime divisors of shifted simple primes `p + 1` (`p in S`) in Erdos problem 1052,
establishing `2 <= n.factorization q` and `2 * q <= p + 1` unconditionally.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

theorem repeated_odd_prime_facts {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqf, hq2, hq1⟩ := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf
  have hne0 : n.factorization q ≠ 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hqf
  exact ⟨hqp, hq2, by omega⟩

theorem simple_supplier_ge_two_mul {n q p : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hq
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  have h2p1 : 2 ∣ p + 1 := by omega
  have hcop : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.dvd_prime hqp).mp h |>.resolve_left (by decide)).symm
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p1 hd)

theorem small_repeated_card_le_one (n : ℕ) :
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter (fun q => q < 5)).card ≤ 1 := by
  have hsub :
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter (fun q => q < 5) ⊆
        ({3} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqR, hq5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hqR
    have hqmod : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
    have := hqp.two_le
    exact Finset.mem_singleton.mpr (by omega)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Uniquely-supplied repeated odd primes `q >= 5` with `2 <= v_q(n)` and `2 * q <= p + 1`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)).card ≤ K1

/-- Multiply-supplied repeated odd primes `q >= 5` with `2 <= v_q(n)` and at least two suppliers in `S`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)).card ≤ K2

/-- Combines the `q = 3` singleton bound with single-supplier and multi-supplier bounds. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨1 + K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set D := R.filter (fun q => ∃ p ∈ S, q ∣ p + 1)
  set D0 := R.filter (fun q => q < 5)
  set D1 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  set D2 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  have hsub : D ⊆ D0 ∪ (D1 ∪ D2) := by
    intro q hq
    obtain ⟨hqR, p, hpS, hqdvd⟩ := Finset.mem_filter.mp hq
    by_cases hq5 : q < 5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, hq5⟩)
    · have hqge5 : 5 ≤ q := by omega
      obtain ⟨_, _, hqfac⟩ := repeated_odd_prime_facts hqR
      have h2q : 2 * q ≤ p + 1 := simple_supplier_ge_two_mul hqR hpS hqdvd
      have hpos : 1 ≤ (S.filter (fun p => q ∣ p + 1)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hqdvd⟩⟩
      by_cases hcard1 : (S.filter (fun p => q ∣ p + 1)).card = 1
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, hqge5, hqfac, hcard1, p, hpS, h2q, hqdvd⟩))
      · have hcard2 : 2 ≤ (S.filter (fun p => q ∣ p + 1)).card := by omega
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqR, hqge5, hqfac, hcard2, p, hpS, h2q, hqdvd⟩))
  have h0c : D0.card ≤ 1 := small_repeated_card_le_one n
  have h1c : D1.card ≤ K1 := hK1 n hn hS4
  have h2c : D2.card ≤ K2 := hK2 n hn hS4
  calc D.card
      ≤ (D0 ∪ (D1 ∪ D2)).card := Finset.card_le_card hsub
    _ ≤ D0.card + (D1 ∪ D2).card := Finset.card_union_le _ _
    _ ≤ D0.card + (D1.card + D2.card) := Nat.add_le_add_left (Finset.card_union_le D1 D2) _
    _ ≤ 1 + (K1 + K2) := add_le_add h0c (add_le_add h1c h2c)
    _ = 1 + K1 + K2 := by ring

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1
