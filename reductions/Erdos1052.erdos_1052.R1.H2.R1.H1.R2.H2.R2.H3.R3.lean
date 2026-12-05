import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H3.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H3` combining prime-propagation closure (`H1`), the multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` on `2^a + 1` (`H2`), and the `P`/`S` cardinality bound `(n.primeFactors.erase 2).card <= padicValNat 2 n + 1` with repeated-prime cross-divisibility (`H3`), while identifying the
repeated odd-prime set `S` with the non-unitary-exponent filter and performing direct cutoff
or cardinality-to-valuation reduction in `main`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2_H3_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ q - 1 ∧
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)))

def H4 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∀ K z : ℕ, ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ q - 1 ∧
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card = (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + S.card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  intro hmod3 hcnt3 K z
  obtain ⟨A, hA⟩ := h4 hmod3 hcnt3 K z
  refine ⟨max 4 A, fun n hn hnsq S hS hns hSK hzS => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 4
  · exact hcut.trans (le_max_left 4 A)
  · have hge : 5 ≤ padicValNat 2 n := by omega
    have hQeqS : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = S := by
      ext p
      rw [Finset.mem_filter, hS]
      have hn0 : n ≠ 0 := hn.2.ne'
      constructor
      · rintro ⟨hpm, hp2, hpne1⟩
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
        have hpos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
        exact ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
      · rintro ⟨hpp, hp2, hp2n⟩
        have hge2 : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn0).mp hp2n
        exact ⟨Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p two_ne_zero).trans hp2n, hn0⟩, hp2, by omega⟩
    obtain ⟨_, hclP, _⟩ := h1 n hn
    obtain ⟨_, hqex, hord⟩ := h2 n hn
    obtain ⟨hcard_eq, hcard_le, _, hScross⟩ := h3 n hn hnsq
    rw [hQeqS] at hcard_eq hScross
    exact (hA n hn hnsq S hS hns hSK hzS hge hclP hqex hord hcard_eq hcard_le hScross).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2_H3_R3
