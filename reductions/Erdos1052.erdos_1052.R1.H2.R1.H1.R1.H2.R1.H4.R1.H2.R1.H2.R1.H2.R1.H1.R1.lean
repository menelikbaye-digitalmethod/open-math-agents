import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @m-miyawaki-m
--
-- Write P for the simple primes q > 11 of n and L for the terminals (no r ∈ P divides 1+q).
-- * H1 (smooth successor): for a terminal q, 1+q ∣ σ*(n) = 2n, every odd prime factor r of 1+q
--   divides n; if r > 11 then r is simple (only 11 is repeated), so r ∈ P, impossible. Hence
--   1+q is {2,3,5,7,11}-smooth.
-- * H2 (small-prime uniqueness): 3, 5, 7 are odd primes ≠ 11, hence appear in n to exponent ≤ 1;
--   so at most one simple prime q has r ∣ 1+q for each r ∈ {3,5,7} (else r² ∣ 2n).
-- * H3 (remaining, narrower): only the simple primes q with 1+q = 2^i·11^j need a uniform bound.
--   This discards every terminal whose successor involves 3, 5 or 7 (at most three of them) and
--   leaves the pure {2,11} family q = 2^i·11^j - 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- The successor of a terminal is {2,3,5,7,11}-smooth.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    ∀ q ∈ P, (∀ r ∈ P, ¬r ∣ 1+q) →
      1 + q = 2 ^ padicValNat 2 (1+q) * 3 ^ padicValNat 3 (1+q) * 5 ^ padicValNat 5 (1+q) *
        7 ^ padicValNat 7 (1+q) * 11 ^ padicValNat 11 (1+q)

-- Each of 3, 5, 7 divides 1+q for at most one simple prime q > 11.
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    ∀ r ∈ ({3, 5, 7} : Finset ℕ), ∀ q ∈ P, ∀ s ∈ P, r ∣ 1+q → r ∣ 1+s → q = s

-- Remaining bound: only the simple primes q with 1+q = 2^i·11^j.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1+q) * 11 ^ padicValNat 11 (1+q)
    S.card ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro h1 h2 ⟨B, hB⟩
  refine ⟨B + 3, ?_⟩
  intro n hn hs h6 he ha h20 h28 h7 h13 hdiv P L
  have hS : (P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1+q) * 11 ^ padicValNat 11 (1+q)).card
      ≤ B := hB n hn hs h6 he ha h20 h28 h7 h13 hdiv
  have hT : ∀ r ∈ ({3, 5, 7} : Finset ℕ), (P.filter fun q => r ∣ 1+q).card ≤ 1 := by
    intro r hr
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haP, har⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbP, hbr⟩ := Finset.mem_filter.mp hb
    exact h2 n hn hs r hr a haP b hbP har hbr
  have sub : L ⊆ (P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1+q) * 11 ^ padicValNat 11 (1+q)) ∪
      (P.filter fun q => 3 ∣ 1+q) ∪ (P.filter fun q => 5 ∣ 1+q) ∪ (P.filter fun q => 7 ∣ 1+q) := by
    intro q hq
    obtain ⟨hqP, hterm⟩ := Finset.mem_filter.mp hq
    have e := h1 n hn hs q hqP hterm
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases d3 : 3 ∣ 1+q
    · exact Or.inl (Or.inl (Or.inr ⟨hqP, d3⟩))
    by_cases d5 : 5 ∣ 1+q
    · exact Or.inl (Or.inr ⟨hqP, d5⟩)
    by_cases d7 : 7 ∣ 1+q
    · exact Or.inr ⟨hqP, d7⟩
    refine Or.inl (Or.inl (Or.inl ⟨hqP, ?_⟩))
    rw [padicValNat.eq_zero_of_not_dvd d3, padicValNat.eq_zero_of_not_dvd d5,
      padicValNat.eq_zero_of_not_dvd d7] at e
    simpa using e
  have h3 := hT 3 (by simp)
  have h5 := hT 5 (by simp)
  have h7' := hT 7 (by simp)
  calc L.card ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ B + 3 := by omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
