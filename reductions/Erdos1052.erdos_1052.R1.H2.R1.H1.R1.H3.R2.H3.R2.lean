import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H3
-- Credit: @aribradshaw
-- The avoiding primes are split by their residue modulo 8. Each class forces a
-- different 2-adic valuation of q - 1, and the prime 2 contributes at most one.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R2

def H1 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 1 ∧ 3 ≤ padicValNat 2 (q - 1))).card ≤ A

def H2 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 3 ∧ padicValNat 2 (q - 1) = 1)).card ≤ A

def H3 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 5 ∧ padicValNat 2 (q - 1) = 2)).card ≤ A

def H4 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 7 ∧ padicValNat 2 (q - 1) = 1)).card ≤ A

lemma odd_prime_mod_eight {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
  have h2 : p % 2 = (p % 8) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)).symm
  have hone : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hodd
  omega

lemma v2_window {n k : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) (hnot : ¬ 2 ^ (k + 1) ∣ n) :
    padicValNat 2 n = k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : k ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn).mp hdvd
  have hlt : padicValNat 2 n < k + 1 := by
    by_contra hge
    exact hnot ((padicValNat_dvd_iff_le hn).mpr (by omega))
  omega

lemma v2_one_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 1) :
    3 ≤ padicValNat 2 (p - 1) := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have h8 : 2 ^ 3 ∣ p - 1 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hn).mp h8

lemma v2_three_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_five_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    padicValNat 2 (p - 1) = 2 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_seven_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 7) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma card_le_insert_unions {V A B C D : Finset ℕ} {a b c d : ℕ}
    (hcov : V ⊆ insert 2 (A ∪ (B ∪ (C ∪ D))))
    (ha : A.card ≤ a) (hb : B.card ≤ b) (hc : C.card ≤ c) (hd : D.card ≤ d) :
    V.card ≤ 1 + a + b + c + d := by
  have c1 := Finset.card_le_card hcov
  have c2 := Finset.card_insert_le (2 : ℕ) (A ∪ (B ∪ (C ∪ D)))
  have c3 := Finset.card_union_le A (B ∪ (C ∪ D))
  have c4 := Finset.card_union_le B (C ∪ D)
  have c5 := Finset.card_union_le C D
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4
  intro K p E hp
  obtain ⟨A1, hA1⟩ := h1 K p E hp
  obtain ⟨A2, hA2⟩ := h2 K p E hp
  obtain ⟨A3, hA3⟩ := h3 K p E hp
  obtain ⟨A4, hA4⟩ := h4 K p E hp
  refine ⟨1 + A1 + A2 + A3 + A4, ?_⟩
  intro n hn S hS hcard hbad hSK hpS hmin hpe
  have hb1 := hA1 n hn S hS hcard hbad hSK hpS hmin hpe
  have hb2 := hA2 n hn S hS hcard hbad hSK hpS hmin hpe
  have hb3 := hA3 n hn S hS hcard hbad hSK hpS hmin hpe
  have hb4 := hA4 n hn S hS hcard hbad hSK hpS hmin hpe
  have hcov :
      (n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q) ⊆
        insert 2 (
          (n.primeFactors \ S).filter (fun q =>
            ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 1 ∧ 3 ≤ padicValNat 2 (q - 1)) ∪
          ((n.primeFactors \ S).filter (fun q =>
            ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 3 ∧ padicValNat 2 (q - 1) = 1) ∪
          ((n.primeFactors \ S).filter (fun q =>
            ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 5 ∧ padicValNat 2 (q - 1) = 2) ∪
           (n.primeFactors \ S).filter (fun q =>
            ¬ p ∣ 1 + q ^ n.factorization q ∧ q % 8 = 7 ∧ padicValNat 2 (q - 1) = 1)))) := by
    intro q hq
    by_cases hq2 : q = 2
    · exact Finset.mem_insert.2 (Or.inl hq2)
    · have hqF : q ∈ n.primeFactors \ S := (Finset.mem_filter.mp hq).1
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqF).1
      have hnot : ¬ p ∣ 1 + q ^ n.factorization q := (Finset.mem_filter.mp hq).2
      rcases odd_prime_mod_eight hqP hq2 with h | h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hqF, hnot, h, v2_one_mod_eight hqP h⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hqF, hnot, h, v2_three_mod_eight hqP h⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hqF, hnot, h, v2_five_mod_eight hqP h⟩))))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hqF, hnot, h, v2_seven_mod_eight hqP h⟩))))
  exact card_le_insert_unions hcov hb1 hb2 hb3 hb4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R2
