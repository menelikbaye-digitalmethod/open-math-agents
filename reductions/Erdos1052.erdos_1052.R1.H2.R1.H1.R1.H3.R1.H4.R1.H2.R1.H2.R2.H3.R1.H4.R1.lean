import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1

/-! Repeated odd prime factors on the exact 64-mod-128 and 128-mod-256 exponent branches.
The seed divisors and the simple-769 chain were pointed out by @perturbedmuffin
in LeftToSolve desk note #349186. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private theorem component_factor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have hc := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  exact Nat.mem_primeFactors.mpr ⟨hq, hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd), hn.2.ne'⟩

private theorem exponent_one {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hq : q ∈ n.primeFactors)
    (h2 : q ≠ 2) (hout : q ∉ S) : n.factorization q = 1 := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q := fun h =>
    hout ((hS q).2 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).2 h⟩)
  omega

/-- Every simple odd factor is 1 mod 3, so an odd factor equal to 2 mod 3 repeats. -/
private theorem repeated {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hq : q ∈ n.primeFactors) (h2 : q ≠ 2) (h3 : q % 3 = 2) : q ∈ S := by
  by_contra hout
  have := hsimple q hq h2 (exponent_one hn hS hq h2 hout)
  omega

/-- The exact 64-mod-128 branch with its forced cardinality and successor constraints. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 0 →
    n.factorization 17 % 128 = 64 → 138497 ∈ S →
    (∃ w ∈ S, w ∣ (1 + 17 ^ 64) / (2 * 769 * 138497) ∧ w % 3 = 2) →
    4 ≤ S.card → (769 ∉ S → 5 ∈ S ∧ 11 ∈ S ∧ 5 ≤ S.card) →
    padicValNat 2 n ≤ A

/-- The exact 128-mod-256 branch forces a repeated prime along a chain of three successors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 128 = 0 →
    n.factorization 17 % 256 = 128 → 3329 ∈ S →
    (∃ w ∈ S, w ∣ (1 + 17 ^ 128) / (2 * 3329 * 544513) ∧ w % 3 = 2) →
    (544513 ∈ S ∨ 272257 ∈ S ∨ 19447 ∈ S) → 4 ≤ S.card →
    padicValNat 2 n ≤ A

/-- The remaining exponents divisible by 256. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 256 = 0 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64
  by_cases he : n.factorization 17 % 128 = 64
  · obtain ⟨hp17, _, hsq17⟩ := (hS 17).mp h17
    have hf17 := Nat.mem_primeFactors.mpr
      ⟨hp17, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans hsq17, hn.2.ne'⟩
    have hd : 1 + (17 : ℕ) ^ 64 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul he
    let cofactor : ℕ := (1 + 17 ^ 64) / (2 * 769 * 138497)
    obtain ⟨w, hpw, hwd, hw3⟩ := exists_prime_mod3 cofactor (by decide)
    have hcop : cofactor ∣ 1 + (17 : ℕ) ^ 64 := by decide
    have hexcl (k : ℕ) (hk : ¬ k ∣ cofactor) : w ≠ k := fun h => hk (h ▸ hwd)
    have hw2 : w ≠ 2 := hexcl 2 (by decide)
    have hw17 : w ≠ 17 := hexcl 17 (by decide)
    have hw769 : w ≠ 769 := hexcl 769 (by decide)
    have hwP : w ≠ 138497 := hexcl 138497 (by decide)
    have hw5 : w ≠ 5 := hexcl 5 (by decide)
    have hw11 : w ≠ 11 := hexcl 11 (by decide)
    have hw := repeated hn.2.ne' hS hsimple
      (component_factor hn hf17 hpw hw2 (hwd.trans (hcop.trans hd))) hw2 hw3
    have hfP : 138497 ∈ n.primeFactors := component_factor hn hf17 (by norm_num) (by decide)
      ((by decide : 138497 ∣ 1 + (17 : ℕ) ^ 64).trans hd)
    have hP := repeated hn.2.ne' hS hsimple hfP (by decide) (by decide)
    have hf769 : 769 ∈ n.primeFactors := component_factor hn hf17 (by norm_num) (by decide)
      ((by decide : 769 ∣ 1 + (17 : ℕ) ^ 64).trans hd)
    have hchain (hout : 769 ∉ S) : 5 ∈ S ∧ 11 ∈ S ∧ 5 ≤ S.card := by
      have h1 := exponent_one hn.2.ne' hS hf769 (by decide) hout
      have hcomp : 1 + 769 ^ n.factorization 769 = 770 := by rw [h1]; decide
      have hnext (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (h3 : q % 3 = 2) (hq : q ∣ 770) : q ∈ S :=
        repeated hn.2.ne' hS hsimple (component_factor hn hf769 hp h2 (hcomp ▸ hq)) h2 h3
      have h5 := hnext 5 (by decide) (by decide) (by decide) (by decide)
      have h11 := hnext 11 (by decide) (by decide) (by decide) (by decide)
      have hsub : insert w ({17, 138497, 5, 11} : Finset ℕ) ⊆ S := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hfresh : w ∉ ({17, 138497, 5, 11} : Finset ℕ) := by simp [hw17, hwP, hw5, hw11]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hfresh, show ({17, 138497, 5, 11} : Finset ℕ).card = 4 by decide] at hc
      exact ⟨h5, h11, hc⟩
    have hfour : 4 ≤ S.card := by
      by_cases h769 : 769 ∈ S
      · have hsub : insert w ({17, 138497, 769} : Finset ℕ) ⊆ S := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> assumption
        have hfresh : w ∉ ({17, 138497, 769} : Finset ℕ) := by simp [hw17, hwP, hw769]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hfresh, show ({17, 138497, 769} : Finset ℕ).card = 3 by decide] at hc
        exact hc
      · exact (by decide : 4 ≤ 5).trans (hchain h769).2.2
    have hbound := hA n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64 he hP
      ⟨w, hw, hwd, hw3⟩ hfour hchain
    omega
  · have h128 : n.factorization 17 % 128 = 0 := by omega
    by_cases he' : n.factorization 17 % 256 = 128
    · obtain ⟨hp17, _, hsq17⟩ := (hS 17).mp h17
      have hf17 := Nat.mem_primeFactors.mpr
        ⟨hp17, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans hsq17, hn.2.ne'⟩
      have hd : 1 + (17 : ℕ) ^ 128 ∣ 1 + 17 ^ n.factorization 17 :=
        one_add_pow_dvd_of_odd_mul he'
      let cofactor : ℕ := (1 + 17 ^ 128) / (2 * 3329 * 544513)
      obtain ⟨w, hpw, hwd, hw3⟩ := exists_prime_mod3 cofactor (by decide)
      have hcop : cofactor ∣ 1 + (17 : ℕ) ^ 128 := by decide
      have hexcl (k : ℕ) (hk : ¬ k ∣ cofactor) : w ≠ k := fun h => hk (h ▸ hwd)
      have hw2 : w ≠ 2 := hexcl 2 (by decide)
      have hw17 : w ≠ 17 := hexcl 17 (by decide)
      have hwP : w ≠ 3329 := hexcl 3329 (by decide)
      have hw := repeated hn.2.ne' hS hsimple
        (component_factor hn hf17 hpw hw2 (hwd.trans (hcop.trans hd))) hw2 hw3
      have hfP : 3329 ∈ n.primeFactors := component_factor hn hf17 (by norm_num) (by decide)
        ((by decide : 3329 ∣ 1 + (17 : ℕ) ^ 128).trans hd)
      have hP := repeated hn.2.ne' hS hsimple hfP (by decide) (by decide)
      have hf0 : 544513 ∈ n.primeFactors := component_factor hn hf17 (by norm_num) (by decide)
        ((by decide : 544513 ∣ 1 + (17 : ℕ) ^ 128).trans hd)
      have chain : 544513 ∈ S ∨ 272257 ∈ S ∨ 19447 ∈ S := by
        by_contra! hall
        obtain ⟨h0, h1, h2⟩ := hall
        have e0 := exponent_one hn.2.ne' hS hf0 (by decide) h0
        have hf1 : 272257 ∈ n.primeFactors := component_factor hn hf0 (by norm_num) (by decide)
          (by rw [e0]; decide)
        have e1 := exponent_one hn.2.ne' hS hf1 (by decide) h1
        have hf2 : 19447 ∈ n.primeFactors := component_factor hn hf1 (by norm_num) (by decide)
          (by rw [e1]; decide)
        have e2 := exponent_one hn.2.ne' hS hf2 (by decide) h2
        have hpos := hp17.factorization_pos_of_dvd (by decide : (19448 : ℕ) ≠ 0)
          (by decide : 17 ∣ 19448)
        have hlt : ¬ 2 ≤ (19448 : ℕ).factorization 17 := fun hh =>
          (by decide : ¬ 17 ^ 2 ∣ (19448 : ℕ)) ((hp17.pow_dvd_iff_le_factorization (by decide)).2 hh)
        have hone : (19448 : ℕ).factorization 17 = 1 := by omega
        apply hnosimple
        refine ⟨19447, hf2, by decide, by decide, e2, ?_⟩
        rw [e2]
        change Odd ((19448 : ℕ).factorization 17)
        rw [hone]
        decide
      have hfour : 4 ≤ S.card := by
        obtain ⟨q, hqS, hq⟩ : ∃ q ∈ S, q = 544513 ∨ q = 272257 ∨ q = 19447 := by
          rcases chain with h | h | h
          · exact ⟨544513, h, Or.inl rfl⟩
          · exact ⟨272257, h, Or.inr (Or.inl rfl)⟩
          · exact ⟨19447, h, Or.inr (Or.inr rfl)⟩
        have hclasses : q % 3 = 1 ∧ q ≠ 17 ∧ q ≠ 3329 := by rcases hq with rfl | rfl | rfl <;> decide
        have hqw : q ≠ w := by omega
        have hsub : insert q (insert w ({17, 3329} : Finset ℕ)) ⊆ S := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> assumption
        have hfresh : w ∉ ({17, 3329} : Finset ℕ) := by simp [hw17, hwP]
        have hnew : q ∉ insert w ({17, 3329} : Finset ℕ) := by
          simp [hqw, hclasses.2.1, hclasses.2.2]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem hfresh,
          show ({17, 3329} : Finset ℕ).card = 2 by decide] at hc
        exact hc
      have hbound := hB n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
        hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h128 he' hP
        ⟨w, hw, hwd, hw3⟩ chain hfour
      omega
    · have h256 : n.factorization 17 % 256 = 0 := by omega
      have hbound := hC n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
        hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h256
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1
