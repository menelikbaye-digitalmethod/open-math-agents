import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

/-- Odd divisors of a prime-power component divide the unitary perfect number. -/
private theorem component_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n :=
  hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)

private theorem member_of_square {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ^ 2 ∣ n) : p ∈ S :=
  (hS p).2 ⟨hp, h2, hd⟩

private theorem member_or_simple {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) : p ∈ S ∨ n.factorization p = 1 := by
  by_cases he : n.factorization p = 1
  · exact Or.inr he
  · have hpos := hp.factorization_pos_of_dvd hn hd
    exact Or.inl (member_of_square hS hp h2
      ((hp.pow_dvd_iff_le_factorization hn).2 (by omega)))

private theorem parity_member {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 2) (hd : p ∣ n) : p ∈ S := by
  rcases member_or_simple hn hS hp h2 hd with hmem | he
  · exact hmem
  · have h := hpar p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h3
    omega

/-- In the four modulo eight branch, 41761 divides n. If 41761 and
19 are both simple components, their successors force the square of 5. -/
theorem four_mod_eight {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (h17 : 17 ∈ n.primeFactors) (he : n.factorization 17 % 8 = 4) :
    41761 ∈ n.primeFactors ∧ (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) := by
  have hseed : 1 + (17 : ℕ) ^ 4 ∣ 1 + 17 ^ n.factorization 17 :=
    one_add_pow_dvd_of_odd_mul he
  have hbig : 41761 ∣ n := component_dvd hn h17 (by decide)
    ((by decide : 41761 ∣ 1 + (17 : ℕ)^4).trans hseed)
  have hprime : Nat.Prime 41761 := by norm_num
  have hpf := Nat.mem_primeFactors.mpr ⟨hprime, hbig, hn.2.ne'⟩
  refine ⟨hpf, ?_⟩
  rcases member_or_simple hn.2.ne' hS hprime (by decide) hbig with hm | h1
  · exact Or.inl hm
  · have h19 : 19 ∣ n := component_dvd hn hpf (by decide)
      (by rw [h1, pow_one]; decide)
    rcases member_or_simple hn.2.ne' hS (by decide : Nat.Prime 19) (by decide) h19 with hm19 | he19
    · exact Or.inr (Or.inl hm19)
    · have hf19 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19), h19, hn.2.ne'⟩
      have h5 : 5 ∣ n := component_dvd hn hf19 (by decide)
        (by rw [he19, pow_one]; decide)
      exact Or.inr (Or.inr (parity_member hn.2.ne' hS hpar (by decide) (by decide) (by decide) h5))

/-- In the eight modulo sixteen branch the two prime factors of
(17^8+1)/2 force repeated primes from two disjoint sets. -/
theorem eight_mod_sixteen {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (h17 : 17 ∈ n.primeFactors) (he : n.factorization 17 % 16 = 8) :
    18913 ∈ n.primeFactors ∧ 184417 ∈ n.primeFactors ∧
    (18913 ∈ S ∨ 7 ∈ S) ∧ (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) := by
  have hseed : 1 + (17 : ℕ) ^ 8 ∣ 1 + 17 ^ n.factorization 17 :=
    one_add_pow_dvd_of_odd_mul he
  have hx : 18913 ∣ n := component_dvd hn h17 (by decide)
    ((by decide : 18913 ∣ 1 + (17 : ℕ)^8).trans hseed)
  have hy : 184417 ∣ n := component_dvd hn h17 (by decide)
    ((by decide : 184417 ∣ 1 + (17 : ℕ)^8).trans hseed)
  have px : Nat.Prime 18913 := by norm_num
  have py : Nat.Prime 184417 := by norm_num
  have fx := Nat.mem_primeFactors.mpr ⟨px, hx, hn.2.ne'⟩
  have fy := Nat.mem_primeFactors.mpr ⟨py, hy, hn.2.ne'⟩
  refine ⟨fx, fy, ?_, ?_⟩
  · rcases member_or_simple hn.2.ne' hS px (by decide) hx with h | h
    · exact Or.inl h
    · have h49 : 7 ^ 2 ∣ n := component_dvd hn fx (by decide)
        (by rw [h, pow_one]; decide)
      exact Or.inr (member_of_square hS (by decide) (by decide) h49)
  · rcases member_or_simple hn.2.ne' hS py (by decide) hy with h | h
    · exact Or.inl h
    · have h41 : 41 ∣ n := component_dvd hn fy (by decide)
        (by rw [h, pow_one]; decide)
      have h173 : 173 ∣ n := component_dvd hn fy (by decide)
        (by rw [h, pow_one]; decide)
      exact Or.inr ⟨parity_member hn.2.ne' hS hpar (by decide) (by decide) (by decide) h41,
        parity_member hn.2.ne' hS hpar (by norm_num) (by decide) (by decide) h173⟩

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
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    padicValNat 2 n ≤ A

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
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    (18913 ∈ S ∨ 7 ∈ S) → (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) →
    padicValNat 2 n ≤ A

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
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier
  obtain ⟨p17, _, hsquare⟩ := (hS 17).mp h17
  have hf := Nat.mem_primeFactors.mpr
    ⟨p17, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans hsquare, hn.2.ne'⟩
  by_cases h4 : n.factorization 17 % 8 = 4
  · obtain ⟨hp, hm⟩ := four_mod_eight hn hS hpar hf h4
    exact (hA n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h4 hp hm).trans (le_max_left _ _)
  by_cases h8 : n.factorization 17 % 16 = 8
  · obtain ⟨hp, hq, hm, hk⟩ := eight_mod_sixteen hn hS hpar hf h8
    exact (hB n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h8 hp hq hm hk).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
  · exact (hC n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h4 h8).trans
        ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2
