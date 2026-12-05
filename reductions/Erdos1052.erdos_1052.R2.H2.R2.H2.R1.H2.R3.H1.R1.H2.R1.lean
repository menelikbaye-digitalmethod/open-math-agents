import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1.R1.H2
-- Credit: @survexman
-- Splits the seed-rooted merger by a mod 4 and proves the residue of the seed prime w | 2^a+1
-- in each class (a odd: -2 is a square mod w, so w = 1 or 3 mod 8; a = 2 mod 4: -1 is a square,
-- so w = 1 mod 4; 4 | a: 2^(a/4) has order 8, so w = 1 mod 8), together with the exact shape of
-- the link 1 + w = 2^j * q * t. For 4 | a the cofactor t is 3 mod 4, so the link is never linear.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        ordCompl[2] (1 + q) = p * r → q % 4 = 3 → (∃ k : ℕ, 2 ≤ k ∧ 1 + q = 2 ^ k * (p * r)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        a % 2 = 1 →
        (∃ w ∈ S, w ≠ q ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ w ∣ 2 ^ a + 1 ∧
          ((w % 8 = 1 ∧ ∃ t : ℕ, t % 4 = 3 ∧ 1 + w = 2 * q * t) ∨
            (w % 8 = 3 ∧ ∃ t : ℕ, Odd t ∧ 1 + w = 4 * q * t))) →
        min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        ordCompl[2] (1 + q) = p * r → q % 4 = 3 → (∃ k : ℕ, 2 ≤ k ∧ 1 + q = 2 ^ k * (p * r)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        a % 4 = 2 →
        (∃ w ∈ S, w ≠ q ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ w ∣ 2 ^ a + 1 ∧
          (w % 8 = 5 ∨ w % 8 = 1) ∧ ∃ t : ℕ, Odd t ∧ 1 + w = 2 * q * t) →
        min p r ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        ordCompl[2] (1 + q) = p * r → q % 4 = 3 → (∃ k : ℕ, 2 ≤ k ∧ 1 + q = 2 ^ k * (p * r)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        a % 4 = 0 →
        (∃ w ∈ S, w ≠ q ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ w ∣ 2 ^ a + 1 ∧
          w % 8 = 1 ∧ ∃ t : ℕ, t % 4 = 3 ∧ 1 + w = 2 * q * t) →
        min p r ≤ B

theorem seed_pow_eq {w a : ℕ} (hd : w ∣ 2 ^ a + 1) : ((2 : ZMod w)) ^ a = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) w).mpr hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem neg_one_ne_one_zmod {w : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) : (-1 : ZMod w) ≠ 1 := by
  intro h
  have h0 : (2 : ZMod w) = 0 := by linear_combination (-1 : ZMod w) * h
  have h2 : ((2 : ℕ) : ZMod w) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h2)

/-- a odd: -2 is a square modulo the seed prime. -/
theorem seed_odd {w a : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (hd : w ∣ 2 ^ a + 1) (ha : a % 2 = 1) :
    w % 8 = 1 ∨ w % 8 = 3 := by
  have : Fact w.Prime := ⟨hw⟩
  have hz := seed_pow_eq hd
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
  have hsq : IsSquare (-2 : ZMod w) := by
    refine ⟨(2 : ZMod w) ^ (m + 1), ?_⟩
    have : (2 : ZMod w) ^ (m + 1) * (2 : ZMod w) ^ (m + 1) = 2 ^ a * 2 := by
      rw [hm]; ring
    rw [this, hz]; ring
  exact (ZMod.exists_sq_eq_neg_two_iff hw2).mp hsq

/-- a even: -1 is a square modulo the seed prime. -/
theorem seed_even {w a : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (hd : w ∣ 2 ^ a + 1) (ha : a % 2 = 0) :
    w % 4 = 1 := by
  have : Fact w.Prime := ⟨hw⟩
  have hz := seed_pow_eq hd
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  have h4 : w % 4 ≠ 3 := by
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (2 : ZMod w) ^ m)
    rw [← pow_mul, mul_comm, ← hm, hz]
  have := hw.eq_two_or_odd
  omega

/-- 4 | a: 2^(a/4) has order 8 modulo the seed prime. -/
theorem seed_four {w a : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (hd : w ∣ 2 ^ a + 1) (ha : a % 4 = 0) :
    w % 8 = 1 := by
  have : Fact w.Prime := ⟨hw⟩
  have hz := seed_pow_eq hd
  have hne := neg_one_ne_one_zmod hw hw2
  obtain ⟨m, hm⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  have h4 : ((2 : ZMod w) ^ m) ^ 2 ^ 2 = -1 := by
    rw [← pow_mul, ← hz, hm]; ring_nf
  have hord : orderOf ((2 : ZMod w) ^ m) = 2 ^ (2 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [h4]; exact hne
    · have : ((2 : ZMod w) ^ m) ^ 2 ^ (2 + 1) = (((2 : ZMod w) ^ m) ^ 2 ^ 2) ^ 2 := by ring
      rw [this, h4]; ring
  have hdvd := ZMod.orderOf_dvd_card_sub_one (p := w) (a := (2 : ZMod w) ^ m) (by
    intro h0
    rw [h0] at h4
    norm_num at h4)
  rw [hord] at hdvd
  have := hw.two_le
  omega

/-- The link 1 + w = 2 * (q * d) for an odd child q of an odd prime w. -/
theorem link_even {w q : ℕ} (hw : w % 2 = 1) (hq : q % 2 = 1) (hqw : q ∣ 1 + w) :
    ∃ d : ℕ, 1 + w = 2 * (q * d) := by
  obtain ⟨e, he⟩ := hqw
  have he2 : e % 2 = 0 := by
    have hm := Nat.mul_mod q e 2
    rw [hq] at hm
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · exact h
    · rw [h] at hm; omega
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero he2
  exact ⟨d, by rw [he, hd]; ring⟩

theorem cofactor_mod {q d x : ℕ} (hq : q % 4 = 3) (hx : x = q * d) :
    (x % 4 = 1 → d % 4 = 3) ∧ (x % 4 = 2 → d % 4 = 2) ∧ (x % 2 = 1 → d % 2 = 1) := by
  have hm := Nat.mul_mod q d 4
  rw [hq, ← hx] at hm
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] at hm <;> omega

theorem link_one {w q : ℕ} (hw : w % 8 = 1) (hq : q % 4 = 3) (hqw : q ∣ 1 + w) :
    ∃ t : ℕ, t % 4 = 3 ∧ 1 + w = 2 * q * t := by
  obtain ⟨d, hd⟩ := link_even (by omega) (by omega) hqw
  obtain ⟨h1, -, -⟩ := cofactor_mod (d := d) hq rfl
  exact ⟨d, h1 (by omega), by rw [hd]; ring⟩

theorem link_three {w q : ℕ} (hw : w % 8 = 3) (hq : q % 4 = 3) (hqw : q ∣ 1 + w) :
    ∃ t : ℕ, Odd t ∧ 1 + w = 4 * q * t := by
  obtain ⟨d, hd⟩ := link_even (by omega) (by omega) hqw
  obtain ⟨-, h2, -⟩ := cofactor_mod (d := d) hq rfl
  have hd4 := h2 (by omega)
  refine ⟨d / 2, Nat.odd_iff.mpr (by omega), ?_⟩
  have hd2 : d = 2 * (d / 2) := by omega
  rw [hd]
  conv_lhs => rw [hd2]
  ring

theorem link_five {w q : ℕ} (hw : w % 4 = 1) (hq : q % 4 = 3) (hqw : q ∣ 1 + w) :
    ∃ t : ℕ, Odd t ∧ 1 + w = 2 * q * t := by
  obtain ⟨d, hd⟩ := link_even (by omega) (by omega) hqw
  obtain ⟨-, -, h3⟩ := cofactor_mod (d := d) hq rfl
  exact ⟨d, Nat.odd_iff.mpr (h3 (by omega)), by rw [hd]; ring⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 h3 c hc hsq
  obtain ⟨B1, hB1⟩ := h1 c hc hsq
  obtain ⟨B2, hB2⟩ := h2 c hc hsq
  obtain ⟨B3, hB3⟩ := h3 c hc hsq
  refine ⟨max B1 (max B2 B3), ?_⟩
  intro a S b u ha hS4 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne hord hq4 hk hqu hpu hru
    hother hw
  obtain ⟨w, hwS, hwq, hqw, hwuniq, hwd⟩ := hw
  have hwp : w.Prime := (hSp w hwS).1
  have hw3 : 3 ≤ w := (Finset.mem_Icc.mp (hSI hwS)).1
  have hw2 : w ≠ 2 := by omega
  have hcase : a % 2 = 1 ∨ a % 4 = 2 ∨ a % 4 = 0 := by omega
  rcases hcase with hc1 | hc2 | hc3
  · have hext : (w % 8 = 1 ∧ ∃ t : ℕ, t % 4 = 3 ∧ 1 + w = 2 * q * t) ∨
        (w % 8 = 3 ∧ ∃ t : ℕ, Odd t ∧ 1 + w = 4 * q * t) := by
      rcases seed_odd hwp hw2 hwd hc1 with h | h
      · exact Or.inl ⟨h, link_one h hq4 hqw⟩
      · exact Or.inr ⟨h, link_three h hq4 hqw⟩
    exact (hB1 a S ha hS4 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne hord hq4 hk hqu hpu hru
      hother hc1 ⟨w, hwS, hwq, hqw, hwuniq, hwd, hext⟩).trans (le_max_left _ _)
  · have hw4 := seed_even hwp hw2 hwd (by omega)
    exact (hB2 a S ha hS4 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne hord hq4 hk hqu hpu hru
      hother hc2 ⟨w, hwS, hwq, hqw, hwuniq, hwd, by omega, link_five hw4 hq4 hqw⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hw8 := seed_four hwp hw2 hwd hc3
    exact (hB3 a S ha hS4 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne hord hq4 hk hqu hpu hru
      hother hc3 ⟨w, hwS, hwq, hqw, hwuniq, hwd, hw8, link_one hw8 hq4 hqw⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1_H2_R1
