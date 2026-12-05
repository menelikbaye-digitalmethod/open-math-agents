import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3

/-!
# Shift-half core overlap and primitive versus imprimitive companion split

We reduce the primitive smaller-prime case for exponents divisible by four into three
hypotheses:

1. `H1`: a self-contained arithmetic theorem proving that for any ordered pair `p < r`
   of primes congruent to `1 (mod 8)` dividing `2 ^ a + 1` inside a shift-divisibility
   budget, the odd shift halves `(1 + p) / 2` and `(1 + r) / 2` satisfy congruence `1 (mod 4)`,
   their product divides `c * ∏ q ∈ (S.erase p).erase r, q`, and the square of their gcd
   divides the odd core `c`.
2. `H2`: uniform bound on `p` when the companion prime `r` is also a primitive divisor
   of `2 ^ a + 1`, carrying the shift-half invariants from `H1` and the unconditional
   lower bounds `8 ≤ a` and `17 ≤ p`.
3. `H3`: uniform bound on `p` when the companion prime `r` is an imprimitive divisor
   dividing `2 ^ d + 1` for a proper odd-quotient divisor `d` of `a`, carrying the
   shift-half invariants from `H1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2

/-- Shift-half divisibility and squared gcd core bound for ordered primes `p < r`
congruent to `1 (mod 8)` dividing `2 ^ a + 1` inside a shift-divisibility budget. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
        8 ∣ p - 1 → 8 ∣ r - 1 →
        ((1 + p) / 2) % 4 = 1 ∧ ((1 + r) / 2) % 4 = 1 ∧
        ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q ∧
        (((1 + p) / 2).gcd ((1 + r) / 2)) ^ 2 ∣ c

/-- Uniform bound when both `p` and `r` are primitive divisors of `2 ^ a + 1`,
enriched with the shift-half divisibility and squared gcd core bound. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      8 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → 17 ≤ p → p * r ∣ 2 ^ a + 1 →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 →
        (∀ d < a, ¬ p ∣ 2 ^ d + 1) →
        orderOf (2 : ZMod r) = 2 * a → 2 * a ∣ r - 1 →
        (∀ d < a, ¬ r ∣ 2 ^ d + 1) →
        ((1 + p) / 2) % 4 = 1 → ((1 + r) / 2) % 4 = 1 →
        ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q →
        (((1 + p) / 2).gcd ((1 + r) / 2)) ^ 2 ∣ c →
        p ≤ B

/-- Uniform bound when `p` is primitive and `r` is an imprimitive divisor of
`2 ^ a + 1` dividing `2 ^ d + 1` for a proper odd-quotient divisor `d` of `a`,
enriched with the shift-half divisibility and squared gcd core bound. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      8 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → 17 ≤ p → p * r ∣ 2 ^ a + 1 →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 →
        (∀ d < a, ¬ p ∣ 2 ^ d + 1) →
        orderOf (2 : ZMod r) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        ((1 + p) / 2) % 4 = 1 → ((1 + r) / 2) % 4 = 1 →
        ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q →
        (((1 + p) / 2).gcd ((1 + r) / 2)) ^ 2 ∣ c →
        ∀ d : ℕ, 0 < d → d < a → d ∣ a → Odd (a / d) → r ∣ 2 ^ d + 1 →
        p ≤ B

lemma eight_dvd_of_four_dvd_pow_fact {a r : ℕ} (ha : a ≠ 0) (h4a : 4 ∣ a)
    (h2kr : 2 ^ (a.factorization 2 + 1) ∣ r - 1) : 8 ∣ r - 1 := by
  have h2le : 2 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp (by simpa using h4a)
  have h8 : 2 ^ 3 ∣ 2 ^ (a.factorization 2 + 1) := pow_dvd_pow 2 (by omega)
  exact (by norm_num : 8 = 2 ^ 3) ▸ h8.trans h2kr

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  obtain ⟨B3, hB3⟩ := h3 c hc hpow
  refine ⟨max B2 B3, ?_⟩
  intro a S b u ha hS4 hSsub hS hbal h4a p r hpS hrS hplt hpr hno_p hno_r
    hop h2ap hprim_p h2kr
  have hapos : 0 < a := by omega
  have ha8 : 8 ≤ a := by
    obtain ⟨k, hk⟩ := h4a
    omega
  have hp := (hS p hpS).1
  have hr := (hS r hrS).1
  have hr2 : r ≠ 2 := by
    have := (Finset.mem_Icc.mp (hSsub hrS)).1
    omega
  have hp17 : 17 ≤ p := by
    have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have hle : 2 * a ≤ p - 1 := Nat.le_of_dvd hpm1_pos h2ap
    omega
  have h8p : 8 ∣ p - 1 := by
    have h8_2a : 8 ∣ 2 * a := by
      obtain ⟨k, hk⟩ := h4a
      exact ⟨k, by omega⟩
    exact h8_2a.trans h2ap
  have h8r : 8 ∣ r - 1 := eight_dvd_of_four_dvd_pow_fact (by omega) h4a h2kr
  have hbudget : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility hapos hc S hbal
  obtain ⟨hmp, hmr, hshift, hgcd⟩ := h1 c a hc hapos S hS hbudget p r hpS hrS hplt hpr h8p h8r
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  obtain ⟨_, _, ho_le, _, ho_rm1, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.orderOf_two_mod_seed hr hr2 (by omega) hr_seed
  by_cases hor : orderOf (2 : ZMod r) = 2 * a
  · have h2ar : 2 * a ∣ r - 1 := hor ▸ ho_rm1
    have hprim_r : ∀ d < a, ¬ r ∣ 2 ^ d + 1 :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.primitive_not_dvd_smaller hr hr2 hor
    exact (hB2 a S ha8 hS4 hSsub hS hbal h4a p r hpS hrS hplt hp17 hpr hno_p hno_r
      hop h2ap hprim_p hor h2ar hprim_r hmp hmr hshift hgcd).trans (le_max_left _ _)
  · have hor_lt : orderOf (2 : ZMod r) < 2 * a := lt_of_le_of_ne ho_le hor
    obtain ⟨d, hd_mem, hda, hodd, hrd⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.imprimitive_odd_quotient_witness
        hr hr2 (by omega) hr_seed hor_lt
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda hapos
    exact (hB3 a S ha8 hS4 hSsub hS hbal h4a p r hpS hrS hplt hp17 hpr hno_p hno_r
      hop h2ap hprim_p hor_lt h2kr hmp hmr hshift hgcd d hd_pos
      (Finset.mem_range.mp hd_mem) hda hodd hrd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2
