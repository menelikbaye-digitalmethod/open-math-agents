import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Both primes in the product `p * r ∣ 1 + q` are odd, so each is 1 or 3 mod 4.
Each of the four residue pairs gets its own bound on `min p r`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem mod4_of_odd {n : ℕ} (h : n % 2 = 1) : n % 4 = 1 ∨ n % 4 = 3 := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hdvd : 2 ∣ 4 := by decide
  have hmod : (n % 4) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n hdvd, h]
  omega

private theorem odd_mod_of_mem {S : Finset ℕ} {u x : ℕ}
    (hsub : S ⊆ Finset.Icc 3 u) (hx : x ∈ S) (hxP : x.Prime) : x % 2 = 1 := by
  have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
  rcases Nat.Prime.eq_two_or_odd hxP with rfl | h
  · omega
  · exact h

private theorem le_sum4 (a b c d : ℕ) :
    a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d := by
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      p % 4 = 3 → r % 4 = 3 →
      min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      p % 4 = 1 → r % 4 = 1 →
      min p r ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      p % 4 = 3 → r % 4 = 1 →
      min p r ≤ B

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      p % 4 = 1 → r % 4 = 3 →
      min p r ≤ B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h33 h11 h31 h13
  intro c hc hpow
  obtain ⟨B33, k33⟩ := h33 c hc hpow
  obtain ⟨B11, k11⟩ := h11 c hc hpow
  obtain ⟨B31, k31⟩ := h31 c hc hpow
  obtain ⟨B13, k13⟩ := h13 c hc hpow
  refine ⟨B33 + B11 + B31 + B13, ?_⟩
  intro a S b u ha hcard hsub hprime heq t q p r w
    ht hq hp hr hw hpr hwq hwp hwr hpq hrq hqt hwt
    hnq hnw hnp hnr hXt hXq htw hqr
  rcases le_sum4 B33 B11 B31 B13 with ⟨hs33, hs11, hs31, hs13⟩
  have hpo : p % 2 = 1 := odd_mod_of_mem hsub hp (hprime p hp).1
  have hro : r % 2 = 1 := odd_mod_of_mem hsub hr (hprime r hr).1
  rcases mod4_of_odd hpo with hp1 | hp3
  · rcases mod4_of_odd hro with hr1 | hr3
    · exact (k11 a S ha hcard hsub hprime heq t q p r w
        ht hq hp hr hw hpr hwq hwp hwr hpq hrq hqt hwt
        hnq hnw hnp hnr hXt hXq htw hqr hp1 hr1).trans hs11
    · exact (k13 a S ha hcard hsub hprime heq t q p r w
        ht hq hp hr hw hpr hwq hwp hwr hpq hrq hqt hwt
        hnq hnw hnp hnr hXt hXq htw hqr hp1 hr3).trans hs13
  · rcases mod4_of_odd hro with hr1 | hr3
    · exact (k31 a S ha hcard hsub hprime heq t q p r w
        ht hq hp hr hw hpr hwq hwp hwr hpq hrq hqt hwt
        hnq hnw hnp hnr hXt hXq htw hqr hp3 hr1).trans hs31
    · exact (k33 a S ha hcard hsub hprime heq t q p r w
        ht hq hp hr hw hpr hwq hwp hwr hpq hrq hqt hwt
        hnq hnw hnp hnr hXt hXq htw hqr hp3 hr3).trans hs33

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
