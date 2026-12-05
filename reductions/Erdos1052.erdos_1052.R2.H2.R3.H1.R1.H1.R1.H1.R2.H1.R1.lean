import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-!
# Split of the six-congruence prime runs by the Fermat level

Write t = v₂(a). Every counted q divides the Fermat number F_t = 2^(2^t) + 1.

* Low level (t ≤ 27): q ≤ F_t ≤ F_27, so a fixed constant bounds the count (H1).
* High level (t ≥ 28): every prime factor of F_t is 1 mod 2^(t+2) (Euler–Lucas, Mathlib's
  `Nat.fermat_primeFactors_one_lt`). So q = 2^29·m + 1 forces 2^(t-27) ∣ m. H2 is the
  remaining case, and it is given this divisibility as an extra fact.

Notes #248438 and #251689 already observe that bounded 2-adic valuation of m bounds t.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

open scoped BigOperators Classical

/-- Low Fermat level: `v₂(a) ≤ 27`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → a.factorization 2 ≤ 27 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m)).card ≤ K

/-- High Fermat level: `v₂(a) ≥ 28`, where `2 ^ (v₂(a) - 27)` divides the coefficient `m`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m)).card ≤ K

/-- A prime factor `2^29*m+1` of `F_t` with `t ≥ 27` has `2^(t-27) ∣ m`. -/
theorem coeff_dvd {t q m : ℕ} (ht : 27 ≤ t) (hq : q.Prime) (hd : q ∣ 2 ^ (2 ^ t) + 1)
    (he : q = 2 ^ 29 * m + 1) : 2 ^ (t - 27) ∣ m := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq hd
  have h2 : 2 ^ (t + 2) = 2 ^ 29 * 2 ^ (t - 27) := by
    rw [← pow_add]; congr 1; omega
  rw [h2, he] at hk
  have heq : 2 ^ 29 * m = 2 ^ 29 * (k * 2 ^ (t - 27)) := by
    have : 2 ^ 29 * m = k * (2 ^ 29 * 2 ^ (t - 27)) := by omega
    rw [this]; ring
  have hm : m = k * 2 ^ (t - 27) := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  exact ⟨k, by rw [hm, mul_comm]⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  refine ⟨max M₁ M₂, K₁ + K₂, ?_⟩
  intro a S b u ha ht hcard hsub hprime hbal
  by_cases hlow : a.factorization 2 ≤ 27
  · have hle := hK₁ a S ha ht hlow hcard hsub hprime hbal
    refine le_trans (Finset.card_le_card ?_) (hle.trans (Nat.le_add_right _ _))
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    obtain ⟨hqS, hdvd, m, hm, hlt, hchain, hl⟩ := hq
    refine ⟨hqS, hdvd, m, hm, ?_, hchain, hl⟩
    have : max 29 (max c M₁) ≤ max 29 (max c (max M₁ M₂)) :=
      max_le_max le_rfl (max_le_max le_rfl (le_max_left _ _))
    omega
  · push_neg at hlow
    have hle := hK₂ a S ha (by omega) hcard hsub hprime hbal
    refine le_trans (Finset.card_le_card ?_) (hle.trans (Nat.le_add_left _ _))
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    obtain ⟨hqS, hdvd, m, hm, hlt, hchain, hl⟩ := hq
    refine ⟨hqS, hdvd, m, hm, coeff_dvd (by omega) (hprime q hqS).1 hdvd hm, ?_, hchain, hl⟩
    have : max 29 (max c M₂) ≤ max 29 (max c (max M₁ M₂)) :=
      max_le_max le_rfl (max_le_max le_rfl (le_max_right _ _))
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1
