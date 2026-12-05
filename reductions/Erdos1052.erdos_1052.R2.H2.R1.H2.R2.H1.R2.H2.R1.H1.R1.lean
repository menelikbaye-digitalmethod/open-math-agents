import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1

/-! Separate the primes charged to the exponent of three from links between the remaining primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, 3 ∣ r + 1 → (S.filter (fun p => p < r ∧ p ∣ r + 1)).card ≤ M2

def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ¬ 3 ∣ p + 1 ∧
        ∃ r ∈ S, ¬ 3 ∣ r + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ M2

private theorem q_leaf_budget {a q e u : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : u * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) :
    (S.filter (fun p => q ∣ p + 1)).card ≤ e := by
  set Qq := S.filter (fun p => q ∣ p + 1)
  have hsub : Qq ⊆ S := Finset.filter_subset _ S
  have hqpow : q ^ Qq.card ∣ ∏ p ∈ Qq, (1 + p) := by
    have : ∏ _p ∈ Qq, q ∣ ∏ p ∈ Qq, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        rwa [add_comm]
    simpa using this
  have hqprod : q ^ Qq.card ∣ ∏ p ∈ S, (1 + p) :=
    hqpow.trans (Finset.prod_dvd_prod_of_subset Qq S (fun p => 1 + p) hsub)
  have hqrhs : q ^ Qq.card ∣ (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e := by
    have hrhs : (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e = 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hqprod _
  have hcop2 : Nat.Coprime q (2 * 2 ^ a) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a)
  have hcopS : Nat.Coprime q (∏ p ∈ S, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes hq (hS p hp).1).mpr (Ne.symm (hS p hp).2.2)
  have hcop : Nat.Coprime (q ^ Qq.card) (2 * 2 ^ a * ∏ p ∈ S, p) :=
    (hcop2.mul_right hcopS).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop.dvd_of_dvd_mul_left hqrhs)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1.H1 := by
  classical
  intro h₁ h₂ e he hs
  obtain ⟨K, hK⟩ := h₁ e he hs
  obtain ⟨L, hL⟩ := h₂ e he hs
  refine ⟨e + e * K + L, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb
  specialize hK a S ha ho hc hi hp hb
  specialize hL a S ha ho hc hi hp hb
  let Q := S.filter (fun r => 3 ∣ r + 1)
  have hQ : Q.card ≤ e := by
    apply q_leaf_budget (q := 3) (by decide) (by decide) _ hb
    intro p hm
    obtain ⟨hpr, hn⟩ := hp p hm
    refine ⟨hpr, ?_, ?_⟩
    · rintro rfl
      exact hn (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    · rintro rfl
      exact hn (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
  let F := fun r : ℕ => S.filter (fun p => p < r ∧ p ∣ r + 1)
  let T := S.filter (fun p => ¬ 3 ∣ p + 1 ∧
    ∃ r ∈ S, ¬ 3 ∣ r + 1 ∧ p < r ∧ p ∣ r + 1)
  have hsub : S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1) ⊆
      (Q ∪ Q.biUnion F) ∪ T := by
    intro p hm
    obtain ⟨hpS, r, hrS, hlt, hd⟩ := Finset.mem_filter.mp hm
    by_cases h : 3 ∣ p + 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, h⟩))
    by_cases h' : 3 ∣ r + 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hrS, h'⟩, Finset.mem_filter.mpr ⟨hpS, hlt, hd⟩⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, h, r, hrS, h', hlt, hd⟩)
  have hF : (Q.biUnion F).card ≤ e * K := calc
    _ ≤ ∑ r ∈ Q, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Q, K := Finset.sum_le_sum fun r hr =>
      hK r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    _ = Q.card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hQ
  change T.card ≤ L at hL
  have := Finset.card_le_card hsub
  have := Finset.card_union_le Q (Q.biUnion F)
  have := Finset.card_union_le (Q ∪ Q.biUnion F) T
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1
