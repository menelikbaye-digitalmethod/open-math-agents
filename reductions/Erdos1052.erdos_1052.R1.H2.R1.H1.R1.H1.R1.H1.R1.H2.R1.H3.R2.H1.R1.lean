import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1
-- Credit: @jannces
-- Every Mersenne leaf q of P has a supplier s in P with q | s + 1 (proved here).
-- Suppliers with s = 2 mod 3 are at most 7 by the 3-adic budget (proved here).
-- H1: uniform bound on suppliers s = 1 mod 3.
-- H2: uniform bound on the number of Mersenne leaves dividing s + 1 for one s in P.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1

def H1 : Prop := ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    0 < a → 1048576 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2097152 ∣ q - 1) →
    (P.filter (fun s => s % 3 = 1 ∧
      ∃ q ∈ P, (∃ e ≤ q + 1, q + 1 = 2 ^ e) ∧ q ∣ s + 1)).card ≤ B

def H2 : Prop := ∃ C : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    0 < a → 1048576 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2097152 ∣ q - 1) →
    ∀ s ∈ P, (P.filter (fun q => (∃ e ≤ q + 1, q + 1 = 2 ^ e) ∧ q ∣ s + 1)).card ≤ C

lemma three_budget (a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    (P.filter (fun p => 3 ∣ p + 1)).card ≤ 7 := by
  set k := (P.filter (fun p => 3 ∣ p + 1)).card
  have h1 : 3 ^ k ∣ ∏ p ∈ P, (p + 1) := by
    have : 3 ^ k = ∏ p ∈ P.filter (fun p => 3 ∣ p + 1), 3 := by
      rw [Finset.prod_const]
    rw [this]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have h2 : 3 ^ k ∣ 3 ^ 7 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by
    have : 3 ^ 7 * (2 ^ (a + 1) * ∏ p ∈ P, p) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
    rw [this, ← E]
    exact Dvd.dvd.mul_left h1 _
  have hcop : Nat.Coprime (3 ^ k) (2 ^ (a + 1) * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      have hpp := (hP p hp).1
      have hne : p ≠ 3 := fun h => h3 (h ▸ hp)
      exact (Nat.coprime_primes Nat.prime_three hpp).mpr (Ne.symm hne)
  have h4 : 3 ^ k ∣ 3 ^ 7 := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4

lemma supplier (a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hq2 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2097152 ∣ q - 1)
    (q : ℕ) (hq : q ∈ P) (hm : ∃ e ≤ q + 1, q + 1 = 2 ^ e) :
    ∃ s ∈ P, q ∣ s + 1 := by
  obtain ⟨e, -, he⟩ := hm
  have hqp := (hP q hq).1
  have hq3 : q ≠ 3 := fun h => h3 (h ▸ hq)
  have hq2' := hqp.two_le
  have he3 : 3 ≤ e := by
    by_contra h
    interval_cases e <;> simp at he <;> omega
  have hdvd : q ∣ (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) _
  rcases (Nat.Prime.dvd_mul hqp).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
    · exfalso
      have h21 := hq2 q hqp h
      have h4 : 4 ∣ q - 1 := (show (4:ℕ) ∣ 2097152 by norm_num).trans h21
      have : 2 ^ e = 4 * 2 ^ (e - 2) := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      omega
    · exfalso
      have hle : q ≤ 2188 := Nat.le_of_dvd (by norm_num) h
      have he11 : e ≤ 11 := by
        by_contra hc
        have : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq' : q = 2 ^ e - 1 := by omega
      subst hq'
      interval_cases e <;> norm_num at h
  · exact (Prime.dvd_finset_prod_iff hqp.prime _).mp h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨(B + 7) * C, ?_⟩
  intro a P ha hdiv hP h3 E hq2
  classical
  set L := P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)
  set S := P.filter (fun s => ∃ q ∈ P, (∃ e ≤ q + 1, q + 1 = 2 ^ e) ∧ q ∣ s + 1)
  have hsub : L ⊆ S.biUnion
      (fun s => P.filter (fun q => (∃ e ≤ q + 1, q + 1 = 2 ^ e) ∧ q ∣ s + 1)) := by
    intro q hq
    obtain ⟨hqP, hm⟩ := Finset.mem_filter.mp hq
    obtain ⟨s, hs, hqs⟩ := supplier a P hP h3 E hq2 q hqP hm
    rw [Finset.mem_biUnion]
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, q, hqP, hm, hqs⟩, Finset.mem_filter.mpr ⟨hqP, hm, hqs⟩⟩
  have hS : S.card ≤ B + 7 := by
    have hsub2 : S ⊆ P.filter (fun s => s % 3 = 1 ∧
        ∃ q ∈ P, (∃ e ≤ q + 1, q + 1 = 2 ^ e) ∧ q ∣ s + 1) ∪ P.filter (fun p => 3 ∣ p + 1) := by
      intro s hs
      obtain ⟨hsP, hx⟩ := Finset.mem_filter.mp hs
      have hsp := (hP s hsP).1
      have hs3 : s ≠ 3 := fun h => h3 (h ▸ hsP)
      have hmod : s % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ s := Nat.dvd_of_mod_eq_zero h0
        exact hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hsp).mp this).symm
      rw [Finset.mem_union]
      by_cases h1 : s % 3 = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hsP, h1, hx⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hsP, by omega⟩)
    calc S.card ≤ _ := Finset.card_le_card hsub2
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ B + 7 := add_le_add (hB a P ha hdiv hP h3 E hq2) (three_budget a P hP h3 E)
  calc L.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ S.card * C := by
      apply Finset.sum_le_card_nsmul
      intro s hs
      exact hC a P ha hdiv hP h3 E hq2 s (Finset.mem_filter.mp hs).1
    _ ≤ (B + 7) * C := Nat.mul_le_mul_right _ hS

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1
