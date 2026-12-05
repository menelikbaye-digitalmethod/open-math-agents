import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2

open Finset

/-- Maximum number of eligible prime squares supplied by one shifted prime power. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ∣ n.factorization r ∧
      q ^ 2 ∣ 1 + r ^ n.factorization r)).card ≤ D

/-- Maximum size of a matching between source components and eligible prime squares. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ (S : Finset ℕ) (g : ℕ → ℕ),
    S ⊆ n.primeFactors → Set.InjOn g (S : Set ℕ) →
    (∀ r ∈ S, g r ∈ n.primeFactors ∧ g r ≠ 2 ∧ ¬ g r ∣ n.factorization r ∧
      g r ^ 2 ∣ 1 + r ^ n.factorization r) → S.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨D * M, ?_⟩
  intro n hn
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧
    ∃ r ∈ n.primeFactors, ¬ q ∣ n.factorization r ∧
      q ^ 2 ∣ 1 + r ^ n.factorization r ∧ r ^ (q - 1) ≡ 1 [MOD q ^ 2])
  change T.card ≤ D * M
  have witness (q : ℕ) (hq : q ∈ T) : ∃ r ∈ n.primeFactors,
      ¬ q ∣ n.factorization r ∧ q ^ 2 ∣ 1 + r ^ n.factorization r := by
    obtain ⟨r, hr, he, hs, _⟩ := (mem_filter.mp hq).2.2
    exact ⟨r, hr, he, hs⟩
  let f (q : ℕ) := if h : q ∈ T then (witness q h).choose else 0
  have hf {q} (hq : q ∈ T) : f q ∈ n.primeFactors ∧
      ¬ q ∣ n.factorization (f q) ∧ q ^ 2 ∣ 1 + (f q) ^ n.factorization (f q) := by
    simpa only [f, dif_pos hq] using (witness q hq).choose_spec
  let S := T.image f
  have rep (r : ℕ) (hr : r ∈ S) := mem_image.mp hr
  let g (r : ℕ) := if h : r ∈ S then (rep r h).choose else 0
  have hg {r} (hr : r ∈ S) : g r ∈ T ∧ f (g r) = r := by
    simpa only [g, dif_pos hr] using (rep r hr).choose_spec
  have hS : S ⊆ n.primeFactors := by
    rintro r hr
    rw [← (hg hr).2]
    exact (hf (hg hr).1).1
  have hm : S.card ≤ M := by
    apply hM n hn S g hS
    · intro r hr s hs h
      exact (hg hr).2.symm.trans ((congrArg f h).trans (hg hs).2)
    · intro r hr
      have hq := hg hr
      have h := (hf hq.1).2
      rw [hq.2] at h
      exact ⟨(mem_filter.mp hq.1).1, (mem_filter.mp hq.1).2.1, h⟩
  apply le_trans (card_le_mul_card_image (f := f) T D ?_) (Nat.mul_le_mul_left D hm)
  intro r hr
  apply le_trans (card_le_card ?_) (hD n hn r (hS hr))
  intro q hq
  obtain ⟨ht, he⟩ := mem_filter.mp hq
  have h := (hf ht).2
  rw [he] at h
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.1, h⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2
