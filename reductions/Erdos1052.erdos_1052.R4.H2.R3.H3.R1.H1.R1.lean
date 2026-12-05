import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H1_R1

open Finset

/-- Bound the number of pertinent odd prime divisors of a single source gcd. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    (n.primeFactors.filter (fun q => q ≠ 2 ∧
      q ∣ Nat.gcd (n.factorization r) (1 + r ^ n.factorization r))).card ≤ D

/-- Bound the size of a matching between distinct odd primes and distinct sources. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ (T : Finset ℕ) (f : ℕ → ℕ),
    Set.InjOn f T → (∀ q ∈ T, q ∈ n.primeFactors ∧ q ≠ 2 ∧ f q ∈ n.primeFactors ∧
      q ∣ Nat.gcd (n.factorization (f q)) (1 + (f q) ^ n.factorization (f q))) →
    T.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1.H1 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨D * M, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ ∃ r ∈ n.primeFactors,
    q ∣ n.factorization r ∧ q ^ 2 ∣ 1 + r ^ n.factorization r)
  change S.card ≤ D * M
  have hex (q : ℕ) (hq : q ∈ S) := (mem_filter.mp hq).2.2
  let f (q : ℕ) := if hq : q ∈ S then (hex q hq).choose else 0
  have edge (q : ℕ) (hq : q ∈ S) : q ∈ n.primeFactors ∧ q ≠ 2 ∧
      f q ∈ n.primeFactors ∧ q ∣ Nat.gcd (n.factorization (f q))
        (1 + (f q) ^ n.factorization (f q)) := by
    obtain ⟨hr, hd, hs⟩ := (hex q hq).choose_spec
    simp only [f, dif_pos hq]
    exact ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1, hr,
      Nat.dvd_gcd hd ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hs)⟩
  have fibers := card_le_mul_card_image (f := f) S D (by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    apply le_trans (card_le_card _) (hD n hn (f q) (edge q hq).2.2.1)
    intro p hp
    obtain ⟨hS, he⟩ := mem_filter.mp hp
    obtain ⟨hm, hodd, _, hg⟩ := edge p hS
    exact mem_filter.mpr ⟨hm, hodd, he ▸ hg⟩)
  have surj : (S : Set ℕ).SurjOn f (S.image f) := by
    intro r hr
    exact mem_image.mp hr
  obtain ⟨T, hT, hinj, him⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  have bound := hM n hn T f hinj (fun q hq => edge q (hT hq))
  rw [← him, card_image_of_injOn hinj] at fibers
  exact fibers.trans (Nat.mul_le_mul_left D bound)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H1_R1
