import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3

/- The canonical composite Fermat support yields an ordinary successor graph
after removing one large charged seed. The graph has at most four ternary
charges and an abundance ratio in a fixed narrow interval.
The Fermat support formulation is credited to the accepted parent reduction;
the seed-erasure normalization uses the common successor facts. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ t : ℕ, ∀ Q : Finset ℕ, 128 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
        c ∣ p + 1 → c ∣ q + 1 → p = q) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) ∧
      ((243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
        ∏ p ∈ P, (1 + 1 / (p : ℚ))) ∧
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128

def H2 : Prop :=
  ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
    (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 → False

theorem ordinary_support (F n : ℕ) :
    let step := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a + 1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    ∀ p ∈ step^[n] (F.primeFactors.filter (fun p => 3 < p)), p.Prime ∧ 3 < p := by
  intro step
  induction n with
  | zero =>
    intro p hp
    obtain ⟨hf, hgt⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hf).1, hgt⟩
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨a, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hf, hgt, _⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primeFactors.mp hf).1, hgt⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3.H2 := by
  intro normalize exclude
  refine ⟨127, ?_⟩
  intro t ht hcomposite e seed step C h23 h137 h547 E
  by_contra! hlarge
  have hC : ∀ p ∈ C, p.Prime ∧ 3 < p := ordinary_support seed e
  have hQ : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    exact ⟨(hC p hp).1, by have := (hC p hp).2; omega,
      by have := (hC p hp).2; omega⟩
  obtain ⟨P, hP, s1, s3, s6, led, lower, upper⟩ :=
    normalize t C (by omega) hQ h23 h137 h547 E
  exact exclude P hP s1 s3 s6 led lower upper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1
