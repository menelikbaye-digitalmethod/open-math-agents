import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1

-- Reduction OeisA103151.conjecture.R1.H2.R1.H2.R1 of step OeisA103151.conjecture.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1

open OeisA103151

/-- When the number to represent is divisible by five, there are four possible
pairs of residues for the two prime progressions. -/
def H1 : Prop :=
  ∀ m : ℕ, ¬ (60 * m + 29).Prime → ¬ (30 * m + 11).Prime →
    (∃ x y : ℕ, x + y = m ∧
      (((30 * x + 11).Prime ∧ (60 * y + 13).Prime) ∨
       ((30 * x + 17).Prime ∧ (60 * y + 1).Prime))) ∨
    (∃ x y : ℕ, x + y + 1 = m ∧
      (((30 * x + 23).Prime ∧ (60 * y + 49).Prime) ∨
       ((30 * x + 29).Prime ∧ (60 * y + 37).Prime)))

/-- Outside that class the two multiples-of-five exclusions leave three choices
for the residue of the doubled prime for each index. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 5 ≠ 2 → ¬ (12 * k + 5).Prime → ¬ (12 * k + 1).Prime →
    ¬ (6 * k - 1).Prime →
    ∃ x y i j : ℕ, 1 ≤ i ∧ i < 5 ∧ j < 5 ∧ j ≠ 2 ∧
      5 * (x + y) + i + j = k ∧
      (30 * x + 6 * i + 5).Prime ∧ (60 * y + 12 * j + 1).Prime

private theorem count_of_pair {n p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hsum : 2 * p + q = 2 * n + 1) : 1 ≤ a n := by
  have hqmin := hq.two_le
  have hqeq : 2 * n + 1 - 2 * p = q := by omega
  have hmem : p ∈ (Finset.range (n + 1)).filter (fun r : ℕ =>
      r.Prime ∧ r ≠ 2 ∧ 2 * r < 2 * n + 1 ∧ Nat.Prime (2 * n + 1 - 2 * r)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2, by omega,
      hqeq.symm ▸ hq⟩
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hmem⟩)

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnmod _ hnodd
  let k := n / 6
  have hnEq : n = 6 * k + 5 := by dsimp [k]; omega
  rw [hnEq]
  by_cases h3 : (12 * k + 5).Prime
  · exact count_of_pair Nat.prime_three (by decide) h3 (by omega)
  by_cases h5 : (12 * k + 1).Prime
  · exact count_of_pair Nat.prime_five (by decide) h5 (by omega)
  by_cases h13 : (6 * k - 1).Prime
  · have hk := h13.two_le
    exact count_of_pair h13 (by omega) (show Nat.Prime 13 by decide) (by omega)
  by_cases hres : k % 5 = 2
  · let m := k / 5
    have hk : k = 5 * m + 2 := by dsimp [m]; omega
    have hm3 : ¬ (60 * m + 29).Prime := by
      rwa [show 60 * m + 29 = 12 * k + 5 by omega]
    have hm13 : ¬ (30 * m + 11).Prime := by
      rwa [show 30 * m + 11 = 6 * k - 1 by omega]
    rcases h1 m hm3 hm13 with ⟨x, y, hxy, hpq | hpq⟩ | ⟨x, y, hxy, hpq | hpq⟩
    all_goals exact count_of_pair hpq.1 (by omega) hpq.2 (by omega)
  · obtain ⟨x, y, i, j, _, _, _, _, hxy, hp, hq⟩ := h2 k hres h3 h5 h13
    exact count_of_pair hp (by omega) hq (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1
