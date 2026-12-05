import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1

open Filter

/-- Cover the group by translates of an extremal progression-free set and
assign each point to its first covering translate. Random translates give
a cover at a cost logarithmic in the group order. -/
def H1 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → 8 ≤ m →
    let G := ZMod (4 * 2 ^ m + 1)
    ∃ r : ℕ, ∃ c : G → Fin r,
      (∀ i, {x | c x = i}.IsAPOfLengthFree k) ∧
      (Finset.univ : Finset G).maxAPFreeCard k * r ≤ (4 * 2 ^ m + 1) * m

/-- Quantitative multicolour progression theorem at dyadic scales. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, r < m ^ 3 → ∀ c : ZMod (4 * 2 ^ m + 1) → Fin r,
      ∃ i, ¬ {x | c x = i}.IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2.H1 := by
  intro hcover hmono
  refine ⟨1, by norm_num, ?_⟩
  intro k hk hc
  filter_upwards [hmono k hk hc, eventually_ge_atTop (8 : ℕ)] with m hm hlarge
  obtain ⟨r, c, hfree, hcost⟩ := hcover k m hk hlarge
  have hr : m ^ 3 ≤ r := by
    by_contra! h
    obtain ⟨i, hi⟩ := hm r h c
    exact hi (hfree i)
  let a := (Finset.univ : Finset (ZMod (4 * 2 ^ m + 1))).maxAPFreeCard k
  have hb : a * m ^ 2 * m ≤ (4 * 2 ^ m + 1) * m := by
    calc
      _ = a * m ^ 3 := by ring
      _ ≤ a * r := Nat.mul_le_mul_left _ hr
      _ ≤ _ := hcost
  have h := Nat.le_of_mul_le_mul_right hb (by omega : 0 < m)
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  exact_mod_cast h

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1
