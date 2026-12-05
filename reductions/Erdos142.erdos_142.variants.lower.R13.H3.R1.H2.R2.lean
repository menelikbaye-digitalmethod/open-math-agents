import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- An inverse-square saving in the block exponent for one progression-free set. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    j ^ 2 * r k (4 ^ j) ≤ 4 ^ j

/-- Covering bound from splitting each progression-free class into two
translated intervals and summing their extremal sizes. -/
def H2 : Prop :=
  ∀ k N q : ℕ, 1 < k → ∀ B : Fin q → Finset ℕ,
    (∀ i, B i ⊆ Finset.Icc 1 (2 * N)) →
    (∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) →
    (Finset.univ.biUnion B).card ≤ 2 * q * r k N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1.H2 := by
  intro hsize hcover k hk hmod C
  filter_upwards [hsize k hk hmod, eventually_ge_atTop (8 * C + 1)] with j hj hlarge
  intro B hB hmass
  by_contra hno
  have hfree i : ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a, d, hd, h⟩
    exact hno ⟨i, a, d, hd, h⟩
  have hu := hcover k (4 ^ j) (C * j) (by omega) B hB hfree
  have hle : 4 ^ j ≤ (8 * C) * (j * r k (4 ^ j)) := calc
    _ ≤ 4 * (Finset.univ.biUnion B).card := hmass
    _ ≤ 4 * (2 * (C * j) * r k (4 ^ j)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  have hp : 0 < j * r k (4 ^ j) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hle
    exact (by positivity : 0 < (4 : ℕ) ^ j).not_ge hle
  have hlt := Nat.mul_lt_mul_of_pos_right (show 8 * C < j by omega) hp
  rw [show j ^ 2 * r k (4 ^ j) = j * (j * r k (4 ^ j)) by ring] at hj
  exact (not_lt_of_ge (hj.trans hle)) hlt

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2
