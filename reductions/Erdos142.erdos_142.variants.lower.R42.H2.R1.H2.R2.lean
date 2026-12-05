import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1
import Mathlib.Combinatorics.Pigeonhole

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- Finite density form of the quasipolynomial bound for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℕ, ∀ t N : ℕ, 2 ≤ t →
    2 ^ ((Nat.log 2 t + 2) ^ C) ≤ N → t * r k N < N

/-- Every fixed power of the logarithm of the palette size fits in the
binary logarithm of the interval length. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ j : ℕ in atTop,
    (Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2) ^ C ≤ 2 * j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1.H2 := by
  classical
  intro bound growth k hk _
  obtain ⟨C, hC⟩ := bound k hk
  filter_upwards [growth C, eventually_ge_atTop 1] with j hj hjpos
  intro color
  let t := 4 * j ^ 2 * (j + 1)
  have ht : 2 ≤ t := by dsimp [t]; nlinarith [Nat.one_le_pow 2 j (by omega : 0 < j)]
  have hN : 2 ^ ((Nat.log 2 t + 2) ^ C) ≤ 4 ^ j := by
    calc
      _ ≤ (2 : ℕ) ^ (2 * j) := Nat.pow_le_pow_right (by decide) hj
      _ = 4 ^ j := by rw [pow_mul]; rfl
  have hcard := hC t _ ht hN
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.Icc 1 (4 ^ j)) (t := Finset.univ) (f := color)
    (fun x _ => Finset.mem_univ (color x)) (by simpa [t] using hcard)
  let S := (Finset.Icc 1 (4 ^ j)).filter (fun x => color x = c)
  have hfree : ¬ (S : Set ℕ).IsAPOfLengthFree k :=
    fun h => hc.not_ge (card_le_r (Finset.filter_subset _ _) h)
  rw [apFree_iff (by omega : 1 < k), not_not] at hfree
  obtain ⟨a, d, hd, h⟩ := hfree
  have ha : a ∈ S := by simpa using h 0 (by omega)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp (h i hi)
  exact ⟨hx, he.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2
