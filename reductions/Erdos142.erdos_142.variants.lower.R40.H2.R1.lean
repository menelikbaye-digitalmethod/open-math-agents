import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-!
A covering by translates allows each point to take the color of a translate
containing it. A monochromatic progression then translates back into the
original set. The coloring hypothesis follows by applying the fourth-power
logarithmic saving in section 9 of Quasipolynomial Bounds for Arithmetic
Progressions to the largest color class.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (apFree_iff exists_maximizer littleO_of_blockDensity)

/-- A quantitative four-term van der Waerden bound on intervals of length 4^j. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ f : ℕ → Fin (4 * (j + 1) ^ 3),
    ∃ x d : ℕ, 0 < d ∧ ∀ i < 4,
      x + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ f (x + i * d) = f x

/-- Translates of a set of density at least 1/q cover the interval.
There are 2N possible shifts at length N, of which exactly A.card cover
each point. With 4q(j+1) independent shifts at N = 4^j, the expected
number of uncovered points is less than one. -/
def H2 : Prop :=
  ∀ (j q : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 (4 ^ j) → 4 ^ j ≤ q * A.card →
    ∃ t : Fin (4 * q * (j + 1)) → ℕ, ∀ x ∈ Finset.Icc 1 (4 ^ j),
      ∃ c, ∃ a ∈ A, x + t c = a + 4 ^ j

lemma block_bound (hcolor : H1) (hcover : H2) :
    ∀ᶠ j : ℕ in atTop, (j + 1) ^ 2 * r 4 (4 ^ j) < 4 ^ j := by
  classical
  filter_upwards [hcolor] with j hj
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by decide : 1 < 4) (4 ^ j)
  rw [hcard]
  by_contra! hdense
  have h := hcover j ((j + 1) ^ 2) A hA hdense
  rw [show 4 * (j + 1) ^ 2 * (j + 1) = 4 * (j + 1) ^ 3 by ring] at h
  obtain ⟨t, ht⟩ := h
  have hpalette : 0 < 4 * (j + 1) ^ 3 := by positivity
  let : Inhabited (Fin (4 * (j + 1) ^ 3)) := ⟨⟨0, hpalette⟩⟩
  choose! f hf using ht
  obtain ⟨x, d, hd, hprog⟩ := hj f
  have hx : x ∈ Finset.Icc 1 (4 ^ j) := by simpa using (hprog 0 (by decide)).1
  obtain ⟨a, ha, he⟩ := hf x hx
  apply (apFree_iff (by decide : 1 < 4)).mp hfree
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hz, hc⟩ := hprog i hi
  obtain ⟨b, hb, he'⟩ := hf _ hz
  rw [hc] at he'
  have : a + i * d = b := by omega
  exact this ▸ hb

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H2 := by
  intro hcolor hcover
  apply littleO_of_blockDensity (by decide : 1 < 4)
  intro δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
  filter_upwards [block_bound hcolor hcover, eventually_ge_atTop J] with j hb hj
  have hjR : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hone : 1 ≤ δ * (j + 1 : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hJ
    nlinarith [mul_nonneg (sub_nonneg.mpr hjR) hδ.le]
  have hcoef : (j : ℝ) ≤ δ * (j + 1 : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hone (show 0 ≤ (j + 1 : ℝ) by positivity)]
  have hbR : (j + 1 : ℝ) ^ 2 * (r 4 (4 ^ j) : ℝ) ≤ (4 : ℝ) ^ j := by
    exact_mod_cast hb.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (δ * (j + 1 : ℝ) ^ 2) * r 4 (4 ^ j) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbR hδ.le

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1
