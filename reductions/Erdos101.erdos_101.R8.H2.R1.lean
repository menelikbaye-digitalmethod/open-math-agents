import OMAReductions.R_Erdos101_erdos_101_R8

/-!
# Unique determination and four-partite rainbow minimum-degree core for origin-circles

We reduce `OMA.R_Erdos101_erdos_101_R8.H2` (subquadratic bound for four-point
circles through the origin) to a strictly four-partite rainbow minimum-degree
origin-circle core `(W 0, W 1, W 2, W 3; U')`.

Unconditionally, we prove:
1. `origin_circle_nonradial`: no two distinct nonzero points `q1 ≠ q2` lying on
   the same origin-passing circle `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`
   can be collinear with the origin (`q1 0 * q2 1 - q1 1 * q2 0 ≠ 0`).
2. `origin_circle_unique_of_pair`: any two distinct nonzero points `q1 ≠ q2`
   determine at most one circle through the origin (`u = v`).
3. `origin_circle_part_lower_bound`: in any nonempty four-partite rainbow
   minimum-degree origin-circle core `(W, U')` with minimum `U'`-degree at least
   `δ * |Sstar|`, unique pair determination forces `δ * |Sstar| ≤ (W i).card`
   for every `i : Fin 4`.

The reduction splits `OMA.R_Erdos101_erdos_101_R8.H2` into:
- `H1`: Extracting pairwise disjoint parts `W : Fin 4 → Finset ℝ²` (`W i ⊆ Sstar`)
  and a dense rainbow minimum-degree subfamily `U' ⊆ U` (provable unconditionally
  by averaging over all `Fin 4` colorings of `Sstar` giving `24 / 256 = 3 / 32`,
  followed by minimum-cardinality feasible pruning giving `3 / 64`).
- `H2`: Sparsity for strictly four-partite rainbow minimum-degree four-point
  origin-circle cores with linear part sizes `δ * |Sstar| ≤ (W i).card`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four-partite rainbow minimum-degree origin-circle core extraction: from any
dense family `U` of exact four-point circles through the origin (`ε * |Sstar|² < |U|`),
extract pairwise disjoint subsets `W : Fin 4 → Finset ℝ²` (`W i ⊆ Sstar`) and a
dense subfamily `U' ⊆ U` (`δ * |Sstar|² ≤ |U'|`) whose circles each meet all four
parts `W i` and in which every `q ∈ W i` lies on at least `δ * |Sstar|` circles of `U'`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Sstar U : Finset ℝ²,
    (0 : ℝ²) ∉ Sstar →
    (∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
    ε * (Sstar.card : ℝ) ^ 2 < (U.card : ℝ) →
    ∃ W : Fin 4 → Finset ℝ²,
      (∀ i, W i ⊆ Sstar) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      ∃ U' ⊆ U, δ * (Sstar.card : ℝ) ^ 2 ≤ (U'.card : ℝ) ∧
        (∀ u ∈ U', ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ∧
        (∀ i : Fin 4, ∀ q ∈ W i,
          δ * (Sstar.card : ℝ) ≤
            ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ))

/-- Sparsity for four-partite rainbow minimum-degree four-point origin-circle cores
with linear part sizes `δ * |Sstar| ≤ (W i).card` for all `i : Fin 4`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ Sstar : Finset ℝ²,
    N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
    (∀ u : ℝ², u ≠ 0 →
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
    ∀ W : Fin 4 → Finset ℝ²,
      (∀ i, W i ⊆ Sstar) →
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
      (∀ i : Fin 4, δ * (Sstar.card : ℝ) ≤ ((W i).card : ℝ)) →
      ∀ U' : Finset ℝ²,
        (∀ u ∈ U', u ≠ 0 ∧
          (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4 ∧
          ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) →
        (∀ i : Fin 4, ∀ q ∈ W i,
          δ * (Sstar.card : ℝ) ≤
            ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
        (U'.card : ℝ) < δ * (Sstar.card : ℝ) ^ 2

/-- No two distinct nonzero points on the same circle through the origin can be
collinear with the origin: their determinant `q1 0 * q2 1 - q1 1 * q2 0` is nonzero. -/
theorem origin_circle_nonradial {q1 q2 u : ℝ²} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hne : q1 ≠ q2)
    (h1 : q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1)
    (h2 : q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1) :
    q1 0 * q2 1 - q1 1 * q2 0 ≠ 0 := by
  intro hdet
  have hq1_ne : q1 0 ≠ 0 ∨ q1 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hq1
    ext i; fin_cases i <;> [exact h.1; exact h.2]
  have hsq1 : 0 < q1 0 ^ 2 + q1 1 ^ 2 := by
    rcases hq1_ne with h0 | h1'
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
  have hscaled : ∃ t : ℝ, q2 0 = t * q1 0 ∧ q2 1 = t * q1 1 := by
    rcases hq1_ne with h0 | h1'
    · refine ⟨q2 0 / q1 0, by field_simp [h0], ?_⟩
      field_simp [h0]
      linarith
    · refine ⟨q2 1 / q1 1, ?_, by field_simp [h1']⟩
      field_simp [h1']
      linarith
  obtain ⟨t, ht0, ht1⟩ := hscaled
  have hteq : t ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) = t * (q1 0 ^ 2 + q1 1 ^ 2) := by
    have h2' : t ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) = t * (u 0 * q1 0 + u 1 * q1 1) := by
      rw [ht0, ht1] at h2
      linarith
    rw [h2', h1]
  have ht01 : t * (t - 1) = 0 := by
    have hmul : (t * (t - 1)) * (q1 0 ^ 2 + q1 1 ^ 2) = 0 := by nlinarith
    exact (mul_eq_zero.mp hmul).resolve_right hsq1.ne'
  rcases mul_eq_zero.mp ht01 with rfl | ht1'
  · apply hq2
    ext i
    fin_cases i
    · change q2 0 = 0; linarith
    · change q2 1 = 0; linarith
  · have ht_one : t = 1 := sub_eq_zero.mp ht1'
    apply hne
    ext i
    fin_cases i
    · change q1 0 = q2 0; rw [ht0, ht_one, one_mul]
    · change q1 1 = q2 1; rw [ht1, ht_one, one_mul]

/-- Any two distinct nonzero points determine at most one circle through the origin. -/
theorem origin_circle_unique_of_pair {q1 q2 u v : ℝ²} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hne : q1 ≠ q2)
    (hu1 : q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1)
    (hu2 : q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1)
    (hv1 : q1 0 ^ 2 + q1 1 ^ 2 = v 0 * q1 0 + v 1 * q1 1)
    (hv2 : q2 0 ^ 2 + q2 1 ^ 2 = v 0 * q2 0 + v 1 * q2 1) :
    u = v := by
  have hdet : q1 0 * q2 1 - q1 1 * q2 0 ≠ 0 :=
    origin_circle_nonradial hq1 hq2 hne hu1 hu2
  have hd1 : (u 0 - v 0) * q1 0 + (u 1 - v 1) * q1 1 = 0 := by linarith
  have hd2 : (u 0 - v 0) * q2 0 + (u 1 - v 1) * q2 1 = 0 := by linarith
  have h0mul : (u 0 - v 0) * (q1 0 * q2 1 - q1 1 * q2 0) = 0 := by
    linear_combination q2 1 * hd1 - q1 1 * hd2
  have h1mul : (u 1 - v 1) * (q1 0 * q2 1 - q1 1 * q2 0) = 0 := by
    linear_combination q1 0 * hd2 - q2 0 * hd1
  have hu0 : u 0 - v 0 = 0 := (mul_eq_zero.mp h0mul).resolve_right hdet
  have hu1' : u 1 - v 1 = 0 := (mul_eq_zero.mp h1mul).resolve_right hdet
  ext i
  fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

/-- In a nonempty four-partite rainbow minimum-degree origin-circle core `(W, U')`,
unique pair determination forces `δ * |Sstar| ≤ (W i).card` for every `i : Fin 4`. -/
theorem origin_circle_part_lower_bound {Sstar U' : Finset ℝ²} {W : Fin 4 → Finset ℝ²} {δ : ℝ}
    (h0not : (0 : ℝ²) ∉ Sstar)
    (hWS : ∀ i, W i ⊆ Sstar)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hU'ne : U'.Nonempty)
    (hU'rain : ∀ u ∈ U', ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
    (hdeg : ∀ i : Fin 4, ∀ q ∈ W i,
      δ * (Sstar.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) :
    ∀ i : Fin 4, δ * (Sstar.card : ℝ) ≤ ((W i).card : ℝ) := by
  intro i
  obtain ⟨u0, hu0⟩ := hU'ne
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> simp [j]
  obtain ⟨q0, hq0Wj, _⟩ := hU'rain u0 hu0 j
  have hq0ne : q0 ≠ 0 := fun h => h0not (h ▸ hWS j hq0Wj)
  let star := U'.filter (fun u => q0 0 ^ 2 + q0 1 ^ 2 = u 0 * q0 0 + u 1 * q0 1)
  have hstar_card : δ * (Sstar.card : ℝ) ≤ (star.card : ℝ) := hdeg j q0 hq0Wj
  have hpick : ∀ u ∈ star, ∃ r ∈ W i, r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1 := fun u hu =>
    hU'rain u (Finset.mem_filter.mp hu).1 i
  let f : ℝ² → ℝ² := fun u => if hu : u ∈ star then Classical.choose (hpick u hu) else 0
  have hf_sub : star.image f ⊆ W i := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    simpa [f, dif_pos hu] using (Classical.choose_spec (hpick u hu)).1
  have hf_inj : Set.InjOn f (star : Set ℝ²) := by
    intro u1 hu1 u2 hu2 heq
    have h1 := Classical.choose_spec (hpick u1 hu1)
    have h2 := Classical.choose_spec (hpick u2 hu2)
    have hf1 : f u1 = Classical.choose (hpick u1 hu1) := dif_pos hu1
    have hf2 : f u2 = Classical.choose (hpick u2 hu2) := dif_pos hu2
    let r := f u1
    have hrWi : r ∈ W i := by simpa [r, hf1] using h1.1
    have hrne : r ≠ 0 := fun h => h0not (h ▸ hWS i hrWi)
    have hr1 : r 0 ^ 2 + r 1 ^ 2 = u1 0 * r 0 + u1 1 * r 1 := by simpa [r, hf1] using h1.2
    have hr2 : r 0 ^ 2 + r 1 ^ 2 = u2 0 * r 0 + u2 1 * r 1 := by
      have : r = Classical.choose (hpick u2 hu2) := heq.trans hf2
      rw [this]; exact h2.2
    have hq01 : q0 0 ^ 2 + q0 1 ^ 2 = u1 0 * q0 0 + u1 1 * q0 1 := (Finset.mem_filter.mp hu1).2
    have hq02 : q0 0 ^ 2 + q0 1 ^ 2 = u2 0 * q0 0 + u2 1 * q0 1 := (Finset.mem_filter.mp hu2).2
    have hq0r : q0 ≠ r := fun h => Finset.disjoint_left.mp (hWdisj i j hij) hrWi (h ▸ hq0Wj)
    exact origin_circle_unique_of_pair hq0ne hrne hq0r hq01 hr1 hq02 hr2
  have hle : star.card ≤ (W i).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hf_sub
  exact hstar_card.trans (by exact_mod_cast hle)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8.H2 := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ, hcore⟩ := h1 ε hε
  obtain ⟨N, hsparse⟩ := h2 δ hδ
  refine ⟨max N 1, ?_⟩
  intro Sstar U hN h0not hfive hU4
  by_contra hgt
  push Not at hgt
  have hN' : N ≤ Sstar.card := (le_max_left N 1).trans hN
  have hSpos : 1 ≤ Sstar.card := (le_max_right N 1).trans hN
  obtain ⟨W, hWS, hWdisj, U', hU'U, hU'card, hU'rain, hdeg⟩ := hcore Sstar U h0not hU4 hgt
  have hU'ne : U'.Nonempty := by
    apply Finset.card_pos.mp
    have hSposR : (0 : ℝ) < (Sstar.card : ℝ) := by exact_mod_cast (by omega : 0 < Sstar.card)
    have hposR : (0 : ℝ) < (U'.card : ℝ) := lt_of_lt_of_le (by positivity) hU'card
    exact_mod_cast hposR
  have hWlb := origin_circle_part_lower_bound h0not hWS hWdisj hU'ne hU'rain hdeg
  have hU'prop : ∀ u ∈ U', u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4 ∧
      ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 :=
    fun u hu => ⟨(hU4 u (hU'U hu)).1, (hU4 u (hU'U hu)).2, hU'rain u hu⟩
  have hlt := hsparse Sstar hN' h0not hfive W hWS hWdisj hWlb U' hU'prop hdeg
  linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R1
