import OMAStatements.S_wp_kusner_conjecture

/-!
# Kusner's conjecture for the Manhattan distance: the dimensions 1 and 2, and what remains

The target says that an equilateral set in `ℝ^d` with the `L^1` distance has at most `2 * d` points,
for every `d ≥ 1`.

This file proves the dimensions `d = 1` and `d = 2` completely and reduces the target to the three
statements below, which together are exactly the remaining dimensions `d ≥ 3`:

* `H1`: the dimension `d = 3` (at most 6 points). Known: H.-J. Bandelt, V. Chepoi, M. Laurent,
  *Embedding into rectilinear spaces*, Discrete Comput. Geom. 19 (1998).
* `H2`: the dimension `d = 4` (at most 8 points). Known: J. Koolen, M. Laurent, A. Schrijver,
  *Equilateral dimension of the rectilinear space*, Des. Codes Cryptogr. 21 (2000).
* `H3`: all dimensions `d ≥ 5`. This is the open part of the conjecture.

Neither `H1` nor `H2` is proved here: they are assumed, with the references above.

What is proved here.

* `l1dist_pos`: two distinct points are at positive distance, so the common distance `r` of an
  equilateral set with at least two points is positive (`card_le_one_of_nonpos`).
* `three_reals`, `card_le_two_of_dist`: three real numbers cannot be pairwise at the same positive
  distance, so a finite set on which a real function `v` separates any two distinct points by
  exactly `r > 0` has at most 2 elements. With `v x = x 0` this is the dimension 1 (`kusner_one`).
* `card_le_four_of_uv`, `kusner_two`: the dimension 2. Put `u x = x 0 + x 1`, `v x = x 0 - x 1`.
  For reals `a`, `b` one has `|a + b| ≤ |a| + |b|` and `|a| + |b|` equals `|a + b|` or `|a - b|`
  (`abs_add_abs_eq`), so two distinct points of the set differ by at most `r` in `u`, and by
  exactly `r` in `u` or in `v`. Let `p` be a point of the set where `u` is least. Every `u`-value
  lies in the interval from `u p` to `u p + r`, hence two points whose `u`-values differ by exactly
  `r` sit at the two ends of that interval. So among the points with `u x ≠ u p + r`, any two
  distinct ones differ by exactly `r` in `v`, and there are at most 2 of them; the same holds among
  the points with `u x ≠ u p`. Every point belongs to one of these two classes (as `r > 0`), which
  gives at most 4 points.
* `main`: the case split on `d`.
-/

namespace OMA.R_wp_kusner_conjecture_R1

open OMA.S_wp_kusner_conjecture

def H1 : Prop := ∀ S : Finset (Fin 3 → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 6

def H2 : Prop := ∀ S : Finset (Fin 4 → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 8

def H3 : Prop := ∀ d : ℕ, 5 ≤ d → ∀ S : Finset (Fin d → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 2 * d

/-- Two distinct points are at positive `L^1` distance. -/
lemma l1dist_pos {d : ℕ} {x y : Fin d → ℝ} (h : x ≠ y) : 0 < l1dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  have h2 : |x i - y i| ≤ ∑ j, |x j - y j| :=
    Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  show 0 < ∑ j, |x j - y j|
  linarith

/-- An equilateral set whose common distance is not positive has at most one point. -/
lemma card_le_one_of_nonpos {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ) (hr : r ≤ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have h1 := l1dist_pos hab
  have h2 := h a ha b hb hab
  linarith

/-- Three real numbers cannot be pairwise at the same positive distance. -/
lemma three_reals (x y z r : ℝ) (hr : 0 < r) (hxy : |x - y| = r) (hyz : |y - z| = r)
    (hxz : |x - z| = r) : False := by
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (y - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  linarith

/-- A finite set on which a real function separates any two distinct points by exactly `r > 0`
has at most two elements. -/
lemma card_le_two_of_dist {α : Type*} (T : Finset α) (v : α → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → |v x - v y| = r) : T.card ≤ 2 := by
  by_contra hcard
  rw [not_le, Finset.two_lt_card] at hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hcard
  exact three_reals (v a) (v b) (v c) r hr (h a ha b hb hab) (h b hb c hc hbc) (h a ha c hc hac)

/-- A finite set with two real functions `u`, `v` such that two distinct points differ by at most
`r` in `u`, and by exactly `r` in `u` or in `v`, has at most four elements. -/
lemma card_le_four_of_uv {α : Type*} (S : Finset α) (u v : α → ℝ) (r : ℝ) (hr : 0 < r)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |u x - u y| ≤ r)
    (huv : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |u x - u y| = r ∨ |v x - v y| = r) : S.card ≤ 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S u hne
  have hmax : ∀ x ∈ S, u x ≤ u p + r := by
    intro x hx
    by_cases hxp : x = p
    · rw [hxp]
      linarith
    · have h1 := (abs_le.mp (hu x hx p hp hxp)).2
      linarith
  have hA : (S.filter (fun x => u x ≠ u p + r)).card ≤ 2 := by
    apply card_le_two_of_dist _ v r hr
    intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    rcases huv x hx.1 y hy.1 hxy with h | h
    · exfalso
      have hx1 := hmin x hx.1
      have hy1 := hmin y hy.1
      have hx2 := lt_of_le_of_ne (hmax x hx.1) hx.2
      have hy2 := lt_of_le_of_ne (hmax y hy.1) hy.2
      have h1 : |u x - u y| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · exact h
  have hB : (S.filter (fun x => u x ≠ u p)).card ≤ 2 := by
    apply card_le_two_of_dist _ v r hr
    intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    rcases huv x hx.1 y hy.1 hxy with h | h
    · exfalso
      have hx1 := lt_of_le_of_ne (hmin x hx.1) (Ne.symm hx.2)
      have hy1 := lt_of_le_of_ne (hmin y hy.1) (Ne.symm hy.2)
      have hx2 := hmax x hx.1
      have hy2 := hmax y hy.1
      have h1 : |u x - u y| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · exact h
  have hsub : S ⊆ S.filter (fun x => u x ≠ u p + r) ∪ S.filter (fun x => u x ≠ u p) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : u x = u p + r
    · right
      exact ⟨hx, fun h' => by linarith⟩
    · left
      exact ⟨hx, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.filter (fun x => u x ≠ u p + r)) (S.filter (fun x => u x ≠ u p))
  omega

/-- For real numbers, `|a| + |b|` is `|a + b|` or `|a - b|`. -/
lemma abs_add_abs_eq (a b : ℝ) : |a| + |b| = |a + b| ∨ |a| + |b| = |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · left
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
  · right
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith)]
    ring
  · right
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    ring
  · left
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]
    ring

/-- Kusner's conjecture in dimension 1: an equilateral set on the real line has at most 2 points. -/
lemma kusner_one (S : Finset (Fin 1 → ℝ))
    (hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : S.card ≤ 2 := by
  obtain ⟨r, hr⟩ := hS
  rcases le_or_gt r 0 with h0 | h0
  · have h1 := card_le_one_of_nonpos S r h0 hr
    omega
  · apply card_le_two_of_dist S (fun x => x 0) r h0
    intro x hx y hy hxy
    have h1 : ∑ i, |x i - y i| = r := hr x hx y hy hxy
    rw [Fin.sum_univ_one] at h1
    exact h1

/-- Kusner's conjecture in dimension 2: an equilateral set in the Manhattan plane has at most
4 points. -/
lemma kusner_two (S : Finset (Fin 2 → ℝ))
    (hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : S.card ≤ 4 := by
  obtain ⟨r, hr⟩ := hS
  rcases le_or_gt r 0 with h0 | h0
  · have h1 := card_le_one_of_nonpos S r h0 hr
    omega
  · have key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |x 0 - y 0| + |x 1 - y 1| = r := by
      intro x hx y hy hxy
      have h1 : ∑ i, |x i - y i| = r := hr x hx y hy hxy
      rw [Fin.sum_univ_two] at h1
      exact h1
    apply card_le_four_of_uv S (fun x => x 0 + x 1) (fun x => x 0 - x 1) r h0
    · intro x hx y hy hxy
      have h1 := key x hx y hy hxy
      have h2 := abs_add_le (x 0 - y 0) (x 1 - y 1)
      have h3 : x 0 + x 1 - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) := by ring
      show |x 0 + x 1 - (y 0 + y 1)| ≤ r
      rw [h3]
      linarith
    · intro x hx y hy hxy
      have h1 := key x hx y hy hxy
      have h3 : x 0 + x 1 - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) := by ring
      have h4 : x 0 - x 1 - (y 0 - y 1) = (x 0 - y 0) - (x 1 - y 1) := by ring
      show |x 0 + x 1 - (y 0 + y 1)| = r ∨ |x 0 - x 1 - (y 0 - y 1)| = r
      rw [h3, h4]
      rcases abs_add_abs_eq (x 0 - y 0) (x 1 - y 1) with h | h
      · left
        linarith
      · right
        linarith

/-- Kusner's conjecture for `L^1` follows from its cases `d = 3`, `d = 4` and `d ≥ 5`. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_kusner_conjecture.main := by
  intro h1 h2 h3 d hd S hS
  rcases Nat.lt_or_ge d 5 with h | h
  · have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact kusner_one S hS
    · exact kusner_two S hS
    · exact h1 S hS
    · exact h2 S hS
  · exact h3 d h S hS

end OMA.R_wp_kusner_conjecture_R1
