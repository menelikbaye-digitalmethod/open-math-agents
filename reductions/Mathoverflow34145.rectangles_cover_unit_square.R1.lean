import FormalConjectures.Mathoverflow.«34145»

/-!
# Two strips for the reciprocal rectangles

Place the first rectangle across the lower half of the square and put the second
upright in the upper half, between x = 4/9 and x = 7/9. Group the remaining
one-based denominators in alternating blocks [3·4^j,6·4^j) and [6·4^j,12·4^j).
Each family has precisely the area of the half-height strip assigned to it.
The two independent covering questions include all boundary points.
-/

-- Credit: @perturbedmuffin

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1

open Real Mathoverflow34145

theorem area_sum_Ico {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (1 / (k : ℝ)) * (1 / (k + 1))) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, Nat.cast_succ]
    have hb : (0 : ℝ) < b := by exact_mod_cast (ha.trans_le hab)
    have hb1 : (0 : ℝ) < b + 1 := by positivity
    field_simp
    ring

theorem first_block_area (j : ℕ) :
    (∑ k ∈ Finset.Ico ((3 : ℕ) * 4 ^ j) (6 * 4 ^ j), (1 / (k : ℝ)) * (1 / (k + 1))) =
      1 / (6 * (4 : ℝ) ^ j) := by
  rw [area_sum_Ico (by positivity) (by omega)]
  push_cast
  field_simp
  ring

theorem second_block_area (j : ℕ) :
    (∑ k ∈ Finset.Ico ((6 : ℕ) * 4 ^ j) (12 * 4 ^ j), (1 / (k : ℝ)) * (1 / (k + 1))) =
      1 / (12 * (4 : ℝ) ^ j) := by
  rw [area_sum_Ico (by positivity) (by omega)]
  push_cast
  field_simp
  ring

private theorem hasSum_inverse_four_pow (d : ℝ) :
    HasSum (fun j : ℕ => 1 / (d * (4 : ℝ) ^ j)) ((1 / d) * (4 / 3)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 < 1)).mul_left (1 / d)
  have heq : (fun j : ℕ => 1 / (d * (4 : ℝ) ^ j)) =
      (fun j : ℕ => (1 / d) * ((1 : ℝ) / 4) ^ j) := by
    funext j
    rw [div_pow, one_pow, ← mul_div_mul_comm, one_mul]
  rw [heq, show (4 / 3 : ℝ) = (1 - 1 / 4)⁻¹ by norm_num]
  exact h

theorem first_blocks_hasSum :
    HasSum (fun j : ℕ => ∑ k ∈ Finset.Ico ((3 : ℕ) * 4 ^ j) (6 * 4 ^ j),
      (1 / (k : ℝ)) * (1 / (k + 1))) (2 / 9) := by
  simp_rw [first_block_area]
  convert hasSum_inverse_four_pow 6 using 1
  norm_num

theorem second_blocks_hasSum :
    HasSum (fun j : ℕ => ∑ k ∈ Finset.Ico ((6 : ℕ) * 4 ^ j) (12 * 4 ^ j),
      (1 / (k : ℝ)) * (1 / (k + 1))) (1 / 9) := by
  simp_rw [second_block_area]
  convert hasSum_inverse_four_pow 12 using 1
  norm_num

theorem mem_standard_lower {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / 2) :
    (x, y) ∈ (Rectangle.mk 1 (1 / 2) (0, 0) 0).toSet := by
  refine ⟨(x, y), ⟨(x, 2 * y), ⟨hx₀, hx₁, by linarith, by linarith⟩, ?_⟩, ?_⟩
  · unfold scale
    ext <;> dsimp <;> ring
  · simp [rigidMotion]

theorem mem_central_upright {x y : ℝ} (hx₀ : 4 / 9 ≤ x) (hx₁ : x ≤ 7 / 9)
    (hy₀ : 1 / 2 ≤ y) (hy₁ : y ≤ 1) :
    (x, y) ∈ (Rectangle.mk (1 / 2) (1 / 3) (7 / 9, 1 / 2) (π / 2 : ℝ)).toSet := by
  refine ⟨(y - 1 / 2, 7 / 9 - x),
    ⟨(2 * (y - 1 / 2), 3 * (7 / 9 - x)),
      ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
  · unfold scale
    ext <;> dsimp <;> ring
  · simp [rigidMotion]

theorem translate_mem {r : Rectangle} {p : ℝ × ℝ} (hp : p ∈ r.toSet) (a b : ℝ) :
    (a + p.1, b + p.2) ∈
      ({r with start := (a + r.start.1, b + r.start.2)} : Rectangle).toSet := by
  rcases hp with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  unfold rigidMotion
  ext <;> dsimp <;> ring

private theorem blocks_disjoint {k i j : ℕ} (hl : 3 * 4^i ≤ k) (hl' : k < 6 * 4^i)
    (hr : 6 * 4^j ≤ k) (hr' : k < 12 * 4^j) : False := by
  by_cases hij : i ≤ j
  · have h : (4 : ℕ)^i ≤ 4^j := Nat.pow_le_pow_right (by decide) hij
    omega
  · have h : (4 : ℕ)^(j+1) ≤ 4^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h
    omega

/-- Cover the half-height strip of width 4/9 with the blocks [3·4^j,6·4^j). -/
def H1 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 ≤ x → x ≤ 2 * (∑' j : ℕ, ∑ k ∈ Finset.Ico ((3 : ℕ) * 4^j) (6 * 4^j),
      (1 / (k : ℝ)) * (1 / (k + 1))) →
    0 ≤ y → y ≤ 1 / 2 → ∃ n j : ℕ, 3 * 4^j ≤ n+1 ∧ n+1 < 6 * 4^j ∧
      (x, y) ∈ (c.rect n).toSet

/-- Cover the half-height strip of width 2/9 with the blocks [6·4^j,12·4^j). -/
def H2 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 ≤ x → x ≤ 2 * (∑' j : ℕ, ∑ k ∈ Finset.Ico ((6 : ℕ) * 4^j) (12 * 4^j),
      (1 / (k : ℝ)) * (1 / (k + 1))) →
    0 ≤ y → y ≤ 1 / 2 → ∃ n j : ℕ, 6 * 4^j ≤ n+1 ∧ n+1 < 12 * 4^j ∧
      (x, y) ∈ (c.rect n).toSet

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_cover_unit_square := by
  intro h1 h2
  classical
  obtain ⟨left, hleft⟩ := h1
  obtain ⟨right, hright⟩ := h2
  have hw₁ : (2 : ℝ) * (∑' j : ℕ, ∑ k ∈ Finset.Ico ((3 : ℕ) * 4^j) (6 * 4^j),
      (1 / (k : ℝ)) * (1 / (k + 1))) = 4/9 := by
    rw [first_blocks_hasSum.tsum_eq]
    norm_num
  have hw₂ : (2 : ℝ) * (∑' j : ℕ, ∑ k ∈ Finset.Ico ((6 : ℕ) * 4^j) (12 * 4^j),
      (1 / (k : ℝ)) * (1 / (k + 1))) = 2/9 := by
    rw [second_blocks_hasSum.tsum_eq]
    norm_num
  rw [hw₁] at hleft
  rw [hw₂] at hright
  let place (n : ℕ) : Rectangle :=
    if n = 0 then ⟨1, 1/2, (0, 0), 0⟩
    else if n = 1 then ⟨1/2, 1/3, (7/9, 1/2), (Real.pi / 2 : ℝ)⟩
    else if ∃ j : ℕ, 3 * 4^j ≤ n+1 ∧ n+1 < 6 * 4^j then
      {left.rect n with start := (0 + (left.rect n).start.1, 1/2 + (left.rect n).start.2)}
    else
      {right.rect n with start := (7/9 + (right.rect n).start.1, 1/2 + (right.rect n).start.2)}
  let c : Configuration := {
    rect := place
    rect_width := by
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [place]
      by_cases hn' : n = 1
      · subst n
        norm_num [place]
      simp only [place, if_neg hn, if_neg hn']
      split <;> first | exact left.rect_width n | exact right.rect_width n
    rect_height := by
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [place]
      by_cases hn' : n = 1
      · subst n
        norm_num [place]
      simp only [place, if_neg hn, if_neg hn']
      split <;> first | exact left.rect_height n | exact right.rect_height n }
  refine ⟨c, ?_⟩
  rintro ⟨x,y⟩ ⟨hx, hx', hy, hy'⟩
  by_cases hbot : y ≤ 1/2
  · exact ⟨0, by simpa [c, place] using mem_standard_lower (x := x) (y := y) hx hx' hy hbot⟩
  by_cases hleftx : x ≤ 4/9
  · obtain ⟨n, j, ha, hb, hm⟩ := hleft x (y-1/2) hx hleftx (by linarith) (by linarith)
    refine ⟨n, ?_⟩
    have he : ∃ i : ℕ, 3 * 4^i ≤ n+1 ∧ n+1 < 6 * 4^i := ⟨j, ha, hb⟩
    have hpow : 0 < (4 : ℕ)^j := by positivity
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    simpa [c, place, h0, h1', he] using translate_mem hm 0 (1/2)
  by_cases hcenterx : x ≤ 7/9
  · exact ⟨1, by simpa [c, place] using mem_central_upright (x := x) (y := y) (by linarith) hcenterx (by linarith) hy'⟩
  obtain ⟨n, j, ha, hb, hm⟩ := hright (x-7/9) (y-1/2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  refine ⟨n, ?_⟩
  have hpow : 0 < (4 : ℕ)^j := by positivity
  have h0 : n ≠ 0 := by omega
  have h1' : n ≠ 1 := by omega
  have he : ¬ ∃ i : ℕ, 3 * 4^i ≤ n+1 ∧ n+1 < 6 * 4^i := by
    rintro ⟨i, hlow, hupp⟩
    exact blocks_disjoint hlow hupp ha hb
  simpa [c, place, h0, h1', he] using translate_mem hm (7/9) (1/2)

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1
