import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3
import Mathlib

namespace OMA.Helpers

open EuclideanGeometry
open scoped Classical

/-- Any subset of a line through two points is collinear. -/
lemma e101w_collinear_of_subset_line {A : Set ℝ²} {x y : ℝ²}
    (hA : A ⊆ (line[ℝ, x, y] : Set ℝ²)) : Collinear ℝ A := by
  have h2 : Collinear ℝ ({x, y} : Set ℝ²) := collinear_pair ℝ x y
  unfold Collinear at h2 ⊢
  have hle : vectorSpan ℝ A ≤ vectorSpan ℝ ({x, y} : Set ℝ²) := by
    have h3 := vectorSpan_mono ℝ hA
    have h4 : vectorSpan ℝ ((line[ℝ, x, y] : AffineSubspace ℝ ℝ²) : Set ℝ²)
        = vectorSpan ℝ ({x, y} : Set ℝ²) := by
      rw [← AffineSubspace.direction, direction_affineSpan]
    rw [h4] at h3
    exact h3
  exact le_trans (Submodule.rank_mono hle) h2

/-- At most four points of `S` lie on any line through two points. -/
lemma e101w_line_card_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x y : ℝ²) :
    (S.filter (fun q => q ∈ line[ℝ, x, y])).card ≤ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
  apply hS (F : Set ℝ²)
  · intro z hz
    have := hF hz
    simp only [Finset.mem_filter] at this
    exact_mod_cast this.1
  · exact F.finite_toSet
  · rw [Set.ncard_coe_finset]; exact hFc
  · apply e101w_collinear_of_subset_line (x := x) (y := y)
    intro z hz
    have := hF hz
    simp only [Finset.mem_filter] at this
    exact this.2

/-- The neighbours of `p`: points of `S` joined to `p` by a four-point line. -/
noncomputable def e101wNb (S : Finset ℝ²) (p : ℝ²) : Finset ℝ² :=
  S.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))

/-- Good focal triangles for a point `p`. -/
def e101wGood (S : Set ℝ²) (t : ℝ² × ℝ² × ℝ²) (p : ℝ²) : Prop :=
  ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²) ∧
    (p ∉ line[ℝ, t.1, t.2.1] ∧ p ∉ line[ℝ, t.2.1, t.2.2] ∧ p ∉ line[ℝ, t.2.2, t.1] ∧
      line[ℝ, t.1, p] ∈ linesWithPointsFor 4 S ∧
      line[ℝ, t.2.1, p] ∈ linesWithPointsFor 4 S ∧
      line[ℝ, t.2.2, p] ∈ linesWithPointsFor 4 S)

/-- The number of lines in `A` is at most the number of neighbours. -/
lemma e101w_card_A_le (S : Finset ℝ²) (p : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ (e101wNb S p).card := by
  have hsub : A ⊆ (e101wNb S p).image (fun q => line[ℝ, q, p]) := by
    intro L hL
    obtain ⟨hpL, hL4⟩ := hA L hL
    have hL4' := hL4
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := hL4
    have key : ∃ q ∈ S, q ≠ p ∧ q ∈ line[ℝ, a, b] := by
      by_cases hap : a = p
      · exact ⟨b, hb, fun h => hab (hap.trans h.symm), right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨a, ha, hap, left_mem_affineSpan_pair _ _ _⟩
    obtain ⟨q, hqS, hqp, hqL⟩ := key
    have heq : line[ℝ, q, p] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hqL hpL hqp
    rw [Finset.mem_image]
    refine ⟨q, ?_, heq⟩
    simp only [e101wNb, Finset.mem_filter]
    exact ⟨hqS, hqp, heq ▸ hL4'⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Removing the points on one line costs at most four. -/
lemma e101w_filter_not_line (S Q : Finset ℝ²) (hQ : Q ⊆ S)
    (hS : NonCollinearFor 5 (S : Set ℝ²)) (x y : ℝ²) :
    Q.card ≤ (Q.filter (fun q => q ∉ line[ℝ, x, y])).card + 4 := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Q) (fun q => q ∈ line[ℝ, x, y])
  have h2 : (Q.filter (fun q => q ∈ line[ℝ, x, y])).card ≤ 4 :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hQ))
      (e101w_line_card_le S hS x y)
  omega

lemma e101w_filter_not_three (S Q : Finset ℝ²) (hQ : Q ⊆ S)
    (hS : NonCollinearFor 5 (S : Set ℝ²)) (x1 y1 x2 y2 x3 y3 : ℝ²) :
    Q.card ≤ (Q.filter (fun q => q ∉ line[ℝ, x1, y1] ∧ q ∉ line[ℝ, x2, y2] ∧
      q ∉ line[ℝ, x3, y3])).card + 12 := by
  have e : Q.filter (fun q => q ∉ line[ℝ, x1, y1] ∧ q ∉ line[ℝ, x2, y2] ∧
      q ∉ line[ℝ, x3, y3]) = ((Q.filter (fun q => q ∉ line[ℝ, x1, y1])).filter
        (fun q => q ∉ line[ℝ, x2, y2])).filter (fun q => q ∉ line[ℝ, x3, y3]) := by
    ext z; simp [and_assoc]
  rw [e]
  have a1 := e101w_filter_not_line S Q hQ hS x1 y1
  have a2 := e101w_filter_not_line S (Q.filter (fun q => q ∉ line[ℝ, x1, y1]))
    ((Finset.filter_subset _ _).trans hQ) hS x2 y2
  have a3 := e101w_filter_not_line S ((Q.filter (fun q => q ∉ line[ℝ, x1, y1])).filter
    (fun q => q ∉ line[ℝ, x2, y2]))
    (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hQ) hS x3 y3
  omega

/-- Pointwise lower bound on the number of good triangles. -/
lemma e101w_good_card (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (p : ℝ²) :
    (e101wNb S p).card * ((e101wNb S p).card - 4) * ((e101wNb S p).card - 12) ≤
      ((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card := by
  set Q := e101wNb S p with hQdef
  have hQS : Q ⊆ S := Finset.filter_subset _ _
  have hQmem : ∀ q ∈ Q, q ∈ S ∧ q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro q hq
    simpa [hQdef, e101wNb] using hq
  let R1 : ℝ² → Finset ℝ² := fun a => Q.filter (fun q => q ∉ line[ℝ, a, p])
  let R2 : ℝ² → ℝ² → Finset ℝ² := fun a b =>
    Q.filter (fun q => q ∉ line[ℝ, a, p] ∧ q ∉ line[ℝ, b, p] ∧ q ∉ line[ℝ, a, b])
  let U : Finset (ℝ² × ℝ² × ℝ²) :=
    Q.sigma (fun a => (R1 a).sigma (fun b => R2 a b)) |>.image
      (fun x => (x.1, x.2.1, x.2.2))
  have hsub : U ⊆ (S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p) := by
    intro t ht
    simp only [U, Finset.mem_image, Finset.mem_sigma] at ht
    obtain ⟨⟨a, b, c⟩, ⟨haQ, hbR, hcR⟩, rfl⟩ := ht
    simp only [R1, R2, Finset.mem_filter] at hbR hcR
    obtain ⟨hbQ, hb1⟩ := hbR
    obtain ⟨hcQ, hc1, hc2, hc3⟩ := hcR
    obtain ⟨haS, hap, ha4⟩ := hQmem a haQ
    obtain ⟨hbS, hbp, hb4⟩ := hQmem b hbQ
    obtain ⟨hcS, hcp, hc4⟩ := hQmem c hcQ
    have hab : a ≠ b := by
      rintro rfl; exact hb1 (left_mem_affineSpan_pair _ _ _)
    have hac : a ≠ c := by
      rintro rfl; exact hc1 (left_mem_affineSpan_pair _ _ _)
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨haS, hbS, hcS⟩, ?_, ?_, ?_, ?_, ha4, hb4, hc4⟩
    · intro hcol
      apply hc3
      exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
    · intro hp
      apply hb1
      have := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ a b) hp hap
      rw [this]; exact right_mem_affineSpan_pair _ _ _
    · intro hp
      apply hc2
      have := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ b c) hp hbp
      rw [this]; exact right_mem_affineSpan_pair _ _ _
    · intro hp
      apply hc1
      have := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (right_mem_affineSpan_pair ℝ c a) hp hap
      rw [this]; exact left_mem_affineSpan_pair _ _ _
  have hUcard : U.card = ∑ a ∈ Q, ∑ b ∈ R1 a, (R2 a b).card := by
    simp only [U]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_sigma]
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  have hlow : Q.card * (Q.card - 4) * (Q.card - 12) ≤ ∑ a ∈ Q, ∑ b ∈ R1 a, (R2 a b).card := by
    have h1 : ∀ a ∈ Q, (Q.card - 4) * (Q.card - 12) ≤ ∑ b ∈ R1 a, (R2 a b).card := by
      intro a _
      have hR1 : Q.card - 4 ≤ (R1 a).card := by
        have := e101w_filter_not_line S Q hQS hS a p
        simp only [R1]; omega
      have h2 : ∀ b ∈ R1 a, Q.card - 12 ≤ (R2 a b).card := by
        intro b _
        have := e101w_filter_not_three S Q hQS hS a p b p a b
        simp only [R2]; omega
      calc (Q.card - 4) * (Q.card - 12) ≤ (R1 a).card * (Q.card - 12) :=
            Nat.mul_le_mul_right _ hR1
        _ = ∑ b ∈ R1 a, (Q.card - 12) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ R1 a, (R2 a b).card := Finset.sum_le_sum h2
    calc Q.card * (Q.card - 4) * (Q.card - 12) = ∑ a ∈ Q, (Q.card - 4) * (Q.card - 12) := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum h1
  rw [← hUcard] at hlow
  exact le_trans hlow (Finset.card_le_card hsub)

/-- Double counting identity. -/
lemma e101w_double_count (S T : Finset ℝ²) :
    ∑ p ∈ T, ((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card =
      ∑ t ∈ S ×ˢ S ×ˢ S, (T.filter (fun p => e101wGood (S : Set ℝ²) t p)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Real arithmetic: `m (m-4) (m-12) ≥ m^3 / 8` once `m ≥ 24`. -/
lemma e101w_cube (m : ℕ) (hm : 24 ≤ m) :
    ((m : ℝ) ^ 3) / 8 ≤ ((m * (m - 4) * (m - 12) : ℕ) : ℝ) := by
  have h4 : ((m - 4 : ℕ) : ℝ) = (m : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h12 : ((m - 12 : ℕ) : ℝ) = (m : ℝ) - 12 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  push_cast [Nat.cast_mul]
  rw [h4, h12]
  have hm' : (24 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ m - 24),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ m))
      (by linarith : (0:ℝ) ≤ m - 24)]

end OMA.Helpers

open EuclideanGeometry OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3.H1 := by
  intro τ hτ
  refine ⟨τ ^ 4 / 8, by positivity, ⌈24 / τ⌉₊ + 1, ?_⟩
  intro S T hN hTS hS hT hdeg
  classical
  set n := S.card with hn
  have hn24 : (24 : ℝ) ≤ τ * n := by
    have h1 : (24 / τ : ℝ) ≤ n := by
      have := Nat.le_ceil (24 / τ)
      have h2 : ((⌈24 / τ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
      push_cast at h2
      linarith
    rw [div_le_iff₀ hτ] at h1
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0:ℝ) < τ * n := by linarith
    by_contra h
    push Not at h
    nlinarith
  -- pointwise bound
  have hpt : ∀ p ∈ T, (τ * n) ^ 3 / 8 ≤
      (((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card : ℝ) := by
    intro p hp
    obtain ⟨A, hAc, hA⟩ := hdeg p hp
    have hm : τ * n ≤ ((e101wNb S p).card : ℝ) :=
      le_trans hAc (by exact_mod_cast e101w_card_A_le S p A hA)
    have hm24 : 24 ≤ (e101wNb S p).card := by
      have : (24 : ℝ) ≤ (e101wNb S p).card := le_trans hn24 hm
      exact_mod_cast this
    have hc := e101w_cube _ hm24
    have hg := e101w_good_card S hS p
    have hg' : (((e101wNb S p).card * ((e101wNb S p).card - 4) *
        ((e101wNb S p).card - 12) : ℕ) : ℝ) ≤
        (((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card : ℝ) := by
      exact_mod_cast hg
    have hpow : (τ * n) ^ 3 ≤ ((e101wNb S p).card : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hm 3
    linarith
  have hsum : (T.card : ℝ) * ((τ * n) ^ 3 / 8) ≤
      ∑ p ∈ T, (((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card : ℝ) := by
    have := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hdc : ∑ p ∈ T, (((S ×ˢ S ×ˢ S).filter (fun t => e101wGood (S : Set ℝ²) t p)).card : ℝ)
      = ∑ t ∈ S ×ˢ S ×ˢ S, ((T.filter (fun p => e101wGood (S : Set ℝ²) t p)).card : ℝ) := by
    exact_mod_cast e101w_double_count S T
  have hSne : (S ×ˢ S ×ˢ S).Nonempty := by
    have : 0 < S.card := by exact_mod_cast hnpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨(x, x, x), by simp [hx]⟩
  have hconst : ∑ t ∈ S ×ˢ S ×ˢ S, (τ ^ 4 / 8 * n : ℝ) ≤
      ∑ t ∈ S ×ˢ S ×ˢ S, ((T.filter (fun p => e101wGood (S : Set ℝ²) t p)).card : ℝ) := by
    rw [Finset.sum_const, Finset.card_product, Finset.card_product, ← hdc]
    refine le_trans ?_ hsum
    rw [nsmul_eq_mul]
    push_cast
    rw [← hn]
    have hT' : τ * n ≤ (T.card : ℝ) := hT
    have h0 : (0 : ℝ) ≤ (τ * n) ^ 3 / 8 := by positivity
    calc (n : ℝ) * (n * n) * (τ ^ 4 / 8 * n) = (τ * n) * ((τ * n) ^ 3 / 8) := by ring
      _ ≤ (T.card : ℝ) * ((τ * n) ^ 3 / 8) := mul_le_mul_of_nonneg_right hT' h0
  obtain ⟨t, htS, ht⟩ := Finset.exists_le_of_sum_le hSne hconst
  obtain ⟨q1, q2, q3⟩ := t
  simp only [Finset.mem_product] at htS
  obtain ⟨h1, h2, h3⟩ := htS
  have hWpos : 0 < (T.filter (fun p => e101wGood (S : Set ℝ²) (q1, q2, q3) p)).card := by
    have : (0 : ℝ) < τ ^ 4 / 8 * n := by positivity
    exact_mod_cast lt_of_lt_of_le this ht
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hWpos
  have hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) := (Finset.mem_filter.mp hp0).2.1
  refine ⟨q1, q2, q3, h1, h2, h3, hnc,
    T.filter (fun p => e101wGood (S : Set ℝ²) (q1, q2, q3) p),
    Finset.filter_subset _ _, ht, ?_⟩
  intro p hp
  exact (Finset.mem_filter.mp hp).2.2
-- Re-run after the statement or reduction merged upstream.
