import OMAStatements.S_arxiv_1905_06030

open scoped BigOperators InnerProductSpace

namespace OMA.S_arxiv_1905_06030

theorem energy_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (Ω : Set E) (η : ℝ) (N : ℕ) (w q : ℕ → E)
    (hF : monotoneOperator F) (hη : 0 < η) (hp : relaxedPath F Ω η N w q)
    (z : E) (hz : z ∈ Ω) (k : ℕ) (hk : k ≤ N) :
    2 * η * ⟪q k - z, F z⟫_ℝ ≤
      ‖w k - z‖ ^ 2 - ‖w (k + 1) - z‖ ^ 2 - η * (2 - η) * ‖w k - q k‖ ^ 2 := by
  have hm := hF (q k) z
  rw [inner_sub_right] at hm
  have hVI := (hp k hk).2.1 z hz
  rw [show z - q k = -(q k - z) by abel, inner_neg_left, inner_add_right,
    inner_sub_right] at hVI
  let r := w k - q k
  have hgap : ⟪q k - z, F z⟫_ℝ ≤ ⟪q k - z, r⟫_ℝ := by
    dsimp [r]
    rw [inner_sub_right]
    linarith
  have hw : w (k + 1) - z = (w k - z) - η • r := by
    rw [(hp k hk).2.2]
    dsimp [r]
    module
  have hinner : ⟪w k - z, r⟫_ℝ = ⟪q k - z, r⟫_ℝ + ‖r‖ ^ 2 := by
    rw [show w k - z = (q k - z) + r by dsimp [r]; abel, inner_add_left,
      real_inner_self_eq_norm_sq]
  rw [hw, norm_sub_sq_real (w k - z) (η • r), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, hinner]
  change _ ≤ _ - _ - η * (2 - η) * ‖r‖ ^ 2
  have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * η by positivity)
  linarith

theorem norm_sum_sq {E : Type} [NormedAddCommGroup E]
    (r : ℕ → E) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, r k‖ ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, ‖r k‖ ^ 2 := by
  calc
    _ ≤ (∑ k ∈ Finset.range n, ‖r k‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun _ => (1 : ℝ)) (fun k => ‖r k‖))

theorem inner_average {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (q : ℕ → E) (z v : E) :
    ((N : ℝ) + 1) * ⟪average N q - z, v⟫_ℝ =
      ∑ k ∈ Finset.range (N + 1), ⟪q k - z, v⟫_ℝ := by
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  rw [← real_inner_smul_left, ← sum_inner]
  congr 1
  simp only [average, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ]

theorem sharp_upper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (Ω : Set E) (η : ℝ) (N : ℕ) (w q : ℕ → E)
    (hF : monotoneOperator F) (hη : 0 < η) (hη' : η < 2)
    (hp : relaxedPath F Ω η N w q) (z : E) (hz : z ∈ Ω) :
    ⟪average N q - z, F z⟫_ℝ ≤ ‖z - w 0‖ ^ 2 / (2 * (η * (N : ℝ) + 2)) := by
  let r := fun k => w k - q k
  let s := ∑ k ∈ Finset.range (N + 1), ‖r k‖ ^ 2
  let M : ℝ := (N : ℝ) + 1
  let b := η * M
  let c := 2 - η
  let A := ‖w (N + 1) - z‖
  let B := ‖w 0 - w (N + 1)‖
  let D := ‖w 0 - z‖
  let g := ⟪average N q - z, F z⟫_ℝ
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : 0 < b := mul_pos hη hM
  have hc : 0 < c := sub_pos.mpr hη'
  have hsum := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k hk =>
    energy_step F Ω η N w q hF hη hp z hz k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htelescope := Finset.sum_range_sub' (fun k => ‖w k - z‖ ^ 2) (N + 1)
  rw [← Finset.sum_sub_distrib, htelescope, ← inner_average] at hsum
  have htel : 2 * b * g ≤ D ^ 2 - A ^ 2 - η * c * s := by
    dsimp [b, M, g, D, A, c, s, r]
    linarith
  have hdisp : w 0 - w (N + 1) = η • ∑ k ∈ Finset.range (N + 1), r k := by
    rw [← Finset.sum_range_sub' w (N + 1), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [(hp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2]
    dsimp [r]
    module
  have hB : B ^ 2 ≤ η * b * s := by
    dsimp [B]
    rw [hdisp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simpa [b, M, s, Nat.cast_succ, pow_two, mul_assoc] using
      (mul_le_mul_of_nonneg_left (norm_sum_sq r (N + 1)) (sq_nonneg η))
  have htri : D ≤ A + B := by
    simpa only [D, A, B, dist_eq_norm, add_comm] using
      dist_triangle (w 0) (w (N + 1)) z
  have htriSq : D ^ 2 ≤ (A + B) ^ 2 := by
    gcongr
  have hweighted : b * c * D ^ 2 ≤ (b + c) * (b * A ^ 2 + c * B ^ 2) := by
    refine (mul_le_mul_of_nonneg_left htriSq (mul_nonneg hb.le hc.le)).trans ?_
    nlinarith only [sq_nonneg (b * A - c * B)]
  have hreplace : (b + c) * (b * A ^ 2 + c * B ^ 2) ≤
      b * ((b + c) * (A ^ 2 + η * c * s)) := by
    have hscaled := mul_le_mul_of_nonneg_left hB (mul_nonneg (add_nonneg hb.le hc.le) hc.le)
    linarith
  have hbudget : c * D ^ 2 ≤ (b + c) * (A ^ 2 + η * c * s) := by
    apply le_of_mul_le_mul_left _ hb
    simpa [mul_assoc] using hweighted.trans hreplace
  have hfinal : 2 * (b + c) * g ≤ D ^ 2 := by
    apply le_of_mul_le_mul_left _ hb
    have hscaled := mul_le_mul_of_nonneg_left htel (add_nonneg hb.le hc.le)
    linarith
  have heq : b + c = η * (N : ℝ) + 2 := by dsimp [b, M, c]; ring
  rw [show ‖z - w 0‖ = D by exact norm_sub_rev _ _]
  apply (le_div_iff₀ (show 0 < 2 * (η * (N : ℝ) + 2) by positivity)).2
  rw [← heq]
  linarith

theorem sharp_witness (η : ℝ) (N : ℕ) (hη : 0 < η) :
    ∃ (F : ℝ → ℝ) (w q : ℕ → ℝ) (z : ℝ),
      Continuous F ∧ monotoneOperator F ∧ F 0 = 0 ∧
      relaxedPath F Set.univ η N w q ∧ z ≠ w 0 ∧
      ⟪average N q - z, F z⟫_ℝ = ‖z - w 0‖ ^ 2 / (2 * (η * (N : ℝ) + 2)) := by
  let f := fun x : ℝ => min 1 (max (-1) x)
  let w := fun k : ℕ => η * (N : ℝ) + 4 - η * (k : ℝ)
  let q := fun k : ℕ => w k - 1
  have hF : Monotone f := monotone_const.min (monotone_const.max monotone_id)
  have hf (x : ℝ) (hx : 1 ≤ x) : f x = 1 := by
    dsimp [f]
    rw [max_eq_right (by linarith), min_eq_left hx]
  refine ⟨f, w, q, 2, continuous_const.min (continuous_const.max continuous_id),
    ?_, by norm_num [f], ?_, ?_, ?_⟩
  · intro x z
    simpa [Real.inner_apply] using
      (hF.monovary monotone_id).sub_mul_sub_nonneg z x
  · intro k hk
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hval : f (q k) = 1 := hf _ (by
      dsimp [q, w]
      linarith [mul_le_mul_of_nonneg_left hk' hη.le])
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · intro z _
      rw [hval, show 1 + (q k - w k) = 0 by dsimp [q]; ring, inner_zero_right]
    · dsimp [w, q]
      rw [Nat.cast_succ]
      ring
  · dsimp [w]
    push_cast
    linarith [mul_nonneg hη.le (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  · have hNat := Finset.sum_range_id_mul_two (N + 1)
    rw [Nat.add_sub_cancel] at hNat
    have hSum := congrArg (fun m : ℕ => (m : ℝ)) hNat
    push_cast at hSum
    have havg : average N q = η * (N : ℝ) / 2 + 3 := by
      unfold average
      rw [smul_eq_mul]
      have hq k : q k = (η * (N : ℝ) + 3) - η * (k : ℝ) := by dsimp [q, w]; ring
      simp only [hq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_succ, ← Finset.mul_sum]
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      linear_combination -η * hSum
    rw [havg, hf 2 (by norm_num), Real.inner_apply, Real.norm_eq_abs, sq_abs]
    simp only [w, Nat.cast_zero, mul_zero, sub_zero]
    have hpos : 0 < η * (N : ℝ) + 2 := by positivity
    field_simp [hpos.ne']
    <;> ring

end OMA.S_arxiv_1905_06030

open OMA.S_arxiv_1905_06030

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06030.main := by
  constructor
  · intro E _ _ F Ω η N w q _ hF _ _ _ hη hη' _ hp z hz
    exact sharp_upper F Ω η N w q hF hη hη' hp z hz
  · intro η N hη _ _
    exact sharp_witness η N hη
