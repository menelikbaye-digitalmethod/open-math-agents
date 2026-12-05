import OMAStatements.S_mo_365609

namespace OMA.S_mo_365609_Proof

open OMA.S_mo_365609

private noncomputable def pts : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![(1 : ℝ) / 4]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1]

private lemma dist_toLp1 (a b : ℝ) :
    dist (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![b]) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma dist_pts_01 : dist (pts 0) (pts 1) = 1 / 4 := by
  dsimp [pts]; rw [dist_toLp1]; norm_num
private lemma dist_pts_02 : dist (pts 0) (pts 2) = 1 := by
  dsimp [pts]; rw [dist_toLp1]; norm_num
private lemma dist_pts_12 : dist (pts 1) (pts 2) = 3 / 4 := by
  dsimp [pts]; rw [dist_toLp1]; norm_num
private lemma dist_pts_10 : dist (pts 1) (pts 0) = 1 / 4 := by
  rw [dist_comm]; exact dist_pts_01
private lemma dist_pts_20 : dist (pts 2) (pts 0) = 1 := by
  rw [dist_comm]; exact dist_pts_02
private lemma dist_pts_21 : dist (pts 2) (pts 1) = 3 / 4 := by
  rw [dist_comm]; exact dist_pts_12

private lemma pts_inj : Function.Injective pts := by
  intro i j hij
  have h0 : dist (pts i) (pts j) = 0 := by rw [hij, dist_self]
  fin_cases i <;> fin_cases j <;> simp [pts, dist_toLp1] at h0 ⊢ <;> norm_num at h0

private lemma pts_le_one (i j : Fin 3) : dist (pts i) (pts j) ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [pts, dist_toLp1] <;> norm_num

private lemma score_eq_eval (p : Equiv.Perm (Fin 3)) :
    score pts p =
      if (p 0 < p 1 ∧ p 1 < p 2) ∨ (p 1 < p 0 ∧ p 0 < p 2) then 3 / 4
      else if (p 1 < p 2 ∧ p 2 < p 0) ∨ (p 2 < p 1 ∧ p 1 < p 0) then 1 / 4
      else 0 := by
  unfold score tripleScore
  simp only [Fin.sum_univ_three]
  rw [dist_pts_01, dist_pts_02, dist_pts_12, dist_pts_10, dist_pts_20, dist_pts_21]
  have h01 : p 0 ≠ p 1 := fun h => by have := p.injective h; omega
  have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
  have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
  generalize p 0 = a at h01 h02 ⊢
  generalize p 1 = b at h01 h12 ⊢
  generalize p 2 = c at h02 h12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> norm_num

private lemma score_one : score pts (1 : Equiv.Perm (Fin 3)) = 3 / 4 := by
  rw [score_eq_eval]
  simp

private lemma score_le_one (q : Equiv.Perm (Fin 3)) :
    score pts q ≤ score pts (1 : Equiv.Perm (Fin 3)) := by
  rw [score_one, score_eq_eval]
  split_ifs <;> norm_num

private def p012 : Equiv.Perm (Fin 3) := 1
private def p021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def p201 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def p102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def p120 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
private def p210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma perm_eq_of_vals (p q : Equiv.Perm (Fin 3))
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext x
  fin_cases x <;> simp [h0, h1, h2]

private lemma filter_01_eq :
    Finset.univ.filter (fun p : Equiv.Perm (Fin 3) => p 0 < p 1) = {p012, p021, p201} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h01
    have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
    have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
    generalize ha : p 0 = a at h01 h02
    generalize hb : p 1 = b at h01 h12
    generalize hc : p 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at h01 h02 h12; omega)
      | (left; exact perm_eq_of_vals p p012 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
      | (right; left; exact perm_eq_of_vals p p021 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
      | (right; right; exact perm_eq_of_vals p p201 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
  · rintro (rfl | rfl | rfl) <;> decide

private lemma filter_10_eq :
    Finset.univ.filter (fun p : Equiv.Perm (Fin 3) => p 1 < p 0) = {p102, p120, p210} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h10
    have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
    have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
    generalize ha : p 0 = a at h10 h02
    generalize hb : p 1 = b at h10 h12
    generalize hc : p 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at h10 h02 h12; omega)
      | (left; exact perm_eq_of_vals p p102 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
      | (right; left; exact perm_eq_of_vals p p120 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
      | (right; right; exact perm_eq_of_vals p p210 (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide))
  · rintro (rfl | rfl | rfl) <;> decide

private lemma score_p012 : score pts p012 = 3 / 4 := score_one
private lemma score_p021 : score pts p021 = 0 := by
  rw [score_eq_eval]
  have h0 : p021 0 = 0 := by decide
  have h1 : p021 1 = 2 := by decide
  have h2 : p021 2 = 1 := by decide
  rw [h0, h1, h2]; simp [Fin.lt_def]
private lemma score_p201 : score pts p201 = 0 := by
  rw [score_eq_eval]
  have h0 : p201 0 = 1 := by decide
  have h1 : p201 1 = 2 := by decide
  have h2 : p201 2 = 0 := by decide
  rw [h0, h1, h2]; simp [Fin.lt_def]
private lemma score_p102 : score pts p102 = 3 / 4 := by
  rw [score_eq_eval]
  have h0 : p102 0 = 1 := by decide
  have h1 : p102 1 = 0 := by decide
  have h2 : p102 2 = 2 := by decide
  rw [h0, h1, h2]; simp [Fin.lt_def]
private lemma score_p120 : score pts p120 = 1 / 4 := by
  rw [score_eq_eval]
  have h0 : p120 0 = 2 := by decide
  have h1 : p120 1 = 0 := by decide
  have h2 : p120 2 = 1 := by decide
  rw [h0, h1, h2]; simp [Fin.lt_def]
private lemma score_p210 : score pts p210 = 1 / 4 := by
  rw [score_eq_eval]
  have h0 : p210 0 = 2 := by decide
  have h1 : p210 1 = 1 := by decide
  have h2 : p210 2 = 0 := by decide
  rw [h0, h1, h2]; simp [Fin.lt_def]

private lemma meanBefore_01_lt_10 :
    meanBefore (score pts) 0 1 < meanBefore (score pts) 1 0 := by
  unfold meanBefore preceding
  rw [filter_01_eq, filter_10_eq]
  have hne01 : p012 ≠ p021 := by decide
  have hne02 : p012 ≠ p201 := by decide
  have hne12 : p021 ≠ p201 := by decide
  have hne34 : p102 ≠ p120 := by decide
  have hne35 : p102 ≠ p210 := by decide
  have hne45 : p120 ≠ p210 := by decide
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton]
  rw [Finset.sum_insert (by simp [hne34, hne35]), Finset.sum_insert (by simp [hne45]),
    Finset.sum_singleton]
  rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
    Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  rw [Finset.card_insert_of_notMem (by simp [hne34, hne35]),
    Finset.card_insert_of_notMem (by simp [hne45]), Finset.card_singleton]
  rw [score_p012, score_p021, score_p201, score_p102, score_p120, score_p210]
  norm_num

theorem disproof :
    ¬ (∀ (d n : ℕ) (points : Fin n → EuclideanSpace ℝ (Fin d)),
        Function.Injective points → (∀ i j, dist (points i) (points j) ≤ 1) →
        (∃ i j, dist (points i) (points j) = 1) →
        ∀ p : Equiv.Perm (Fin n), (∀ q, score points q ≤ score points p) →
        ∀ i j, p i < p j → meanBefore (score points) j i ≤ meanBefore (score points) i j) := by
  intro h
  have hle := h 1 3 pts pts_inj pts_le_one ⟨0, 2, dist_pts_02⟩ 1 score_le_one 0 1 (by decide)
  linarith [meanBefore_01_lt_10]

end OMA.S_mo_365609_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := OMA.S_mo_365609_Proof.disproof
