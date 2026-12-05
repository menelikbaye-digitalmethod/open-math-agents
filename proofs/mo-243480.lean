import OMAStatements.S_mo_243480

open OMA.S_mo_243480

private lemma avg_congr : ∀ (n : ℕ) (F G : List Bool → ℝ), (∀ bs, F bs = G bs) → avg n F = avg n G
  | 0, _, _, h => h []
  | n + 1, F, G, h => avg_congr n _ _ (fun bs => by rw [h (true :: bs), h (false :: bs)])

private lemma avg_sub : ∀ (n : ℕ) (F G : List Bool → ℝ),
    avg n (fun bs => F bs - G bs) = avg n F - avg n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    simp only [avg]
    have h : (fun bs => (F (true :: bs) - G (true :: bs) + (F (false :: bs) - G (false :: bs))) / 2) =
        (fun bs => (F (true :: bs) + F (false :: bs)) / 2 - (G (true :: bs) + G (false :: bs)) / 2) := by
      funext bs; ring
    rw [h, avg_sub n]

private lemma avg_div_two : ∀ (n : ℕ) (F : List Bool → ℝ),
    avg n (fun bs => F bs / 2) = avg n F / 2
  | 0, _ => rfl
  | n + 1, F => by
    simp only [avg]
    have h : (fun bs => (F (true :: bs) / 2 + F (false :: bs) / 2) / 2) =
        (fun bs => ((F (true :: bs) + F (false :: bs)) / 2) / 2) := by
      funext bs; ring
    rw [h, avg_div_two n]

private lemma step_ge_one {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ |x|) (b : Bool) :
    1 ≤ |(1 + η) * x + if b then η else -η| := by
  rcases le_abs.mp hx with h | h <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith

private lemma step_gt_one {η x : ℝ} (hη : 0 < η) (hx : 1 < |x|) (b : Bool) :
    1 < |(1 + η) * x + if b then η else -η| := by
  rcases lt_abs.mp hx with h | h <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith

private lemma hasHit_ge_one_iff {η : ℝ} (hη : 0 < η) :
    ∀ bs : List Bool, hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs|
  | [] => by simp [hasHit, endpt]
  | b :: bs => by
    simp only [hasHit, hasHit_ge_one_iff hη bs]
    constructor
    · rintro (h | h)
      · exact h
      · exact step_ge_one hη h b
    · exact Or.inl

private lemma hasHit_eq_one_imp_ge_one {η : ℝ} :
    ∀ bs : List Bool, hasHit (fun x => |x| = 1) η bs → hasHit (fun x => 1 ≤ |x|) η bs
  | [], h => by simp [hasHit] at h
  | b :: bs, h => by
    simp only [hasHit] at h ⊢
    rcases h with h | h
    · exact Or.inl (le_of_eq h.symm)
    · exact Or.inr (hasHit_eq_one_imp_ge_one bs h)

private lemma eq_one_imp_hasHit {η : ℝ} :
    ∀ bs : List Bool, |endpt η bs| = 1 → hasHit (fun x => |x| = 1) η bs
  | [], h => by simp [endpt] at h
  | _ :: _, h => Or.inl h

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · simp only [boundary, avg]
    rw [← avg_div_two n, ← avg_sub n]
    refine avg_congr n _ _ fun bs => ?_
    simp only [List.tail_cons]
    by_cases hH : hasHit (fun x => |x| = 1) η bs
    · have hge : 1 ≤ |endpt η bs| :=
        (hasHit_ge_one_iff hη bs).mp (hasHit_eq_one_imp_ge_one bs hH)
      have hlhs :
          (indicator (|endpt η (true :: bs)| = 1 ∧ ¬hasHit (fun x => |x| = 1) η bs) +
           indicator (|endpt η (false :: bs)| = 1 ∧ ¬hasHit (fun x => |x| = 1) η bs)) / 2 = 0 := by
        simp [indicator, hH]
      rw [hlhs]
      rcases lt_or_eq_of_le hge with hgt | heq
      · have h1 : |endpt η (true :: bs)| ≠ 1 := ne_of_gt (step_gt_one hη hgt true)
        have h2 : |endpt η (false :: bs)| ≠ 1 := ne_of_gt (step_gt_one hη hgt false)
        have h3 : |endpt η bs| ≠ 1 := ne_of_gt hgt
        simp [indicator, h1, h2, h3]
      · have heq' : |endpt η bs| = 1 := heq.symm
        rcases eq_or_eq_neg_of_abs_eq heq' with h1 | h1
        · have ht : |endpt η (true :: bs)| ≠ 1 := by
            simp only [endpt, h1, ↓reduceIte]
            rw [abs_of_pos (by linarith)]
            linarith
          have hf : |endpt η (false :: bs)| = 1 := by
            simp only [endpt, h1, Bool.false_eq_true, ↓reduceIte]
            rw [abs_of_pos (by linarith)]
            linarith
          simp [indicator, ht, hf, heq']
        · have ht : |endpt η (true :: bs)| = 1 := by
            simp only [endpt, h1, ↓reduceIte]
            rw [abs_of_neg (by linarith)]
            linarith
          have hf : |endpt η (false :: bs)| ≠ 1 := by
            simp only [endpt, h1, Bool.false_eq_true, ↓reduceIte]
            rw [abs_of_neg (by linarith)]
            linarith
          simp [indicator, ht, hf, heq']
    · have hne : |endpt η bs| ≠ 1 := fun h => hH (eq_one_imp_hasHit bs h)
      simp [indicator, hH, hne]
  · refine avg_congr n _ _ fun bs => ?_
    simp [hasHit_ge_one_iff hη bs]
