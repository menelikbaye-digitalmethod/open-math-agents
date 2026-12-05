import FormalConjectures.Mathoverflow.«10799»

/-! Shorter proof of the discrete isoperimetric inequality via induction on the
logarithmic form `p * I * log p ≤ M * log M`. -/

open Finset Real Mathoverflow10799

theorem OMA.solution : type_of% @Mathoverflow10799.discrete_isoperimetric_inequality := by
  classical
  intro n p hp h1 F hF
  let w (U S : Finset (Fin n)) : ℝ := p ^ S.card * (1 - p) ^ (U.card - S.card)
  let M (U : Finset (Fin n)) (P : Finset (Fin n) → Prop) : ℝ :=
    ∑ S ∈ U.powerset, if P S then w U S else 0
  let I (U : Finset (Fin n)) (P : Finset (Fin n) → Prop) : ℝ :=
    ∑ S ∈ U.powerset, w U S * ∑ i ∈ U, if Xor (P S) (P (symmDiff S {i})) then (1 : ℝ) else 0
  have hkl {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (1 - p) * (a * log a) + p * (b * log b) + p * (b - a) * log p ≤
        ((1 - p) * a + p * b) * log ((1 - p) * a + p * b) := by
    rcases ha.eq_or_lt with rfl | ha'
    · rcases hab.eq_or_lt with rfl | hb
      · simp
      · simp only [mul_zero, zero_add, sub_zero, log_zero, log_mul hp.ne' hb.ne']; ring_nf; rfl
    · have hb := ha'.trans_le hab
      set m := (1 - p) * a + p * b
      have hc : (1 - p) * log a + p * log b ≤ log m := by
        simpa using strictConcaveOn_log_Ioi.concaveOn.2 ha' hb (by linarith : 0 ≤ 1 - p) hp.le (by ring)
      have hq : log p + log b ≤ log m := by
        rw [← log_mul hp.ne' hb.ne']; exact log_le_log (by positivity) (by nlinarith)
      nlinarith [mul_nonneg ha (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hq)]
  have hw {U S} : 0 ≤ w U S := mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)
  have hmain (U : Finset (Fin n)) :
      ∀ P : Finset (Fin n) → Prop, (∀ S T, P S → S ⊆ T → P T) →
        p * I U P * log p ≤ M U P * log (M U P) := by
    induction U using Finset.induction_on with
    | empty =>
      intro P _
      simp only [M, I, powerset_empty, sum_singleton, sum_empty, mul_zero, zero_mul]
      split_ifs <;> simp [w]
    | @insert a U ha ih =>
      intro P hP
      have w0 {S} (hS : S ⊆ U) : w (insert a U) S = (1 - p) * w U S := by
        have := card_le_card hS
        simp only [w, card_insert_of_notMem ha, show U.card + 1 - S.card = U.card - S.card + 1 by omega, pow_succ]
        ring
      have w1 {S} (hS : S ⊆ U) : w (insert a U) (insert a S) = p * w U S := by
        simp only [w, card_insert_of_notMem ha, card_insert_of_notMem fun h => ha (hS h),
          pow_succ, show U.card + 1 - (S.card + 1) = U.card - S.card by omega]
        ring
      have hM : M (insert a U) P = (1 - p) * M U P + p * M U (fun S => P (insert a S)) := by
        simp only [M, sum_powerset_insert ha, mul_sum]
        congr 1 <;> refine sum_congr rfl fun S hS => ?_ <;> rw [mem_powerset] at hS
        · rw [w0 hS]; split_ifs <;> ring
        · rw [w1 hS]; split_ifs <;> ring
      have hI : I (insert a U) P = (1 - p) * I U P + p * I U (fun S => P (insert a S)) +
          (M U (fun S => P (insert a S)) - M U P) := by
        simp only [I, M, sum_powerset_insert ha]
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun S hS => ?_
        rw [mem_powerset] at hS
        have haS : a ∉ S := fun h => ha (hS h)
        have hsd1 : symmDiff S {a} = insert a S := by
          simpa using (disjoint_singleton_right.2 haS).symmDiff_eq_sup
        have hsd2 : symmDiff (insert a S) {a} = S := by
          rw [← hsd1, symmDiff_symmDiff_cancel_right]
        have h3 : ∑ i ∈ U, (if Xor (P (insert a S)) (P (symmDiff (insert a S) {i})) then (1 : ℝ) else 0) =
            ∑ i ∈ U, (if Xor (P (insert a S)) (P (insert a (symmDiff S {i}))) then (1 : ℝ) else 0) :=
          sum_congr rfl fun i hi => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            rw [show symmDiff (insert a S) {i} = insert a (symmDiff S {i}) by
              ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]; grind]
        rw [w0 hS, w1 hS, sum_insert ha, sum_insert ha, hsd1, hsd2, h3]
        by_cases h1' : P S <;> by_cases h2' : P (insert a S)
        · simp [Xor, h1', h2']; ring
        · exact absurd (hP _ _ h1' (subset_insert _ _)) h2'
        · simp [Xor, h1', h2']; ring
        · simp [Xor, h1', h2']; ring
      have hm0 : 0 ≤ M U P := sum_nonneg fun S _ => by split_ifs <;> [exact hw; exact le_rfl]
      have hm01 : M U P ≤ M U (fun S => P (insert a S)) := sum_le_sum fun S _ => by
        split_ifs with g1 g2
        · exact le_rfl
        · exact absurd (hP _ _ g1 (subset_insert _ _)) g2
        · exact hw
        · exact le_rfl
      rw [hM, hI]
      have i0 := ih P hP
      have i1 := ih _ fun _ _ h hST => hP _ _ h (insert_subset_insert a hST)
      nlinarith [hkl hm0 hm01, mul_le_mul_of_nonneg_left i0 (by linarith : 0 ≤ 1 - p),
        mul_le_mul_of_nonneg_left i1 hp.le]
  have h := hmain univ (· ∈ F) fun _ _ hS hST => hF hST hS
  have hM : M univ (· ∈ F) = μFamily p F := by
    simp only [M, μFamily, powerset_univ, w, μ, card_univ, Fintype.card_fin]
    exact Fintype.sum_ite_mem F fun S => p ^ S.card * (1 - p) ^ (n - S.card)
  have hI : I univ (· ∈ F) = edgeBoundary n p F := by
    simp only [I, edgeBoundary, boundaryCount, w, μ, powerset_univ, card_univ, Fintype.card_fin,
      Finset.natCast_card_filter]
    congr!
  rw [hM, hI] at h
  show edgeBoundary n p F ≥ μFamily p F * logb p (μFamily p F) / p
  rw [ge_iff_le, div_le_iff₀ hp, logb, ← mul_div_assoc, div_le_iff_of_neg (log_neg hp h1)]
  linarith
