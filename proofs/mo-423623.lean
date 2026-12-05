import OMAStatements.S_mo_423623

namespace Mo423623Proof

open OMA.S_mo_423623

private lemma mem_convexHull_of_weights {n : ℕ} (b s : ℝ) (x : Fin n → ℝ)
    (w : Option (Fin n) → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v : Option (Fin n), w v = 1)
    (hcomb : ∑ v : Option (Fin n), w v • vertices n b s v = x) :
    x ∈ convexHull ℝ (Set.range (vertices n b s)) := by
  rw [← hcomb]
  exact (convex_convexHull ℝ (Set.range (vertices n b s))).sum_mem
    (fun v _ => hw v) hsum (fun v _ => subset_convexHull ℝ _ (Set.mem_range_self v))

end Mo423623Proof

open OMA.S_mo_423623 Mo423623Proof in
theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn
  set r : ℝ := (n : ℝ) / 2
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2r : 2 * r = (n : ℝ) := by simp only [r]; ring
  have hr_ge_one : 1 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  refine ⟨?_, ?_⟩
  · intro v j
    cases v with
    | none =>
      simp only [vertices, abs_zero, abs_one]
      exact ⟨by linarith, hr_ge_one⟩
    | some i =>
      simp only [vertices, zero_add]
      split_ifs
      · constructor
        · rw [abs_of_pos hr_pos]
        · rw [show (1 : ℝ) + -r = -(r - 1) by ring, abs_neg, abs_of_nonneg (by linarith)]
          linarith
      · simp only [add_zero, abs_zero, abs_one]
        exact ⟨by linarith, hr_ge_one⟩
  · intro x hx
    by_cases hle : ∑ j : Fin n, x j ≤ r
    · left
      let w : Option (Fin n) → ℝ
        | none => 1 - (∑ j : Fin n, x j) / r
        | some i => x i / r
      refine mem_convexHull_of_weights 0 r x w ?_ ?_ ?_
      · intro v
        cases v with
        | none =>
          simp only [w]
          have : (∑ j : Fin n, x j) / r ≤ 1 := (div_le_one hr_pos).mpr hle
          linarith
        | some i =>
          simp only [w]
          exact div_nonneg (hx i).1 hr_pos.le
      · rw [Fintype.sum_option]
        simp only [w, ← Finset.sum_div]
        ring
      · ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.sum_option]
        simp only [w, vertices, zero_add, mul_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp only [ite_true]
          field_simp [hr_pos.ne']
        · intro i _ hik
          simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    · right
      push Not at hle
      have hsum_comp : ∑ j : Fin n, (1 - x j) ≤ r := by
        have h1 : ∑ j : Fin n, (1 - x j) = (n : ℝ) - ∑ j : Fin n, x j := by
          simp [Finset.sum_sub_distrib]
        linarith
      let w : Option (Fin n) → ℝ
        | none => 1 - (∑ j : Fin n, (1 - x j)) / r
        | some i => (1 - x i) / r
      refine mem_convexHull_of_weights 1 (-r) x w ?_ ?_ ?_
      · intro v
        cases v with
        | none =>
          simp only [w]
          have : (∑ j : Fin n, (1 - x j)) / r ≤ 1 := (div_le_one hr_pos).mpr hsum_comp
          linarith
        | some i =>
          simp only [w]
          exact div_nonneg (by linarith [(hx i).2]) hr_pos.le
      · rw [Fintype.sum_option]
        simp only [w, ← Finset.sum_div]
        ring
      · ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.sum_option]
        simp only [w, vertices, mul_one]
        have hsplit : ∑ i : Fin n, (1 - x i) / r * (1 + if i = k then -r else 0) =
            (∑ i : Fin n, (1 - x i) / r) + ∑ i : Fin n, (1 - x i) / r * (if i = k then -r else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsplit]
        have hsingle : ∑ i : Fin n, (1 - x i) / r * (if i = k then -r else 0) = -(1 - x k) := by
          rw [Finset.sum_eq_single k]
          · simp only [ite_true]
            field_simp [hr_pos.ne']
          · intro i _ hik; simp [hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsingle, ← Finset.sum_div]
        ring
