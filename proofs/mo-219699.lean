import OMAStatements.S_mo_219699
import Mathlib

open OMA.S_mo_219699

open Polynomial

/-- Termwise bound for a finite binomial-type sum. -/
lemma sumbound_mo219699 (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (2 * m + 1))
    (g : ℕ → ℝ) (B : ℝ) (hg : ∀ j ∈ s, |g j| ≤ B) (hB : 0 ≤ B) :
    |∑ j ∈ s, ((2 * m).choose j : ℝ) * g j| ≤ 4 ^ m * B := by
  calc |∑ j ∈ s, ((2 * m).choose j : ℝ) * g j|
      ≤ ∑ j ∈ s, |((2 * m).choose j : ℝ) * g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, ((2 * m).choose j : ℝ) * B := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hg j hj) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ) * B := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro j _ _; positivity
    _ = 4 ^ m * B := by
        rw [← Finset.sum_mul]
        have h := Nat.sum_range_choose (2 * m)
        have h' : (∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ)) = 2 ^ (2 * m) := by
          exact_mod_cast h
        rw [h', pow_mul]; norm_num

/-- The Bernstein-type step polynomial of degree `2m`. -/
lemma bern_mo219699 (m : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ 2 * m ∧
    (∀ v : ℝ, |v| ≤ 1 / 16 → |P.eval v| ≤ (1 / 3) ^ m) ∧
    (∀ v : ℝ, |v - 1| ≤ 1 / 16 → |P.eval v - 1| ≤ (1 / 3) ^ m) := by
  set s := (Finset.range (2 * m + 1)).filter (fun j => m < j) with hs
  set t := (Finset.range (2 * m + 1)).filter (fun j => ¬ m < j) with ht
  have key : (289 / 1024 : ℝ) ^ m ≤ (1 / 3) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have e4 : (4 : ℝ) ^ m * ((1 / 16) ^ m * (17 / 16) ^ (2 * m)) = (289 / 1024) ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num
  refine ⟨∑ j ∈ s, C ((2 * m).choose j : ℝ) * X ^ j * (1 - X) ^ (2 * m - j), ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ 2 * m := by
      simp only [hs, Finset.mem_filter, Finset.mem_range] at hj; omega
    calc (C ((2 * m).choose j : ℝ) * X ^ j * (1 - X) ^ (2 * m - j)).natDegree
        ≤ (C ((2 * m).choose j : ℝ) * X ^ j).natDegree + ((1 - X : ℝ[X]) ^ (2 * m - j)).natDegree :=
          natDegree_mul_le
      _ ≤ j + (2 * m - j) := by
          apply add_le_add
          · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
          · refine natDegree_pow_le.trans ?_
            have : (1 - X : ℝ[X]).natDegree ≤ 1 := by
              refine (natDegree_sub_le _ _).trans ?_
              simp
            calc (2 * m - j) * (1 - X : ℝ[X]).natDegree ≤ (2 * m - j) * 1 :=
                  Nat.mul_le_mul_left _ this
              _ = 2 * m - j := by ring
      _ = 2 * m := by omega
  · intro v hv
    have hv1 : |v| ≤ 1 := by linarith
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have := sumbound_mo219699 m s (Finset.filter_subset _ _) (fun j => v ^ j * (1 - v) ^ (2 * m - j))
      ((1 / 16) ^ m * (17 / 16) ^ (2 * m)) ?_ (by positivity)
    · simp only [mul_assoc] at this ⊢
      linarith
    · intro j hj
      simp only [hs, Finset.mem_filter, Finset.mem_range] at hj
      rw [abs_mul, abs_pow, abs_pow]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · calc |v| ^ j ≤ |v| ^ m := pow_le_pow_of_le_one (abs_nonneg _) hv1 (by omega)
          _ ≤ (1 / 16) ^ m := pow_le_pow_left₀ (abs_nonneg _) hv m
      · have h1 : |1 - v| ≤ 17 / 16 := by
          calc |1 - v| ≤ |1| + |v| := abs_sub _ _
            _ ≤ 17 / 16 := by rw [abs_one]; linarith
        calc |1 - v| ^ (2 * m - j) ≤ (17 / 16) ^ (2 * m - j) := pow_le_pow_left₀ (abs_nonneg _) h1 _
          _ ≤ (17 / 16) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
  · intro v hv
    have hv1 : |1 - v| ≤ 1 / 16 := by rw [abs_sub_comm]; exact hv
    have hall : (∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ) * (v ^ j * (1 - v) ^ (2 * m - j))) = 1 := by
      have h := (add_pow v (1 - v) (2 * m)).symm
      rw [show v + (1 - v) = 1 by ring, one_pow] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro j _; ring
    have hsplit : (∑ j ∈ s, ((2 * m).choose j : ℝ) * (v ^ j * (1 - v) ^ (2 * m - j))) +
        (∑ j ∈ t, ((2 * m).choose j : ℝ) * (v ^ j * (1 - v) ^ (2 * m - j))) = 1 := by
      rw [hs, ht, Finset.sum_filter_add_sum_filter_not]; exact hall
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have := sumbound_mo219699 m t (Finset.filter_subset _ _) (fun j => v ^ j * (1 - v) ^ (2 * m - j))
      ((1 / 16) ^ m * (17 / 16) ^ (2 * m)) ?_ (by positivity)
    · have hS : (∑ j ∈ s, ((2 * m).choose j : ℝ) * v ^ j * (1 - v) ^ (2 * m - j)) =
          ∑ j ∈ s, ((2 * m).choose j : ℝ) * (v ^ j * (1 - v) ^ (2 * m - j)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have e : (∑ j ∈ s, ((2 * m).choose j : ℝ) * v ^ j * (1 - v) ^ (2 * m - j)) - 1 =
          -(∑ j ∈ t, ((2 * m).choose j : ℝ) * (v ^ j * (1 - v) ^ (2 * m - j))) := by
        rw [hS]; linarith
      rw [e, abs_neg]
      linarith
    · intro j hj
      simp only [ht, Finset.mem_filter, Finset.mem_range] at hj
      rw [abs_mul, abs_pow, abs_pow, mul_comm ((1 / 16 : ℝ) ^ m)]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have h1 : |v| ≤ 17 / 16 := by
          calc |v| = |1 - (1 - v)| := by ring_nf
            _ ≤ |1| + |1 - v| := abs_sub _ _
            _ ≤ 17 / 16 := by rw [abs_one]; linarith
        calc |v| ^ j ≤ (17 / 16) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 _
          _ ≤ (17 / 16) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
      · calc |1 - v| ^ (2 * m - j) ≤ |1 - v| ^ m :=
              pow_le_pow_of_le_one (abs_nonneg _) (by linarith) (by omega)
          _ ≤ (1 / 16) ^ m := pow_le_pow_left₀ (abs_nonneg _) hv1 m

lemma err_mo219699 (s Δ w η ε K : ℝ) (hs : 0 ≤ s) (hw : |w| ≤ η) (hη1 : η ≤ 1) (hη0 : 0 ≤ η)
    (hK : |Δ| * (2 * s + |Δ|) ≤ K) (hKε : K * η ≤ ε) : |(s + Δ * w) ^ 2 - s ^ 2| ≤ ε := by
  rw [show (s + Δ * w) ^ 2 - s ^ 2 = Δ * w * (2 * s + Δ * w) by ring, abs_mul, abs_mul]
  have h1 : |2 * s + Δ * w| ≤ 2 * s + |Δ| := by
    calc |2 * s + Δ * w| ≤ |2 * s| + |Δ * w| := abs_add_le _ _
      _ = 2 * s + |Δ| * |w| := by rw [abs_of_nonneg (show (0:ℝ) ≤ 2 * s by linarith), abs_mul]
      _ ≤ 2 * s + |Δ| * 1 := by gcongr; linarith
      _ = 2 * s + |Δ| := by ring
  calc |Δ| * |w| * |2 * s + Δ * w| ≤ |Δ| * η * (2 * s + |Δ|) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) h1 (abs_nonneg _)
          (by positivity)
    _ = η * (|Δ| * (2 * s + |Δ|)) := by ring
    _ ≤ η * K := mul_le_mul_of_nonneg_left hK hη0
    _ = K * η := by ring
    _ ≤ ε := hKε

lemma core_mo219699 (y0 y1 a b c d L R : ℝ) (f : ℝ → ℝ) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hf : ContinuousOn f (Set.Icc L R))
    (h0 : ∀ x ∈ Set.Icc a b, f x = 0) (h1 : ∀ x ∈ Set.Icc c d, f x = 1)
    (hab : Set.Icc a b ⊆ Set.Icc L R) (hcd : Set.Icc c d ⊆ Set.Icc L R) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ C * Real.log (1 / ε) ∧
        (∀ x : ℝ, 0 ≤ p.eval x) ∧
        (∀ x ∈ Set.Icc a b, |p.eval x - y0| ≤ ε) ∧
        (∀ x ∈ Set.Icc c d, |p.eval x - y1| ≤ ε) := by
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn L R f hf (1 / 16) (by norm_num)
  set s0 := Real.sqrt y0 with hs0
  set s1 := Real.sqrt y1 with hs1
  have hs0n : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs1n : 0 ≤ s1 := Real.sqrt_nonneg _
  set Δ := s1 - s0 with hΔ
  set K := 1 + |Δ| * (2 * s0 + 2 * s1 + |Δ|) with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) := by positivity
    linarith
  have hK0 : |Δ| * (2 * s0 + |Δ|) ≤ K := by
    have : |Δ| * (2 * s0 + |Δ|) ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hK1' : |Δ| * (2 * s1 + |Δ|) ≤ K := by
    have : |Δ| * (2 * s1 + |Δ|) ≤ |Δ| * (2 * s0 + 2 * s1 + |Δ|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  set D := r.natDegree with hD
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have lK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨4 * D * ((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2), ?_⟩
  intro ε hε hε2
  set m := ⌈Real.log (K / ε) / Real.log 3⌉₊ with hm
  obtain ⟨P, hPdeg, hP0, hP1⟩ := bern_mo219699 m
  have hKε0 : 0 < K / ε := by positivity
  have hlKε : Real.log (K / ε) = Real.log K - Real.log ε :=
    Real.log_div (by linarith) hε.ne'
  have hlam : Real.log (1 / ε) = - Real.log ε := by rw [one_div, Real.log_inv]
  have hlam2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlKε0 : 0 ≤ Real.log (K / ε) := by rw [hlKε]; linarith
  -- the error is at most (1/3)^m, and K (1/3)^m ≤ ε
  have h3m : K / ε ≤ (3 : ℝ) ^ m := by
    have hm1 : Real.log (K / ε) / Real.log 3 ≤ m := Nat.le_ceil _
    have hm2 : Real.log (K / ε) ≤ m * Real.log 3 := by rwa [div_le_iff₀ l3] at hm1
    calc K / ε = Real.exp (Real.log (K / ε)) := (Real.exp_log hKε0).symm
      _ ≤ Real.exp (m * Real.log 3) := Real.exp_le_exp.mpr hm2
      _ = (3 : ℝ) ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hη0 : (0 : ℝ) ≤ (1 / 3) ^ m := by positivity
  have hη1 : ((1 : ℝ) / 3) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hKη : K * (1 / 3) ^ m ≤ ε := by
    have h3 : (0 : ℝ) < 3 ^ m := by positivity
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ h3]
    rw [div_le_iff₀ hε] at h3m
    linarith
  set q : ℝ[X] := C s0 + C Δ * P.comp r with hq
  have hqe : ∀ x, q.eval x = s0 + Δ * P.eval (r.eval x) := by
    intro x; simp [hq, eval_comp]
  refine ⟨q ^ 2, ?_, ?_, ?_, ?_⟩
  · have hdq : q.natDegree ≤ 2 * m * D := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_comp_le.trans ?_
      exact Nat.mul_le_mul_right _ hPdeg
    have hdp : (q ^ 2).natDegree ≤ 4 * m * D := by
      refine natDegree_pow_le.trans ?_
      calc 2 * q.natDegree ≤ 2 * (2 * m * D) := Nat.mul_le_mul_left _ hdq
        _ = 4 * m * D := by ring
    have hdpR : ((q ^ 2).natDegree : ℝ) ≤ 4 * m * D := by exact_mod_cast hdp
    have hmR : (m : ℝ) ≤ ((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2) *
        Real.log (1 / ε) := by
      have hm3 : (m : ℝ) < Real.log (K / ε) / Real.log 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      have e1 : Real.log K ≤ Real.log K / Real.log 2 * Real.log (1 / ε) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ l2]
        exact mul_le_mul_of_nonneg_left hlam2 lK
      have e2 : 1 ≤ 1 / Real.log 2 * Real.log (1 / ε) := by
        rw [one_div_mul_eq_div, le_div_iff₀ l2]; linarith
      have e3 : Real.log (K / ε) / Real.log 3 ≤
          (Real.log K / Real.log 2 + 1) / Real.log 3 * Real.log (1 / ε) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ l3.le
        rw [hlKε]; nlinarith
      nlinarith
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    calc ((q ^ 2).natDegree : ℝ) ≤ 4 * m * D := hdpR
      _ = 4 * D * m := by ring
      _ ≤ 4 * D * (((Real.log K / Real.log 2 + 1) / Real.log 3 + 1 / Real.log 2) *
          Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hmR (by positivity)
      _ = _ := by ring
  · intro x; rw [eval_pow]; positivity
  · intro x hx
    have hr0 : |r.eval x| ≤ 1 / 16 := by
      have := hr x (hab hx); rw [h0 x hx, sub_zero] at this; exact this.le
    have hu := hP0 _ hr0
    rw [eval_pow, hqe, show y0 = s0 ^ 2 from (Real.sq_sqrt hy0).symm]
    exact err_mo219699 s0 Δ _ _ ε K hs0n hu hη1 hη0 hK0 hKη
  · intro x hx
    have hr1 : |r.eval x - 1| ≤ 1 / 16 := by
      have := hr x (hcd hx); rw [h1 x hx] at this; exact this.le
    have hu := hP1 _ hr1
    rw [eval_pow, hqe, show y1 = s1 ^ 2 from (Real.sq_sqrt hy1).symm,
      show s0 + Δ * P.eval (r.eval x) = s1 + Δ * (P.eval (r.eval x) - 1) by rw [hΔ]; ring]
    exact err_mo219699 s1 Δ _ _ ε K hs1n hu hη1 hη0 hK1' hKη

theorem OMA.solution : type_of% @OMA.S_mo_219699.main := by
  intro y0 y1 a b c d hy0 hy1 _ hab hcd hdisj
  have hsep : b < c ∨ d < a := by
    by_contra hcon
    push_neg at hcon
    have m1 : max a c ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab hcon.1⟩
    have m2 : max a c ∈ Set.Icc c d := ⟨le_max_right _ _, max_le hcon.2 hcd⟩
    exact Set.disjoint_left.mp hdisj m1 m2
  have sub1 : Set.Icc a b ⊆ Set.Icc (min a c) (max b d) :=
    Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have sub2 : Set.Icc c d ⊆ Set.Icc (min a c) (max b d) :=
    Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  rcases hsep with h | h
  · refine core_mo219699 y0 y1 a b c d _ _ (fun x => max 0 (min 1 ((x - b) / (c - b)))) hy0 hy1
      (by fun_prop) ?_ ?_ sub1 sub2
    · intro x hx
      have : (x - b) / (c - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left this]
    · intro x hx
      have : 1 ≤ (x - b) / (c - b) := by rw [le_div_iff₀ (by linarith)]; linarith [hx.1]
      rw [min_eq_left this, max_eq_right (by norm_num)]
  · refine core_mo219699 y0 y1 a b c d _ _ (fun x => max 0 (min 1 ((a - x) / (a - d)))) hy0 hy1
      (by fun_prop) ?_ ?_ sub1 sub2
    · intro x hx
      have : (a - x) / (a - d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left this]
    · intro x hx
      have : 1 ≤ (a - x) / (a - d) := by rw [le_div_iff₀ (by linarith)]; linarith [hx.2]
      rw [min_eq_left this, max_eq_right (by norm_num)]
