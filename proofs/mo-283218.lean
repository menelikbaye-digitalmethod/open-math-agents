import OMAStatements.S_mo_283218

open OMA.S_mo_283218

theorem OMA.solution : type_of% @OMA.S_mo_283218.main := by
  classical
  intro r p hp htotal n hn ε hε
  let d := fun a => information (p a) - entropy p
  let v := ∑ a, p a * (d a) ^ 2
  have hd : ∑ a, p a * d a = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul, entropy,
      sub_self]
  have moments (k : ℕ) :
      (∑ w : Fin k → Fin r, mass p w) = 1 ∧
      (∑ w : Fin k → Fin r, mass p w * fluctuation p w) = 0 ∧
      (∑ w : Fin k → Fin r, mass p w * fluctuation p w ^ 2) = k * v := by
    induction k with
    | zero => simp [mass, fluctuation]
    | succ k ih =>
      obtain ⟨hm, hf, hs⟩ := ih
      have split (f : (Fin (k+1) → Fin r) → ℝ) :
          ∑ w, f w = ∑ a, ∑ u : Fin k → Fin r, f (Fin.cons a u) := by
        rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin r)).sum_comp f,
          Fintype.sum_prod_type]
        rfl
      have m (a : Fin r) (u : Fin k → Fin r) :
          mass p (Fin.cons a u) = p a * mass p u := by
        simp [mass, Fin.prod_univ_succ]
      have c (a : Fin r) (u : Fin k → Fin r) :
          fluctuation p (Fin.cons a u) = d a + fluctuation p u := by
        simp only [fluctuation, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, d]
      constructor
      · simpa only [split (fun w => mass p w), m, ← Finset.mul_sum, hm, mul_one] using htotal
      constructor
      · rw [split]
        simp only [m, c]
        have expand (a : Fin r) (u : Fin k → Fin r) :
            p a * mass p u * (d a + fluctuation p u) =
              (p a * d a) * mass p u + p a * (mass p u * fluctuation p u) := by ring
        simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hf, mul_one,
          mul_zero, add_zero, hd]
      · rw [split]
        simp only [m, c]
        have expand (a : Fin r) (u : Fin k → Fin r) :
            p a * mass p u * (d a + fluctuation p u) ^ 2 =
              (p a * d a ^ 2) * mass p u + (2 * p a * d a) * (mass p u * fluctuation p u) +
                p a * (mass p u * fluctuation p u ^ 2) := by ring
        simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hf, hs, mul_one,
          mul_zero, add_zero, ← Finset.sum_mul, htotal, one_mul, Nat.cast_succ]
        change v + (k : ℝ) * v = _ 
        ring
  have hm := (moments n).2.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : 0 < (n : ℝ) * ε := mul_pos hn' hε
  have bound (w : Fin n → Fin r) :
      (if (n : ℝ) * ε < |fluctuation p w| then mass p w else 0) * ((n : ℝ) * ε)^2 ≤
        mass p w * fluctuation p w ^ 2 := by
    have hw : 0 ≤ mass p w := Finset.prod_nonneg (fun i _ => hp (w i))
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ hw
      rw [← sq_abs (fluctuation p w)]
      exact pow_le_pow_left₀ hne.le h.le 2
    · rw [zero_mul]
      exact mul_nonneg hw (sq_nonneg _)
  have indicator (w : Fin n → Fin r) :
      (if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0) =
      (if (n : ℝ) * ε < |fluctuation p w| then mass p w else 0) := by
    by_cases hz : mass p w = 0
    · simp [hz]
    have hpos : 0 < mass p w := lt_of_le_of_ne (Finset.prod_nonneg (fun i _ => hp (w i)) : 0 ≤ mass p w) (Ne.symm hz)
    have hletter : ∀ i ∈ Finset.univ, p (w i) ≠ 0 := Finset.prod_ne_zero_iff.mp hz
    have hl : fluctuation p w = -Real.logb 2 (mass p w) - n * entropy p := by
      simp [fluctuation, information, mass, Real.logb_prod _ _ hletter,
        Finset.sum_sub_distrib]
    have heq : (mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w) ↔
          (n : ℝ) * ε < |fluctuation p w| := by
      rw [← Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos,
        ← Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos, hl, lt_abs]
      constructor <;> rintro (h | h)
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith
    simp only [heq]
  simp_rw [indicator]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rw [← Finset.sum_mul, hm] at hb
  apply (le_div_iff₀ (mul_pos hn' (sq_pos_of_pos hε))).2
  apply (mul_le_mul_iff_right₀ hn').mp
  convert hb using 1 <;> ring
