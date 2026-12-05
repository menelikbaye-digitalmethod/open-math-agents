import OMAStatements.S_mo_254730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254730.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d z F S _ hS ⟨k, hk, hne⟩
    classical
    let P (s : ℕ) := ∀ j : Fin d → ℕ, (∀ i, 1 ≤ j i ∧ j i ≤ s) →
      F (∑ i, (j i : ℂ) * z i) = 0
    let B := Finset.univ.sup k
    have hb (t : ℕ) (ht : P t) : t ≤ B := by
      by_contra! h
      exact hne (ht k (fun i => ⟨hk i, (Finset.le_sup (f := k) (Finset.mem_univ i)).trans h.le⟩))
    let u := (Finset.range (B + 1)).filter P
    have hu (t : ℕ) (ht : P t) : t ∈ u := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb t ht)), ht⟩
    have hneU : u.Nonempty := ⟨S, hu S hS⟩
    exact ⟨u.max' hneU, u.le_max' S (hu S hS),
      (Finset.mem_filter.mp (u.max'_mem hneU)).2, fun t ht => u.le_max' t (hu t ht)⟩
  · intro a ha ⟨A, hA⟩
    refine ⟨Real.exp A, Real.exp_pos _, fun s hs => ?_⟩
    rw [Real.rpow_def_of_pos (Real.exp_pos A), Real.log_exp, ← Real.exp_log (ha s hs)]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hA s hs)).1
    linarith
  · refine ⟨fun s => Real.exp (-((s : ℝ) ^ (5 / 2 : ℝ)) * s), fun _ _ => Real.exp_pos _,
      ⟨1, by norm_num, ?_⟩, ?_⟩
    · intro s hs
      rw [Real.log_exp, one_mul]
      have hp : 0 ≤ (s : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity)).trans hp
    · rintro ⟨C, hC, h⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.log C) 1)
      have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n from (le_max_right _ _).trans hn.le)
      have hh := h n hn1
      rw [Real.rpow_def_of_pos hC, Real.exp_le_exp] at hh
      have hp : 0 < (n : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
      have hlt := mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt hn) hp
      nlinarith
