import OMAStatements.S_mo_287695

open OMA.S_mo_287695 Filter Asymptotics

private theorem linear_lower (n : ℕ) (hn : 3 ≤ n) : n ≤ Rmax (1 / 2) (3 / 4) n := by
  let m := (n + 1) / 2
  let M : Matrix (Fin n) (Fin n) ℕ := fun _ i => if i.val < m then 1 else 0
  have hsum (j : Fin n) : ∑ i, M j i = m := by
    have hf : (Finset.range n).filter (· < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp [m]
      omega
    exact (Fin.sum_univ_eq_sum_range (fun i => (if i < m then 1 else 0 : ℕ)) n).trans
      (by simp [Finset.sum_boole, hf])
  have hd (i j : Fin n) : dotProduct (M i) (M j) = m := by
    rw [← hsum i]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < m <;> simp [M, hk]
  have hlo : (n : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 2 * m by dsimp [m]; omega)
  have hhi : (4 : ℝ) * m < 3 * n := by
    exact_mod_cast (show 4 * m < 3 * n by dsimp [m]; omega)
  have hp : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  refine le_csSup ⟨n, ?_⟩ ⟨M, ?_, ?_, ?_⟩
  · rintro _ ⟨_, _, _, rfl⟩
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · intro i j
    by_cases hij : j.val < m <;> simp [M, hij]
  · intro i
    rw [hsum i]
    linarith
  · have hf : ¬ (3 / 4 : ℝ) * n ≤ m := by linarith
    simp only [rowCount, hd, hf, Finset.filter_false, Finset.card_empty, Nat.cast_zero, hp,
      Finset.filter_true, Finset.card_univ, Fintype.card_fin]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287695.main) := by
  intro h
  have hGrow : (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =o[atTop] (fun n => (n : ℝ)) := by
    apply isLittleO_of_tendsto (fun _ hn => by simp [hn])
    have ht := (tendsto_rpow_neg_atTop (show 0 < (2 / 3 : ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [show -(2 / 3 : ℝ) = 1 / 3 - 1 by norm_num,
      Real.rpow_sub_one' (Nat.cast_nonneg n) (by norm_num)]
  have hLower : (fun n : ℕ => (n : ℝ)) =O[atTop] fun n => (Rmax (1 / 2) (3 / 4) n : ℝ) :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 3).mono fun n hn => by
      simpa using (show (n : ℝ) ≤ (Rmax (1 / 2) (3 / 4) n : ℝ) by
        exact_mod_cast linear_lower n hn))
  have hSelf := (hLower.trans (h (3 / 4) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num) le_rfl).1).trans_isLittleO hGrow
  exact isLittleO_irrefl ((eventually_gt_atTop (0 : ℕ)).frequently.mono
    fun _ hn => Nat.cast_ne_zero.mpr hn.ne') hSelf
