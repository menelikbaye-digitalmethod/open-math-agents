import OMAStatements.S_mo_363943

open OMA.S_mo_363943

private lemma ce2 {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = n - 2 := by
  rw [Finset.card_erase_of_mem (by simp [h.symm]), Finset.card_erase_of_mem (by simp)]; simp; omega

private lemma csmall {n : ℕ} (hn : n < 2) (A : Matrix (Fin n) (Fin n) ℝ) :
    nonmetricCount A = 0 := by
  classical
  exact Finset.sum_eq_zero fun i _ => Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun j _ hj => hj.1 (Fin.ext (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_363943.main := by
  classical
  refine ⟨fun n A hA => ?_, fun n => ?_⟩
  · by_cases hn : n < 2
    · simp [csmall hn A]
    simpa [nonmetricCount] using Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin n => (Finset.univ.filter (Nonmetric A i)).card)
      (g := fun _ => n - 2) fun i _ => by
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) (A i) <|
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (by simp)]; simp; omega)
      rw [← ce2 (Finset.mem_erase.mp hj).1.symm]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨hvi, k, hki, hvk, hlt⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_erase.mpr ⟨fun hvj => ?_, Finset.mem_erase.mpr ⟨hvi.symm, by simp⟩⟩
      subst hvj
      linarith [hmin k (Finset.mem_erase.mpr ⟨hki, by simp⟩), hA k v hvk]
  · by_cases hn : n < 2
    · exact ⟨0, fun i j h => absurd (Fin.ext (by omega)) h,
        by simp [csmall hn 0, show n - 2 = 0 by omega]⟩
    let d (i j : Fin n) : ℕ := (j.1 + n - i.1) % n
    let nx (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hd0 {i j : Fin n} (h : i ≠ j) : 0 < d i j := by
      have hv : i.1 ≠ j.1 := fun e => h (Fin.ext e)
      dsimp [d]
      by_cases hij : i.1 ≤ j.1
      · rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hnx (i : Fin n) : d i (nx i) = 1 := by
      dsimp [d, nx]
      by_cases hi : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + n - i.1 = 1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show i.1 + 1 = n by omega, Nat.mod_self, show 0 + n - i.1 = 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    have hstep {i j : Fin n} (h : i ≠ j) : d i j = 1 + d (nx i) j := by
      have hv : i.1 ≠ j.1 := fun e => h (Fin.ext e)
      dsimp [d, nx]
      by_cases hi : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi]
        by_cases hij : i.1 < j.1
        · rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega,
            show j.1 + n - (i.1 + 1) = (j.1 - i.1 - 1) + n by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hi' : i.1 + 1 = n := by omega
        rw [hi', Nat.mod_self, show j.1 + n - 0 = j.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt (by omega)]
        omega
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (d i j : ℝ) ^ 2
    refine ⟨A, fun i j h => pow_pos (by exact_mod_cast hd0 h) _, ?_⟩
    have hne (i : Fin n) : i ≠ nx i := fun e => by have := hnx i; rw [← e] at this; simp [d] at this
    have hrow (i : Fin n) : Finset.univ.filter (Nonmetric A i) =
        (Finset.univ.erase i).erase (nx i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      refine ⟨fun ⟨hij, k, hki, hkj, hlt⟩ => ⟨fun hj => ?_, hij.symm⟩, fun ⟨hj, hij⟩ => ?_⟩
      · subst hj
        have : (1 : ℝ) ≤ d i k := by exact_mod_cast hd0 hki.symm
        have : (1 : ℝ) ≤ d k (nx i) := by exact_mod_cast hd0 hkj
        dsimp [A] at hlt; rw [hnx i] at hlt; push_cast at hlt; nlinarith
      · refine ⟨hij.symm, nx i, (hne i).symm, hj.symm, ?_⟩
        have : (1 : ℝ) ≤ d (nx i) j := by exact_mod_cast hd0 hj.symm
        dsimp [A]; rw [hstep hij.symm, hnx i]; push_cast; nlinarith
    unfold nonmetricCount
    simp_rw [hrow, ce2 (hne _)]; simp
