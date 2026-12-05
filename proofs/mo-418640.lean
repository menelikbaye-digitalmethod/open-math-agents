import OMAStatements.S_mo_418640

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_418640.main := by
  intro m σ avoid hlast
  let B : ℝ := 2 * m + 3
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hB0 : 0 < B := by linarith
  let h (i : Fin (m + 1)) : ℝ := B ^ (σ i).1
  have hp (i) : 0 < h i := pow_pos hB0 _
  have hm (i : Fin (m + 1)) : (i.1 : ℝ) ≤ m := by exact_mod_cast Fin.le_last i
  have fast {i j} (e : σ i < σ j) : h i * B ≤ h j := by
    simpa only [h, pow_succ] using pow_le_pow_right₀ hB (show (σ i).1 + 1 ≤ (σ j).1 from e)
  let t (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ := ∑ k ∈ Ici i, f k
  let v (i : Fin (m + 1)) : ℝ := t h i + ((m : ℝ) - i.1) * h i
  have tsplit (f : Fin (m + 1) → ℝ) {i j} (hij : i ≤ j) : t f i = (∑ k ∈ Ico i j, f k) + t f j := by
    have hdisj : Disjoint (Ico i j) (Ici j) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_Ico.mp h1).2.not_ge (mem_Ici.mp h2)
    have hun : Ici i = Ico i j ∪ Ici j := by
      ext k; simp only [mem_Ici, mem_union, mem_Ico]
      exact ⟨fun h => (lt_or_ge k j).elim (fun h' => Or.inl ⟨h, h'⟩) Or.inr,
        fun h => h.elim And.left hij.trans⟩
    dsimp [t]; rw [hun, sum_union hdisj]
  have tstep (f : Fin (m + 1) → ℝ) (i : Fin m) : t f i.castSucc = f i.castSucc + t f i.succ := by
    have : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
      ext k; simp only [mem_Ici, mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
    dsimp [t]; rw [this, sum_insert (by simp [Fin.le_iff_val_le_val])]
  have tval (i : Fin (m + 1)) : t v i = ((m : ℝ) + 1 - i.1) * t h i := by
    induction i using Fin.reverseInduction with
    | last =>
      have : Ici (Fin.last m) = {Fin.last m} := by
        ext k; simp only [mem_Ici, mem_singleton]; exact ⟨le_antisymm (Fin.le_last k), ge_of_eq⟩
      simp [t, v, this]
    | cast i ih =>
      rw [tstep v, ih]; dsimp [v]; rw [tstep h]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  have elig (i) : t h i ≤ v i := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hm i)) (hp i).le)
  have below {i j} (ij : i < j) (r : σ j < σ i) : v j < t h i := by
    have hs := single_le_sum (f := h) (fun x _ => (hp x).le) (mem_Ico.mpr ⟨le_rfl, ij⟩)
    have hmul : ((m : ℝ) - j.1) * h j < B * h j :=
      mul_lt_mul_of_pos_right (by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) j.1]) (hp j)
    dsimp [v]; rw [tsplit h ij.le]; linarith [fast r]
  have rising {i j} (ij : i < j) (r : σ i < σ j) : v i < v j := by
    have jlt : j.1 < m := by
      by_contra! e
      have : j = Fin.last m := Fin.ext (le_antisymm (Fin.le_last j) e)
      rw [this, hlast] at r; exact (Fin.zero_le _).not_gt r
    have ht : 1 ≤ (m : ℝ) - j.1 := by
      have : (j.1 : ℝ) + 1 ≤ m := by exact_mod_cast jlt
      linarith
    have small {k} (rk : σ k < σ j) : h k ≤ h j / B := (le_div_iff₀ hB0).mpr (fast rk)
    have hs := sum_le_card_nsmul (Ico i j) h (h j / B) fun k hk => by
      obtain ⟨ik, kj⟩ := mem_Ico.mp hk
      apply small; rcases eq_or_lt_of_le ik with rfl | ik'
      · exact r
      · by_contra! lg; exact avoid i k j ik' kj ⟨r, lt_of_le_of_ne lg (σ.injective.ne kj.ne')⟩
    rw [nsmul_eq_mul] at hs
    have hc : ((Ico i j).card : ℝ) ≤ m + 1 := by
      exact_mod_cast (card_le_univ (Ico i j)).trans (by simp)
    have hbd := hs.trans (mul_le_mul_of_nonneg_right hc (div_pos (hp j) hB0).le)
    have hzp : B * (h j / B) = h j := mul_div_cancel₀ _ hB0.ne'
    have hxi : ((m : ℝ) - i.1) * h i ≤ m * (h j / B) :=
      (mul_le_mul_of_nonneg_left (small r) (sub_nonneg.mpr (hm i))).trans
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (div_pos (hp j) hB0).le)
    have hxj : h j ≤ ((m : ℝ) - j.1) * h j := by nlinarith [hp j]
    have hgap : (2 * (m : ℝ) + 1) * (h j / B) < B * (h j / B) :=
      mul_lt_mul_of_pos_right (by dsimp [B]; linarith) (div_pos (hp j) hB0)
    dsimp [v]; rw [tsplit h ij.le]; linarith
  have ord {i j} (r : σ i < σ j) : v i < v j := by
    rcases lt_trichotomy i j with e | rfl | e
    · exact rising e r
    · exact (lt_irrefl _ r).elim
    · exact (below e r).trans_le (elig _)
  have mono : StrictMono (fun k => v (σ.symm k)) := fun _ _ pq => ord (by simpa using pq)
  refine ⟨fun k => v (σ.symm k), mono, fun i => ?_⟩
  have havg : (∑ j ∈ Ici i, v (σ.symm (σ j))) / ((Ici i).card : ℝ) = t h i := by
    simp only [Equiv.symm_apply_apply]
    change t v i / _ = _
    rw [tval, Fin.card_Ici, Nat.cast_sub (Nat.le_of_lt i.2), Nat.cast_add, Nat.cast_one]
    have : (0 : ℝ) < m + 1 - i.1 := by linarith [hm i]
    field_simp
  dsimp only; rw [havg]; simp only [Equiv.symm_apply_apply]
  refine ⟨elig i, fun j hj ej => ?_⟩
  rcases lt_or_ge (σ j) (σ i) with r | r
  · exact ((below (lt_of_le_of_ne (mem_Ici.mp hj) fun e => by subst e; exact lt_irrefl _ r) r).not_ge ej).elim
  · simpa using mono.monotone r
