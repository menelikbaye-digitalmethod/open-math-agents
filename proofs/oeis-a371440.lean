import OMAStatements.S_oeis_a371440

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a371440

/-! ### Basic properties of `UniquePrefix`, `shortest`, `iter`, and `pre` -/

private lemma uniquePrefix_mono {w : List ℕ} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : UniquePrefix w k₁) : UniquePrefix w k₂ := by
  intro i hi1 hik heq
  have h1 : ((w.drop i).take k₂).take k₁ = (w.take k₂).take k₁ := congrArg (List.take k₁) heq
  simp only [List.take_take, Nat.min_eq_left hle] at h1
  exact h i hi1 (by omega) h1

private lemma shortest_spec (w : List ℕ) (hw : 1 ≤ w.length) :
    1 ≤ shortest w ∧ shortest w ≤ w.length ∧ UniquePrefix w (shortest w) := by
  have hmem : w.length ∈ {k : ℕ | 1 ≤ k ∧ k ≤ w.length ∧ UniquePrefix w k} := by
    refine ⟨hw, le_rfl, ?_⟩
    intro i hi1 hik
    omega
  exact Nat.sInf_mem ⟨w.length, hmem⟩

private lemma shortest_le_of_unique {w : List ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkle : k ≤ w.length) (hu : UniquePrefix w k) : shortest w ≤ k :=
  Nat.sInf_le ⟨hk1, hkle, hu⟩

private lemma iter_len_ge_two (m : ℕ) : 2 ≤ (iter m).length := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    simp only [iter, List.length_append]
    omega

private lemma iter_shortest_spec (m : ℕ) :
    1 ≤ shortest (iter m) ∧ shortest (iter m) ≤ (iter m).length ∧
      UniquePrefix (iter m) (shortest (iter m)) :=
  shortest_spec (iter m) (by have := iter_len_ge_two m; omega)

private lemma iter_len_succ (m : ℕ) :
    (iter (m + 1)).length = (iter m).length + shortest (iter m) := by
  simp [iter, List.length_append, List.length_take, Nat.min_eq_left (iter_shortest_spec m).2.1]

private lemma iter_succ_getElem_right (m i : ℕ) (hge : (iter m).length ≤ i)
    (hi : i < (iter (m + 1)).length) :
    (iter (m + 1))[i]'hi = (iter m)[i - (iter m).length]'(by
      have := iter_len_succ m; have := (iter_shortest_spec m).2.1; omega) := by
  have hi' : i < (iter m ++ (iter m).take (shortest (iter m))).length := hi
  have h : (iter (m + 1))[i]'hi = (iter m ++ (iter m).take (shortest (iter m)))[i]'hi' := rfl
  rw [h, List.getElem_append_right hge, List.getElem_take]

private lemma pre_length (m : ℕ) : (pre m).length = shortest (iter m) := by
  simp [pre, List.length_take, Nat.min_eq_left (iter_shortest_spec m).2.1]

private lemma iter_prefix {k m : ℕ} (hkm : k ≤ m) :
    (iter m).take (iter k).length = iter k := by
  induction hkm with
  | refl => exact List.take_length
  | @step n _ ih =>
    have hle : (iter k).length ≤ (iter n).length := by
      have := congrArg List.length ih
      simp only [List.length_take] at this
      omega
    change (iter n ++ pre n).take (iter k).length = iter k
    rw [List.take_append_of_le_length hle, ih]

private lemma iter_len_mono {k m : ℕ} (hkm : k ≤ m) : (iter k).length ≤ (iter m).length := by
  have h := congrArg List.length (iter_prefix hkm)
  simp only [List.length_take] at h
  omega

private lemma iter_take_eq {k m n : ℕ} (hkm : k ≤ m) (hn : n ≤ (iter k).length) :
    (iter m).take n = (iter k).take n := by
  have h := congrArg (List.take n) (iter_prefix hkm)
  simpa [List.take_take, Nat.min_eq_left hn] using h

private lemma iter_drop_take_eq {k m i n : ℕ} (hkm : k ≤ m) (hin : i + n ≤ (iter k).length) :
    ((iter m).drop i).take n = ((iter k).drop i).take n := by
  have h := congrArg (fun l => (l.drop i).take n) (iter_prefix hkm)
  have h1 : (((iter m).take (iter k).length).drop i).take n = ((iter m).drop i).take n := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1] at h
  exact h

private lemma iter_getElem_eq {k m i : ℕ} (hkm : k ≤ m) (hi : i < (iter k).length) :
    (iter m)[i]'(lt_of_lt_of_le hi (iter_len_mono hkm)) = (iter k)[i]'hi := by
  have h := iter_prefix hkm
  have h1 : ((iter m).take (iter k).length)[i]'(by simp [Nat.min_eq_left (iter_len_mono hkm)]; omega) =
      (iter k)[i]'hi := by
    simp [h]
  simpa [List.getElem_take] using h1

private lemma iter_zero_val (m : ℕ) : (iter m)[0]'(by have := iter_len_ge_two m; omega) = 0 := by
  have h := iter_getElem_eq (Nat.zero_le m) (i := 0) (by simp [iter])
  simpa [iter] using h

private lemma iter_one_val (m : ℕ) : (iter m)[1]'(by have := iter_len_ge_two m; omega) = 1 := by
  have h := iter_getElem_eq (Nat.zero_le m) (i := 1) (by simp [iter])
  simpa [iter] using h

private lemma iter_binary_no11 (m : ℕ) :
    (∀ i (hi : i < (iter m).length), (iter m)[i]'hi = 0 ∨ (iter m)[i]'hi = 1) ∧
    (∀ i (hi : i + 1 < (iter m).length),
      ¬ ((iter m)[i]'(by omega) = 1 ∧ (iter m)[i + 1]'hi = 1)) := by
  induction m with
  | zero =>
    constructor
    · intro i hi
      simp only [iter, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [iter]
    · intro i hi
      simp only [iter, List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [iter]
  | succ m ih =>
    rcases ih with ⟨hbin, hno11⟩
    have hLle := (iter_shortest_spec m).2.1
    have hlen : (iter (m + 1)).length = (iter m).length + shortest (iter m) := iter_len_succ m
    constructor
    · intro i hi
      by_cases hlt : i < (iter m).length
      · rw [iter_getElem_eq (Nat.le_succ m) hlt]; exact hbin i hlt
      · rw [iter_succ_getElem_right m i (Nat.le_of_not_lt hlt) hi]; exact hbin _ _
    · intro i hi
      by_cases h1 : i + 1 < (iter m).length
      · rw [iter_getElem_eq (Nat.le_succ m) (by omega), iter_getElem_eq (Nat.le_succ m) h1]
        exact hno11 i h1
      · by_cases h2 : i + 1 = (iter m).length
        · intro ⟨_, hright⟩
          rw [iter_succ_getElem_right m (i + 1) (by omega) hi] at hright
          have hsub : i + 1 - (iter m).length = 0 := by omega
          simp only [hsub, iter_zero_val] at hright; omega
        · rw [iter_succ_getElem_right m i (by omega) (by omega),
              iter_succ_getElem_right m (i + 1) (by omega) hi]
          have hsub : i + 1 - (iter m).length = (i - (iter m).length) + 1 := by omega
          simpa [hsub] using hno11 (i - (iter m).length) (by omega)

private lemma shortest_strict_mono (m : ℕ) : shortest (iter m) < shortest (iter (m + 1)) := by
  by_contra hle
  push Not at hle
  have huniq : UniquePrefix (iter (m + 1)) (shortest (iter m)) :=
    uniquePrefix_mono hle (iter_shortest_spec (m + 1)).2.2
  have hocc := huniq (iter m).length (by have := iter_len_ge_two m; omega) (by rw [iter_len_succ])
  apply hocc
  change ((iter m ++ pre m).drop (iter m).length).take (shortest (iter m)) =
    (iter m ++ pre m).take (shortest (iter m))
  rw [List.drop_left, List.take_append_of_le_length (iter_shortest_spec m).2.1]
  simp [pre, List.take_take]

private lemma shortest_mono {k m : ℕ} (hkm : k ≤ m) : shortest (iter k) ≤ shortest (iter m) := by
  induction hkm with
  | refl => exact le_rfl
  | @step n _ ih => exact le_trans ih (le_of_lt (shortest_strict_mono n))

private lemma shortest_lt_of_lt {k m : ℕ} (hkm : k < m) : shortest (iter k) < shortest (iter m) :=
  lt_of_lt_of_le (shortest_strict_mono k) (shortest_mono hkm)

private lemma pre_eq_take_of_le {k m : ℕ} (hkm : k ≤ m) :
    (pre m).take (shortest (iter k)) = pre k := by
  have hL : shortest (iter k) ≤ shortest (iter m) := shortest_mono hkm
  simp only [pre, List.take_take, Nat.min_eq_left hL]
  exact iter_take_eq hkm (iter_shortest_spec k).2.1

/-! ### Concrete verification for `m = 0 .. 8` -/

private lemma shortest_eq_of_concrete (w : List ℕ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkle : k ≤ w.length)
    (huniq : ∀ i : Fin w.length, 1 ≤ i.1 → i.1 + k ≤ w.length →
      (w.drop i.1).take k ≠ w.take k)
    (hmin : k = 1 ∨ ∃ i : Fin w.length, 1 ≤ i.1 ∧ i.1 + (k - 1) ≤ w.length ∧
      (w.drop i.1).take (k - 1) = w.take (k - 1)) :
    shortest w = k := by
  apply le_antisymm
  · apply shortest_le_of_unique hk1 hkle
    intro i hi1 hik
    exact huniq ⟨i, by omega⟩ hi1 hik
  · rcases hmin with rfl | ⟨i, hi1, hik, heq⟩
    · exact (shortest_spec w (by omega)).1
    · by_contra hlt
      push Not at hlt
      have hu : UniquePrefix w (k - 1) :=
        uniquePrefix_mono (by omega) (shortest_spec w (by omega)).2.2
      exact hu i.1 hi1 hik heq

private def w0 : List ℕ := [0, 1]
private def w1 : List ℕ := w0 ++ w0.take 1
private def w2 : List ℕ := w1 ++ w1.take 2
private def w3 : List ℕ := w2 ++ w2.take 3
private def w4 : List ℕ := w3 ++ w3.take 4
private def w5 : List ℕ := w4 ++ w4.take 7
private def w6 : List ℕ := w5 ++ w5.take 8
private def w7 : List ℕ := w6 ++ w6.take 9
private def w8 : List ℕ := w7 ++ w7.take 13

private lemma iter0_eq : iter 0 = w0 := rfl
private lemma L0_eq : shortest (iter 0) = 1 := by
  rw [iter0_eq]; exact shortest_eq_of_concrete w0 1 (by decide) (by decide) (by decide) (Or.inl rfl)

private lemma iter1_eq : iter 1 = w1 := by rw [iter, L0_eq, iter0_eq]; rfl
private lemma L1_eq : shortest (iter 1) = 2 := by
  rw [iter1_eq]; exact shortest_eq_of_concrete w1 2 (by decide) (by decide) (by decide) (Or.inr ⟨⟨2, by decide⟩, by decide⟩)

private lemma iter2_eq : iter 2 = w2 := by rw [iter, L1_eq, iter1_eq]; rfl
private lemma L2_eq : shortest (iter 2) = 3 := by
  rw [iter2_eq]; exact shortest_eq_of_concrete w2 3 (by decide) (by decide) (by decide) (Or.inr ⟨⟨3, by decide⟩, by decide⟩)

private lemma iter3_eq : iter 3 = w3 := by rw [iter, L2_eq, iter2_eq]; rfl
private lemma L3_eq : shortest (iter 3) = 4 := by
  rw [iter3_eq]; exact shortest_eq_of_concrete w3 4 (by decide) (by decide) (by decide) (Or.inr ⟨⟨3, by decide⟩, by decide⟩)

private lemma iter4_eq : iter 4 = w4 := by rw [iter, L3_eq, iter3_eq]; rfl
private lemma L4_eq : shortest (iter 4) = 7 := by
  rw [iter4_eq]; exact shortest_eq_of_concrete w4 7 (by decide) (by decide) (by decide) (Or.inr ⟨⟨5, by decide⟩, by decide⟩)

private lemma iter5_eq : iter 5 = w5 := by rw [iter, L4_eq, iter4_eq]; rfl
private lemma L5_eq : shortest (iter 5) = 8 := by
  rw [iter5_eq]; exact shortest_eq_of_concrete w5 8 (by decide) (by decide) (by decide) (Or.inr ⟨⟨12, by decide⟩, by decide⟩)

private lemma iter6_eq : iter 6 = w6 := by rw [iter, L5_eq, iter5_eq]; rfl
private lemma L6_eq : shortest (iter 6) = 9 := by
  rw [iter6_eq]; exact shortest_eq_of_concrete w6 9 (by decide) (by decide) (by decide) (Or.inr ⟨⟨12, by decide⟩, by decide⟩)

private lemma iter7_eq : iter 7 = w7 := by rw [iter, L6_eq, iter6_eq]; rfl
private lemma L7_eq : shortest (iter 7) = 13 := by
  rw [iter7_eq]; exact shortest_eq_of_concrete w7 13 (by decide) (by decide) (by decide) (Or.inr ⟨⟨19, by decide⟩, by decide⟩)

private lemma iter8_eq : iter 8 = w8 := by rw [iter, L7_eq, iter7_eq]; rfl
private lemma L8_eq : shortest (iter 8) = 14 := by
  rw [iter8_eq]; exact shortest_eq_of_concrete w8 14 (by decide) (by decide) (by decide) (Or.inr ⟨⟨36, by decide⟩, by decide⟩)

/-! ### Main joint induction -/

private def NoHalfBorder (m : ℕ) : Prop :=
  ∀ b, 1 ≤ b → b < shortest (iter m) →
    (pre m).drop (shortest (iter m) - b) = (pre m).take b → 2 * b < shortest (iter m)

private def Straddle (m : ℕ) : Prop :=
  1 ≤ m → ∀ i, 1 ≤ i → i < (iter (m - 1)).length →
    ((iter m).drop i).take (shortest (iter (m - 1))) = pre (m - 1) →
    i = (iter (m - 1)).length - (shortest (iter (m - 1)) - 1)

private def JumpBound (m : ℕ) : Prop :=
  7 ≤ m →
    (shortest (iter (m - 1)) > shortest (iter (m - 2)) + 1 →
      shortest (iter m) = shortest (iter (m - 1)) + 1) ∧
    (shortest (iter (m - 1)) = shortest (iter (m - 2)) + 1 →
      shortest (iter m) ≤ 2 * shortest (iter (m - 1)) - 2)

private def SizeInv (m : ℕ) : Prop :=
  6 ≤ m →
    (shortest (iter m) > shortest (iter (m - 1)) + 1 →
      2 * shortest (iter m) + 1 ≤ (iter m).length) ∧
    (shortest (iter m) = shortest (iter (m - 1)) + 1 →
      3 * shortest (iter m) - 2 ≤ (iter m).length)

private def SumBound (m : ℕ) : Prop :=
  6 ≤ m → shortest (iter (m - 1)) + shortest (iter m) ≤ (iter (m - 1)).length + 1

private lemma straddle_of_concrete {m : ℕ} {wprev wcur : List ℕ} {Lprev : ℕ}
    (_hm : 1 ≤ m) (hprev : iter (m - 1) = wprev) (hcur : iter m = wcur)
    (hL : shortest (iter (m - 1)) = Lprev)
    (hdec : ∀ i : Fin wprev.length, 1 ≤ i.1 →
      (wcur.drop i.1).take Lprev = wprev.take Lprev → i.1 = wprev.length - (Lprev - 1)) :
    Straddle m := by
  intro _ i hi1 hilt heq
  unfold pre at heq
  rw [hL, hprev, hcur] at heq
  rw [hL, hprev]
  rw [hprev] at hilt
  exact hdec ⟨i, hilt⟩ hi1 heq

private lemma noHalfBorder_of_concrete {m : ℕ} {wcur : List ℕ} {Lcur : ℕ}
    (hcur : iter m = wcur) (hL : shortest (iter m) = Lcur)
    (hdec : ∀ b : Fin Lcur, 1 ≤ b.1 →
      (wcur.take Lcur).drop (Lcur - b.1) = (wcur.take Lcur).take b.1 → 2 * b.1 < Lcur) :
    NoHalfBorder m := by
  intro b hb1 hblt heq
  unfold pre at heq
  rw [hL, hcur] at heq
  rw [hL] at hblt ⊢
  exact hdec ⟨b, hblt⟩ hb1 heq

private lemma exists_bracket {f : ℕ → ℕ} (_hmono : ∀ n, f n < f (n + 1))
    {m b : ℕ} (h0 : f 0 ≤ b) (hm : b < f m) :
    ∃ k < m, f k ≤ b ∧ b < f (k + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b < f m
    · rcases ih hbm with ⟨k, hk, h1, h2⟩
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, by omega, hm⟩

private lemma main_inv (m : ℕ) :
    NoHalfBorder m ∧ Straddle m ∧ JumpBound m ∧ SizeInv m ∧ SumBound m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm9 : m < 9
    · -- Base cases m = 0..8
      interval_cases m
      · refine ⟨noHalfBorder_of_concrete iter0_eq L0_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter1_eq L1_eq (by decide),
          straddle_of_concrete (by omega) iter0_eq iter1_eq L0_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter2_eq L2_eq (by decide),
          straddle_of_concrete (by omega) iter1_eq iter2_eq L1_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter3_eq L3_eq (by decide),
          straddle_of_concrete (by omega) iter2_eq iter3_eq L2_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter4_eq L4_eq (by decide),
          straddle_of_concrete (by omega) iter3_eq iter4_eq L3_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter5_eq L5_eq (by decide),
          straddle_of_concrete (by omega) iter4_eq iter5_eq L4_eq (by decide),
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨noHalfBorder_of_concrete iter6_eq L6_eq (by decide),
          straddle_of_concrete (by omega) iter5_eq iter6_eq L5_eq (by decide),
          fun h => by omega,
          fun _ => by change (shortest (iter 6) > shortest (iter 5) + 1 → _) ∧ _; rw [L6_eq, L5_eq, iter6_eq]; decide,
          fun _ => by change shortest (iter 5) + shortest (iter 6) ≤ (iter 5).length + 1; rw [L5_eq, L6_eq, iter5_eq]; decide⟩
      · refine ⟨noHalfBorder_of_concrete iter7_eq L7_eq (by decide),
          straddle_of_concrete (by omega) iter6_eq iter7_eq L6_eq (by decide),
          fun _ => by change (shortest (iter 6) > shortest (iter 5) + 1 → _) ∧ _; rw [L5_eq, L6_eq, L7_eq]; decide,
          fun _ => by change (shortest (iter 7) > shortest (iter 6) + 1 → _) ∧ _; rw [L7_eq, L6_eq, iter7_eq]; decide,
          fun _ => by change shortest (iter 6) + shortest (iter 7) ≤ (iter 6).length + 1; rw [L6_eq, L7_eq, iter6_eq]; decide⟩
      · refine ⟨noHalfBorder_of_concrete iter8_eq L8_eq (by decide),
          straddle_of_concrete (by omega) iter7_eq iter8_eq L7_eq (by decide),
          fun _ => by change (shortest (iter 7) > shortest (iter 6) + 1 → _) ∧ _; rw [L6_eq, L7_eq, L8_eq]; decide,
          fun _ => by change (shortest (iter 8) > shortest (iter 7) + 1 → _) ∧ _; rw [L8_eq, L7_eq, iter8_eq]; decide,
          fun _ => by change shortest (iter 7) + shortest (iter 8) ≤ (iter 7).length + 1; rw [L7_eq, L8_eq, iter7_eq]; decide⟩
    · -- Inductive step: m ≥ 9
      push Not at hm9
      have hm1_lt : m - 1 < m := by omega
      have hm2_lt : m - 2 < m := by omega
      have hih1 := ih (m - 1) hm1_lt
      have hih2 := ih (m - 2) hm2_lt
      have hm_eq : m = (m - 1) + 1 := by omega
      have hm1_eq : m - 1 = (m - 2) + 1 := by omega
      have hL''_lt_L' : shortest (iter (m - 2)) < shortest (iter (m - 1)) := by
        simpa [← hm1_eq] using shortest_strict_mono (m - 2)
      have hL'_lt_L : shortest (iter (m - 1)) < shortest (iter m) := by
        simpa [← hm_eq] using shortest_strict_mono (m - 1)
      have hL''_ge : 13 ≤ shortest (iter (m - 2)) := by
        have := shortest_mono (k := 7) (m := m - 2) (by omega)
        rw [L7_eq] at this; exact this
      have hL'_ge : 14 ≤ shortest (iter (m - 1)) := by
        have := shortest_mono (k := 8) (m := m - 1) (by omega)
        rw [L8_eq] at this; exact this
      have hL_ge : 15 ≤ shortest (iter m) := by omega
      have hN_eq : (iter m).length = (iter (m - 1)).length + shortest (iter (m - 1)) := by
        simpa [← hm_eq] using iter_len_succ (m - 1)
      have hN'_eq : (iter (m - 1)).length = (iter (m - 2)).length + shortest (iter (m - 2)) := by
        simpa [← hm1_eq] using iter_len_succ (m - 2)
      have hiter_m : iter m = iter (m - 1) ++ pre (m - 1) := by
        conv_lhs => rw [hm_eq]
        rfl
      have hiter_m1 : iter (m - 1) = iter (m - 2) ++ pre (m - 2) := by
        conv_lhs => rw [hm1_eq]
        rfl
      -- Helper: L' ≤ 2 * L'' - 2 from JumpBound (m - 1)
      have hL'_upper : shortest (iter (m - 1)) ≤ 2 * shortest (iter (m - 2)) - 2 := by
        have hjb1 := hih1.2.2.1 (by omega)
        have hL'''_lt : shortest (iter (m - 3)) < shortest (iter (m - 2)) :=
          shortest_lt_of_lt (by omega)
        have hsub1 : (m - 1) - 1 = m - 2 := by omega
        have hsub2 : (m - 1) - 2 = m - 3 := by omega
        rw [hsub1, hsub2] at hjb1
        by_cases hgt : shortest (iter (m - 2)) > shortest (iter (m - 3)) + 1
        · have := hjb1.1 hgt; omega
        · have := hjb1.2 (by omega); omega
      -- Helper: N' ≥ 2 * L' + 1 from SizeInv (m - 1)
      have hN'_ge : 2 * shortest (iter (m - 1)) + 1 ≤ (iter (m - 1)).length := by
        have hsi1 := hih1.2.2.2.1 (by omega)
        have hsub1 : (m - 1) - 1 = m - 2 := by omega
        rw [hsub1] at hsi1
        by_cases hgt : shortest (iter (m - 1)) > shortest (iter (m - 2)) + 1
        · exact hsi1.1 hgt
        · have := hsi1.2 (by omega); omega
      -- Helper: N'' ≥ 2 * L'' + 1 from SizeInv (m - 2)
      have hN''_ge : 2 * shortest (iter (m - 2)) + 1 ≤ (iter (m - 2)).length := by
        have hsi2 := hih2.2.2.2.1 (by omega)
        have hsub : (m - 2) - 1 = m - 3 := by omega
        rw [hsub] at hsi2
        have hL'''_lt : shortest (iter (m - 3)) < shortest (iter (m - 2)) :=
          shortest_lt_of_lt (by omega)
        by_cases hgt : shortest (iter (m - 2)) > shortest (iter (m - 3)) + 1
        · exact hsi2.1 hgt
        · have := hsi2.2 (by omega); omega

      -- STEP A: Straddle m
      have hStrad : Straddle m := by
        intro _ i hi1 hilt heq
        set N' := (iter (m - 1)).length
        set L' := shortest (iter (m - 1))
        set N'' := (iter (m - 2)).length
        set L'' := shortest (iter (m - 2))
        have hstrad_cross : N' < i + L' := by
          by_contra hle
          push Not at hle
          have h1 : ((iter (m - 1)).drop i).take L' = pre (m - 1) := by
            rw [← iter_drop_take_eq (Nat.sub_le m 1) hle]
            exact heq
          exact (iter_shortest_spec (m - 1)).2.2 i hi1 hle h1
        set r := N' - i
        have hr1 : 1 ≤ r := by omega
        have hrlt : r < L' := by omega
        -- Split ((iter (m - 1) ++ pre (m - 1)).drop i).take L' = pre (m - 1)
        have hsplit : (iter (m - 1)).drop i ++ (pre (m - 1)).take (L' - r) = pre (m - 1) := by
          have hdrop : (iter m).drop i = (iter (m - 1)).drop i ++ pre (m - 1) := by
            rw [hiter_m, List.drop_append_of_le_length (le_of_lt hilt)]
          rw [hdrop, List.take_append] at heq
          have hlen_drop : ((iter (m - 1)).drop i).length = r := by
            simp [List.length_drop, N', r]
          rw [hlen_drop, List.take_of_length_le (by omega)] at heq
          exact heq
        -- Prefix of length r: (iter (m - 1)).drop i = (pre (m - 1)).take r
        have hwr : (iter (m - 1)).drop i = (pre (m - 1)).take r := by
          have h1 := congrArg (List.take r) hsplit
          have hlen_drop : ((iter (m - 1)).drop i).length = r := by simp [List.length_drop, N', r]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h1
          exact h1
        -- Suffix of length L' - r: (pre (m - 1)).drop r = (pre (m - 1)).take (L' - r)
        have hbor : (pre (m - 1)).drop r = (pre (m - 1)).take (L' - r) := by
          have h1 := congrArg (List.drop r) hsplit
          have hlen_drop : ((iter (m - 1)).drop i).length = r := by simp [List.length_drop, N', r]
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
            List.nil_append] at h1
          exact h1.symm
        -- Case split on r vs L''
        rcases lt_trichotomy r L'' with hrl | hreq | hrg
        · -- Case 3a: r < L''
          have hbor'' : (pre (m - 2)).drop (L'' - r) = (pre (m - 2)).take r := by
            have hdrop_m1 : (iter (m - 1)).drop i = (pre (m - 2)).drop (L'' - r) := by
              rw [hiter_m1, List.drop_append]
              have hi_ge : N'' ≤ i := by omega
              have hsub : i - N'' = L'' - r := by omega
              rw [List.drop_of_length_le hi_ge, List.nil_append, hsub]
            have htake_r : (pre (m - 1)).take r = (pre (m - 2)).take r := by
              rw [← pre_eq_take_of_le (k := m - 2) (m := m - 1) (by omega),
                List.take_take, Nat.min_eq_left (le_of_lt hrl)]
            rw [← hdrop_m1, ← htake_r]
            exact hwr
          have h1 : 2 * r < L'' := hih2.1 r hr1 hrl hbor''
          have h2 : 2 * (L' - r) < L' := by
            have hbor' : (pre (m - 1)).drop (L' - (L' - r)) = (pre (m - 1)).take (L' - r) := by
              simpa [Nat.sub_sub_self (le_of_lt hrlt)] using hbor
            exact hih1.1 (L' - r) (by omega) (by omega) hbor'
          omega
        · -- Case 3b: r = L''
          by_cases hL'eq : L' = L'' + 1
          · omega
          · -- L' > L'' + 1: contradiction via p'[L''] = 1 vs p'[L''] = 0
            have hL'gt : L'' + 1 < L' := by omega
            have hnotu : ¬ UniquePrefix (iter (m - 1)) (L'' + 1) := by
              intro hu
              have := shortest_le_of_unique (by omega) (by omega) hu
              omega
            unfold UniquePrefix at hnotu
            push Not at hnotu
            rcases hnotu with ⟨j, hj1, hjk, hjeq⟩
            have hjlt : j < N'' := by omega
            have hjeq'' : ((iter (m - 1)).drop j).take L'' = pre (m - 2) := by
              have h1 := congrArg (List.take L'') hjeq
              simp only [List.take_take, Nat.min_eq_left (Nat.le_succ L'')] at h1
              rw [h1, iter_take_eq (Nat.sub_le (m - 1) 1) (iter_shortest_spec (m - 2)).2.1]
              rfl
            have hjval : j = N'' - (L'' - 1) := by
              have hst1 := hih1.2.1 (by omega) j hj1 (by simpa [Nat.sub_sub] using hjlt)
              have hsub : (m - 1) - 1 = m - 2 := by omega
              rw [hsub] at hst1
              exact hst1 hjeq''
            -- Compare index L'' of hjeq:
            have hidx_L'' : (iter (m - 1))[j + L'']'(by omega) = (iter (m - 1))[L'']'(by omega) := by
              have h1 : (((iter (m - 1)).drop j).take (L'' + 1))[L'']'(by simp; omega) =
                  ((iter (m - 1)).take (L'' + 1))[L'']'(by simp; omega) := by
                simp [hjeq]
              simpa [List.getElem_take, List.getElem_drop] using h1
            have hval1 : (iter (m - 1))[j + L'']'(by omega) = 1 := by
              have h1 : (iter ((m - 2) + 1))[j + L'']'(by rw [← hm1_eq]; omega) =
                  (iter (m - 2))[j + L'' - N'']'(by omega) :=
                iter_succ_getElem_right (m - 2) (j + L'') (by omega) (by rw [← hm1_eq]; omega)
              have hsub : j + L'' - N'' = 1 := by omega
              simp only [← hm1_eq, hsub, iter_one_val] at h1
              exact h1
            -- Meanwhile from hbor (with r = L''), (pre (m - 1))[L''] = (pre (m - 1))[0] = 0
            have hval0 : (iter (m - 1))[L'']'(by omega) = 0 := by
              have h1 : ((pre (m - 1)).drop r)[0]'(by simp [pre_length]; omega) =
                  ((pre (m - 1)).take (L' - r))[0]'(by simp [pre_length]; omega) := by
                simp [hbor]
              simp only [List.getElem_drop, List.getElem_take, Nat.add_zero, hreq, pre] at h1
              rw [iter_zero_val (m - 1)] at h1
              exact h1
            omega
        · -- Case 3c: r > L''
          have hj1 : 1 ≤ i := hi1
          have hjlt : i < N'' := by omega
          have hieq'' : ((iter (m - 1)).drop i).take L'' = pre (m - 2) := by
            have h1 := congrArg (List.take L'') hwr
            rw [List.take_take, Nat.min_eq_left (le_of_lt hrg)] at h1
            rw [h1]
            exact pre_eq_take_of_le (by omega)
          have hival : i = N'' - (L'' - 1) := by
            have hst1 := hih1.2.1 (by omega) i hj1 (by simpa [Nat.sub_sub] using hjlt)
            have hsub : (m - 1) - 1 = m - 2 := by omega
            rw [hsub] at hst1
            exact hst1 hieq''
          omega

      -- STEP B: JumpBound m
      have hJump : JumpBound m := by
        intro _
        constructor
        · intro hgt
          apply le_antisymm
          · apply shortest_le_of_unique (by omega) (by omega)
            intro i hi1 hik heq
            have hilt : i < (iter (m - 1)).length := by omega
            have heq' : ((iter m).drop i).take (shortest (iter (m - 1))) = pre (m - 1) := by
              have h1 := congrArg (List.take (shortest (iter (m - 1)))) heq
              simp only [List.take_take, Nat.min_eq_left (Nat.le_succ _)] at h1
              rw [h1, iter_take_eq (Nat.sub_le m 1) (iter_shortest_spec (m - 1)).2.1]
              rfl
            have hival := hStrad (by omega) i hi1 hilt heq'
            -- Now i = N' - (L' - 1) < N'' since L' - 1 > L''
            have hsplit : (iter (m - 1)).drop i = (pre (m - 1)).take (shortest (iter (m - 1)) - 1) := by
              have hdrop : (iter m).drop i = (iter (m - 1)).drop i ++ pre (m - 1) := by
                rw [hiter_m, List.drop_append_of_le_length (le_of_lt hilt)]
              have h1 := congrArg (List.take (shortest (iter (m - 1)) - 1)) heq'
              rw [hdrop, List.take_take, Nat.min_eq_left (Nat.sub_le _ 1)] at h1
              have hlen_drop : ((iter (m - 1)).drop i).length = shortest (iter (m - 1)) - 1 := by
                simp [List.length_drop, hival]; omega
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h1
              exact h1
            have hieq'' : ((iter (m - 1)).drop i).take (shortest (iter (m - 2))) = pre (m - 2) := by
              have h1 := congrArg (List.take (shortest (iter (m - 2)))) hsplit
              rw [List.take_take, Nat.min_eq_left (by omega)] at h1
              rw [h1]
              exact pre_eq_take_of_le (by omega)
            have hjlt : i < (iter (m - 2)).length := by omega
            have hival2 : i = (iter (m - 2)).length - (shortest (iter (m - 2)) - 1) := by
              have hst1 := hih1.2.1 (by omega) i hi1 (by simpa [Nat.sub_sub] using hjlt)
              have hsub : (m - 1) - 1 = m - 2 := by omega
              rw [hsub] at hst1
              exact hst1 hieq''
            omega
          · omega
        · intro heqL'
          apply shortest_le_of_unique (by omega) (by omega)
          intro i hi1 hik heq
          set L' := shortest (iter (m - 1))
          set L'' := shortest (iter (m - 2))
          have hilt : i < (iter (m - 1)).length := by omega
          have heq' : ((iter m).drop i).take L' = pre (m - 1) := by
            have h1 := congrArg (List.take L') heq
            simp only [List.take_take, Nat.min_eq_left (by omega : L' ≤ 2 * L' - 2)] at h1
            rw [h1, iter_take_eq (Nat.sub_le m 1) (iter_shortest_spec (m - 1)).2.1]
            rfl
          have hival := hStrad (by omega) i hi1 hilt heq'
          -- Drop L'' = L' - 1 from both sides of heq:
          have hdrop := congrArg (List.drop L'') heq
          rw [List.drop_take, List.drop_take, List.drop_drop] at hdrop
          have hsub : 2 * L' - 2 - L'' = L'' := by omega
          have hadd : i + L'' = (iter (m - 1)).length := by omega
          rw [hsub, hadd] at hdrop
          have hleft : ((iter m).drop (iter (m - 1)).length).take L'' = pre (m - 2) := by
            rw [hiter_m, List.drop_left]
            exact pre_eq_take_of_le (by omega)
          rw [hleft] at hdrop
          have hright : ((iter m).drop L'').take L'' = ((iter (m - 2)).drop L'').take L'' :=
            iter_drop_take_eq (by omega) (by omega)
          rw [hright] at hdrop
          exact (iter_shortest_spec (m - 2)).2.2 L'' (by omega) (by omega) hdrop.symm

      -- STEP C: SizeInv m
      have hSize : SizeInv m := by
        intro _
        have hjb := hJump (by omega)
        have hsi1 := hih1.2.2.2.1 (by omega)
        have hsub1 : (m - 1) - 1 = m - 2 := by omega
        rw [hsub1] at hsi1
        constructor
        · intro hgt
          have hL'eq : shortest (iter (m - 1)) = shortest (iter (m - 2)) + 1 := by
            by_contra hne
            have := hjb.1 (by omega)
            omega
          have hle := hjb.2 hL'eq
          have hN' := hsi1.2 hL'eq
          omega
        · intro heq
          omega

      -- STEP D: SumBound m
      have hSum : SumBound m := by
        intro _
        have hjb := hJump (by omega)
        have hsi1 := hih1.2.2.2.1 (by omega)
        have hsub1 : (m - 1) - 1 = m - 2 := by omega
        rw [hsub1] at hsi1
        by_cases hgt : shortest (iter m) > shortest (iter (m - 1)) + 1
        · have hL'eq : shortest (iter (m - 1)) = shortest (iter (m - 2)) + 1 := by
            by_contra hne
            have := hjb.1 (by omega)
            omega
          have hle := hjb.2 hL'eq
          have hN' := hsi1.2 hL'eq
          omega
        · omega

      -- STEP E: NoHalfBorder m
      have hNHB : NoHalfBorder m := by
        intro b hb1 hblt hbor
        by_contra hge
        push Not at hge
        set L := shortest (iter m)
        set r := L - b
        have hr1 : 1 ≤ r := by omega
        have hrleb : r ≤ b := by omega
        have h0 : shortest (iter 0) ≤ b := by rw [L0_eq]; omega
        rcases exists_bracket shortest_strict_mono h0 hblt with ⟨k, hkm, hLk_le, hb_lt⟩
        by_cases hk5 : k < 5
        · have hk1le5 : k + 1 ≤ 5 := by omega
          have hLk1_le : shortest (iter (k + 1)) ≤ 8 := by
            have := shortest_mono hk1le5
            rw [L5_eq] at this; exact this
          omega
        · have hk1_ge6 : 6 ≤ k + 1 := by omega
          have hsum_k1 : shortest (iter k) + shortest (iter (k + 1)) ≤ (iter k).length + 1 := by
            by_cases hkm1 : k + 1 < m
            · simpa using (ih (k + 1) hkm1).2.2.2.2 hk1_ge6
            · have hk_eq : k = m - 1 := by omega
              rw [hk_eq, ← hm_eq]
              exact hSum (by omega)
          have hrLk_le : r + shortest (iter k) ≤ (iter k).length := by omega
          have hocc : ((iter k).drop r).take (shortest (iter k)) = pre k := by
            rw [← iter_drop_take_eq (le_of_lt hkm) hrLk_le]
            have h1 := congrArg (List.take (shortest (iter k))) hbor
            rw [List.take_take, Nat.min_eq_left hLk_le] at h1
            have h2 : ((pre m).drop r).take (shortest (iter k)) =
                ((iter m).drop r).take (shortest (iter k)) := by
              have hmin : shortest (iter k) ≤ shortest (iter m) - r := by omega
              rw [pre, List.drop_take, List.take_take, Nat.min_eq_left hmin]
            rw [h2] at h1
            rw [h1]
            exact pre_eq_take_of_le (le_of_lt hkm)
          exact (iter_shortest_spec k).2.2 r hr1 hrLk_le hocc

      exact ⟨hNHB, hStrad, hJump, hSize, hSum⟩

/-! ### Final theorem -/

end OMA.S_oeis_a371440

open OMA.S_oeis_a371440 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371440.main := by
  intro m hlast
  set w := iter m
  set L := shortest w
  set p := pre m
  have hL1 : 1 ≤ L := (iter_shortest_spec m).1
  have hLle : L ≤ w.length := (iter_shortest_spec m).2.1
  have hplen : p.length = L := pre_length m
  -- Last element of p is 1
  have hp_last : p[L - 1]'(by omega) = 1 := by
    have hne : p ≠ [] := by intro h; simp [h] at hplen; omega
    have h1 := List.getLast?_eq_some_getLast hne
    rw [hlast] at h1
    have h2 : p.getLast hne = 1 := Option.some.inj h1.symm
    rw [List.getLast_eq_getElem] at h2
    simpa [hplen] using h2
  -- Character at index L in iter (m + 1) is 0
  have hlen1 : (iter (m + 1)).length = w.length + L := iter_len_succ m
  have hL_lt : L < (iter (m + 1)).length := by
    have := iter_len_ge_two m; omega
  have hidx_L1 : (iter (m + 1))[L - 1]'(by omega) = 1 := by
    have h1 : (iter (m + 1))[L - 1]'(by omega) = w[L - 1]'(by omega) :=
      iter_getElem_eq (Nat.le_succ m) (show L - 1 < w.length by omega)
    rw [h1]
    simpa [p, pre, List.getElem_take] using hp_last
  have hidx_L0 : (iter (m + 1))[L]'hL_lt = 0 := by
    rcases iter_binary_no11 (m + 1) with ⟨hbin, hno11⟩
    rcases hbin L hL_lt with h0 | h1
    · exact h0
    · exfalso
      have hsub : (L - 1) + 1 = L := by omega
      apply hno11 (L - 1) (by omega)
      refine ⟨hidx_L1, ?_⟩
      simpa [hsub] using h1
  -- Show shortest (iter (m + 1)) = L + 1
  have hL_succ : shortest (iter (m + 1)) = L + 1 := by
    apply le_antisymm
    · apply shortest_le_of_unique (by omega) (by omega)
      intro i hi1 hik heq
      have hilt : i < w.length := by omega
      have heq' : ((iter (m + 1)).drop i).take L = p := by
        have h1 := congrArg (List.take L) heq
        simp only [List.take_take, Nat.min_eq_left (Nat.le_succ L)] at h1
        rw [h1, iter_take_eq (Nat.le_succ m) hLle]
        rfl
      have hstrad := (main_inv (m + 1)).2.1 (Nat.succ_pos m) i hi1 (by simpa using hilt)
      simp only [Nat.add_sub_cancel] at hstrad
      have hival : i = w.length - (L - 1) := hstrad heq'
      -- Compare index L - 1 of heq':
      have h1 : (((iter (m + 1)).drop i).take L)[L - 1]'(by simp [hlen1]; omega) =
          p[L - 1]'(by omega) := by
        simp [heq']
      simp only [List.getElem_take, List.getElem_drop] at h1
      have hpos : i + (L - 1) = w.length := by omega
      have h0 : (iter (m + 1))[i + (L - 1)]'(by omega) = 0 := by
        rw [iter_succ_getElem_right m (i + (L - 1)) (show w.length ≤ i + (L - 1) by omega) (by omega)]
        have hsub : i + (L - 1) - (iter m).length = 0 := by change i + (L - 1) - w.length = 0; omega
        simp only [hsub, iter_zero_val]
      omega
    · exact shortest_strict_mono m
  -- Conclude pre (m + 1) = p ++ [0]
  simp only [pre, hL_succ]
  rw [List.take_add_one]
  have hget : (iter (m + 1))[L]? = some 0 := by
    rw [List.getElem?_eq_getElem hL_lt, hidx_L0]
  rw [hget, iter_take_eq (Nat.le_succ m) hLle]
  rfl
