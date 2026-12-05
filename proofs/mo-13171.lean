import OMAStatements.S_mo_13171

open Finset OMA.S_mo_13171

private theorem history_intersection {n r t : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    s.inf' hs (fun i => histories r t (univ.erase i)) = histories r t (univ \ s) := by
  ext a
  simp only [mem_inf', histories, Fintype.mem_piFinset, mem_powersetCard]
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := hs
    refine ⟨?_, (h i hi j).2⟩
    intro k hk
    exact mem_sdiff.mpr ⟨mem_univ _, fun hks => (mem_erase.mp ((h k hks j).1 hk)).1 rfl⟩
  · intro h i hi j
    refine ⟨?_, (h j).2⟩
    intro k hk
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact (mem_sdiff.mp ((h j).1 hk)).2 hi

private theorem tail_formula (n r t : ℕ) : tailProb n r t =
    ∑ k ∈ (range (n+1)).erase 0, (n.choose k : ℝ) * (-1)^(k+1) *
      (((n-k).choose r : ℝ) / n.choose r)^t := by
  classical
  let S := (univ : Finset (Fin n))
  let events := fun i : Fin n => histories r t (univ.erase i)
  let f := fun k : ℕ => (-1 : ℝ)^(k+1) * ((n-k).choose r : ℝ)^t
  have ie := inclusion_exclusion_sum_biUnion S events (fun _ => (1 : ℝ))
  simp only [events, history_intersection] at ie
  have hcount : ((S.biUnion events).card : ℝ) =
      ∑ a : S.powerset.filter (·.Nonempty), f a.val.card := by
    simpa [events, histories, S, f, card_sdiff_of_subset,
      subset_univ, zsmul_eq_mul] using ie
  unfold tailProb
  change ((S.biUnion events).card : ℝ) / _ = _
  rw [hcount]
  have groupBy : (∑ a : S.powerset.filter (·.Nonempty), f a.val.card) =
      ∑ k ∈ (range (n+1)).erase 0, (n.choose k : ℝ) * f k := by
    calc
      _ = ∑ a ∈ S.powerset.filter (·.Nonempty), f a.card :=
        sum_coe_sort _ (fun a : Finset (Fin n) => f a.card)
      _ = ∑ a ∈ S.powerset, if a.card ≠ 0 then f a.card else 0 := by
        simp only [sum_filter, card_ne_zero]
      _ = ∑ k ∈ range (n+1), (n.choose k : ℝ) * (if k ≠ 0 then f k else 0) := by
        simpa [S, nsmul_eq_mul] using
          (sum_powerset_apply_card (x := S) (fun k => if k ≠ 0 then f k else 0))
      _ = _ := by rw [← filter_ne', sum_filter]; simp [mul_ite]
  rw [groupBy, sum_div]
  apply sum_congr rfl
  intro k _
  simp only [f, div_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_13171.main := by
  intro n r hr
  classical
  by_cases hn : n = 0
  · subst n
    have hzero (t : ℕ) : tailProb 0 r t = 0 := by simp [tailProb]
    simp [expectedDraws, hzero]
  by_cases hzero : r = 0
  · subst r
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hone (t : ℕ) : tailProb n 0 t = 1 := by
      have hUnion : (univ : Finset (Fin n)).biUnion (fun _ => ({fun _ : Fin t => (∅ : Finset (Fin n))} : Finset _)) =
          {fun _ : Fin t => ∅} := by
        ext x
        simp
      simp [tailProb, histories, hUnion]
    simp [expectedDraws, hn, hone]
  simp only [hn, hzero, if_false]
  let ks := (range (n+1)).erase 0
  let q := fun k : ℕ => ((n-k).choose r : ℝ) / n.choose r
  let c := fun k : ℕ => (n.choose k : ℝ) * (-1)^(k+1)
  have hpos : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hq (k) (hk : k ∈ ks) : q k < 1 := by
    have hk0 : k ≠ 0 := (mem_erase.mp hk).1
    apply (div_lt_one hpos).mpr
    exact_mod_cast (show (n-k).choose r < n.choose r by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have h1 := Nat.choose_le_choose (s+1) (show m+1-k ≤ m by omega)
      have h2 := Nat.choose_pos (show s ≤ m by omega)
      rw [Nat.choose_succ_succ]
      exact h1.trans_lt (Nat.lt_add_of_pos_left h2))
  have total : HasSum (tailProb n r) (∑ k ∈ ks, c k * (1 - q k)⁻¹) := by
    have series (k) (hk : k ∈ ks) :
        HasSum (fun t : ℕ => c k * q k ^ t) (c k * (1 - q k)⁻¹) :=
      (hasSum_geometric_of_lt_one (by dsimp [q]; positivity) (hq k hk)).mul_left _
    exact (hasSum_sum series).congr_fun (fun t => tail_formula n r t)
  rw [expectedDraws, ← ENNReal.ofReal_tsum_of_nonneg (fun t => by unfold tailProb; positivity)
    total.summable, total.tsum_eq]
  congr 1
  apply sum_congr rfl
  intro k hk
  dsimp [c, q]
  congr 1
  rw [one_sub_div hpos.ne', inv_div]
