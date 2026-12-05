import OMAStatements.S_mo_150548

open scoped BigOperators

open OMA.S_mo_150548

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem agrees_univ {x y : V → W} : agrees Finset.univ x y ↔ x = y := by
  simp [agrees, funext_iff]

private theorem agrees_insert {S : Finset V} {i : V} (hi : i ∉ S)
    (x y : V → W) (z : W) :
    agrees (insert i S) y (Function.update x i z) ↔ y i = z ∧ agrees S y x := by
  have H (j : V) (hj : j ∈ S) : j ≠ i := fun e ↦ hi (e ▸ hj)
  constructor
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa using h i (Finset.mem_insert_self _ _)
    · simpa [Function.update_of_ne (H j hj)] using h j (Finset.mem_insert_of_mem hj)
  · rintro ⟨hz,h⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa using hz
    · simpa [Function.update_of_ne (H j hj)] using h j hj

private theorem face_local (L : Finset (Finset W)) (s : Finset V) : IsLocal (faceFactor L s) := by
  intro x y h
  have E : s.image x = s.image y := Finset.image_congr h
  simp [faceFactor,E]

private theorem prod_faces (L : Finset (Finset W)) (M : List (Finset V)) (x : V → W) :
    val (M.map (faceFactor L)) x = if ∀ s ∈ M, s.image x ∈ L then 1 else 0 := by
  induction M with
  | nil => simp [val]
  | cons s M ih =>
    rw [List.map_cons]
    change (faceFactor L s).value x * val (M.map (faceFactor L)) x = _
    rw [ih]
    simp only [faceFactor, List.forall_mem_cons]
    split_ifs <;> simp_all

private theorem total_completions (K : Finset (Finset V)) (L : Finset (Finset W))
    (M : List (Finset V)) (hL : DownwardClosed L) (hM : ∀ s ∈ M, s ∈ K)
    (hK : ∀ s ∈ K, ∃ t ∈ M, s ⊆ t) (S : Finset V) (x : V → W) :
    val (M.map (faceFactor L)) x = (if Valid K L x then 1 else 0) ∧
    (∀ f ∈ M.map (faceFactor L), IsLocal f) ∧
    total Sᶜ (M.map (faceFactor L)) x = completions K L S x := by
  have H (y : V → W) : (∀ s ∈ M, s.image y ∈ L) ↔ Valid K L y := by
    refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ h s (hM s hs)⟩
    obtain ⟨t,ht,hs⟩ := hK s hs
    exact hL _ (h t ht) _ (Finset.image_subset_image hs)
  have E (y : V → W) : val (M.map (faceFactor L)) y = if Valid K L y then 1 else 0 := by
    simp only [prod_faces, H]
  refine ⟨E x, ?_, ?_⟩
  · intro f hf
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact face_local L s
  · unfold total completions
    calc
      _ = ∑ y : V → W, if Valid K L y ∧ agrees S y x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [compl_compl, E]
        split_ifs <;> simp_all
      _ = _ := by
        simpa using (Finset.sum_boole (R := ℕ) (fun y : V → W ↦ Valid K L y ∧ agrees S y x)
          Finset.univ)

private theorem completion_partition (K : Finset (Finset V)) (L : Finset (Finset W))
    (S : Finset V) (i : V) (x : V → W) (hi : i ∉ S) :
    (∑ z : W, completions K L (insert i S) (Function.update x i z)) = completions K L S x := by
  unfold completions
  let T := Finset.univ.filter (fun y : V → W ↦ Valid K L y ∧ agrees S y x)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : V → W ↦ y i)
    (s := T) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext y
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, agrees_insert hi]
  tauto

private theorem telescope_counts (K : Finset (Finset V)) (L : Finset (Finset W)) (N : ℕ)
    (S : ℕ → Finset V) (x : V → W) (h0 : S 0 = ∅) (hN : S N = Finset.univ)
    (hp : 0 < completions K L ∅ x) :
    (∏ k ∈ Finset.range N, (completions K L (S (k+1)) x : ℚ) /
          completions K L (S k) x) =
        if Valid K L x then 1 / (completions K L ∅ x : ℚ) else 0 := by
  let C (k : ℕ) := (completions K L (S k) x : ℚ)
  have H (T : Finset V) (hx : Valid K L x) : 0 < completions K L T x := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, fun _ _ ↦ rfl⟩⟩
  have hfull : completions K L Finset.univ x = (if Valid K L x then 1 else 0) := by
    unfold completions
    simp only [agrees_univ]
    split_ifs with h
    · have he : Finset.univ.filter (fun y : V → W ↦ Valid K L y ∧ y = x) = {x} := by
        ext y
        by_cases H : y = x <;> simp_all
      rw [he,Finset.card_singleton]
    · have he : Finset.univ.filter (fun y : V → W ↦ Valid K L y ∧ y = x) = ∅ := by
        ext y
        by_cases H : y = x <;> simp_all
      rw [he,Finset.card_empty]
  change (∏ k ∈ Finset.range N, C (k+1) / C k) = _
  split_ifs with hx
  · have Cpos (k : ℕ) : C k ≠ 0 := by
      have hh : (completions K L (S k) x : ℚ) ≠ 0 := by exact_mod_cast (H (S k) hx).ne'
      exact hh
    have hprod (n : ℕ) : (∏ k ∈ Finset.range n, C (k+1) / C k) = C n / C 0 := by
      induction n with
      | zero => simp [Cpos]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih]
        field_simp [Cpos n]
    rw [hprod]
    simp [C,hN,h0,hfull,hx]
  · have hz : C N = 0 := by simp [C,hN,hfull,hx]
    have hn0 : C 0 ≠ 0 := by
      change (completions K L (S 0) x : ℚ) ≠ 0
      rw [h0]
      exact_mod_cast hp.ne'
    have hex : ∃ k < N, C (k+1) = 0 := by
      cases N with
      | zero => exact (hn0 hz).elim
      | succ n => exact ⟨n, Nat.lt_succ_self n, hz⟩
    obtain ⟨k,hk,hz⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hz])

private theorem self_positive (K : Finset (Finset V)) :
    0 < completions K K ∅ (id : V → V) := by
  apply Finset.card_pos.mpr
  exact ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Valid], by simp [agrees]⟩⟩

private theorem scope_mem (F : List (Factor V W)) (i : V) :
    i ∈ scopeUnion F ↔ ∃ f ∈ F, i ∈ f.scope := by
  induction F with
  | nil => simp [scopeUnion]
  | cons f F ih =>
    change i ∈ f.scope ∪ scopeUnion F ↔ _
    simp [ih]

private theorem val_local (F : List (Factor V W)) (h : ∀ f ∈ F, IsLocal f)
    (x y : V → W) (hxy : agrees (scopeUnion F) x y) : val F x = val F y := by
  unfold val
  congr 1
  apply List.map_congr_left
  intro f hf
  exact h f hf x y (fun i hi ↦ hxy i ((scope_mem F i).mpr ⟨f,hf,hi⟩))

private theorem split_val (F : List (Factor V W)) (i : V) (x : V → W) :
    val (bucket F i) x * val (outside F i) x = val F x := by
  induction F with
  | nil => simp [bucket,outside,val]
  | cons f F ih =>
    by_cases hf : i ∈ f.scope
    · simp [bucket, outside, val, hf] at ih ⊢
      rw [mul_assoc, ih]
    · simp [bucket, outside, val, hf] at ih ⊢
      rw [mul_left_comm, ih]

private theorem elimination (F : List (Factor V W)) (i : V) (h : ∀ f ∈ F, IsLocal f) :
    IsLocal (eliminate F i) ∧ ∀ x,
        val (eliminate F i :: outside F i) x = ∑ z : W, val F (Function.update x i z) := by
  have hB : ∀ f ∈ bucket F i, IsLocal f := by
    intro f hf
    exact h f ((List.mem_filter.mp hf).1)
  have hO : ∀ x z, val (outside F i) (Function.update x i z) = val (outside F i) x := by
    intro x z
    apply val_local _ (fun f hf ↦ h f (List.mem_filter.mp hf).1)
    intro j hj
    have H : j ≠ i := by
      rintro rfl
      obtain ⟨f,hf,hfi⟩ := (scope_mem _ _).mp hj
      simpa [outside, hfi] using hf
    exact Function.update_of_ne H _ _
  constructor
  · intro x y hxy
    apply Finset.sum_congr rfl
    intro z _
    apply val_local _ hB
    intro j hj
    by_cases H : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne H]
      exact hxy j (Finset.mem_erase.mpr ⟨H,hj⟩)
  · intro x
    change (∑ z : W, val (bucket F i) (Function.update x i z)) * val (outside F i) x = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [← hO x z, split_val]

private theorem total_insert (F : List (Factor V W)) (S : Finset V) (i : V) (hi : i ∉ S)
    (x : V → W) (h : ∀ f ∈ F, IsLocal f) :
    total S (eliminate F i :: outside F i) x = total (insert i S) F x := by
  unfold total
  simp_rw [← Finset.sum_filter, (elimination F i h).2]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise _ (fun y : V → W ↦ y i) (val F)]
  apply Finset.sum_congr rfl
  intro z _
  refine Finset.sum_bij' (fun y _ ↦ Function.update y i z)
    (fun y _ ↦ Function.update y i (x i)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    intro j hj
    have H : j ≠ i ∧ j ∉ S := by simpa only [Finset.mem_insert, not_or] using (Finset.mem_compl.mp hj)
    rw [Function.update_of_ne H.1]
    exact (Finset.mem_filter.mp hy).2 j (Finset.mem_compl.mpr H.2)
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro j hj
    by_cases H : j = i
    · subst j
      simp
    · rw [Function.update_of_ne H]
      apply (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 j
      exact Finset.mem_compl.mpr (by simp [H, Finset.mem_compl.mp hj])
  · intro y hy
    funext j
    by_cases H : j = i
    · subst j
      simpa using ((Finset.mem_filter.mp hy).2 i (Finset.mem_compl.mpr hi)).symm
    · simp [Function.update_of_ne H]
  · intro y hy
    funext j
    by_cases H : j = i
    · subst j
      simpa using (Finset.mem_filter.mp hy).2.symm
    · simp [Function.update_of_ne H]
  · intro y _
    rfl

private theorem eval_all (F : List (Factor V W)) (is : List V) (x : V → W) (hN : is.Nodup)
    (h : ∀ f ∈ F, IsLocal f) : val (eliminateAll is F) x = total is.toFinset F x := by
  induction is generalizing F with
  | nil =>
    simp [eliminateAll, total, agrees_univ, eq_comm]
  | cons i is ih =>
    obtain ⟨hi,hN⟩ := List.nodup_cons.mp hN
    rw [eliminateAll, ih _ hN, List.toFinset_cons]
    · exact total_insert F is.toFinset i (by simpa using hi) x h
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact (elimination F i h).1
      · exact h f (List.mem_filter.mp hf).1

private theorem from_table (f : Factor V W) (h : IsLocal f) :
    Fintype.card (f.scope → W) = Fintype.card W ^ f.scope.card ∧
      ∀ w x, fromTable f w (fun i ↦ x i) = f.value x := by
  constructor
  · simp [Fintype.card_fun]
  · intro w x
    apply h
    intro i hi
    simp [hi]

theorem OMA.solution : type_of% @OMA.S_mo_150548.main := by
  intro V W _ _ _ _
  exact ⟨total_completions, completion_partition, telescope_counts, self_positive,
    elimination, eval_all, from_table⟩
