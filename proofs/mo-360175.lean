import OMAStatements.S_mo_360175

open OMA.S_mo_360175 Finset

private def eval360 {m N : ℕ} (p : Fin N → Option (Fin (2 * m)) ⊕ (Fin N × Fin N)) : ℕ → Finset ℕ
  | k => if hk : k < N then
      match p ⟨k, hk⟩ with
      | .inl none => ∅
      | .inl (some x) => {x.1}
      | .inr (i, j) => if i.1 < k ∧ j.1 < k then eval360 p i.1 ∪ eval360 p j.1 else ∅
    else ∅
termination_by k => k

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360175.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 8 * K + 8 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 3 * K * m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_two_pow
  have hNm : m ≤ N := by nlinarith
  let blk (T : Fin m → Finset (Fin m)) (i : Fin m) : Finset ℕ :=
    insert i.1 ((T i).image (fun j : Fin m => m + j.1))
  have hblkU (T : Fin m → Finset (Fin m)) (i : Fin m) : blk T i ⊆ range (2 * m) := by
    intro x hx; simp only [blk, mem_insert, mem_image] at hx
    rw [mem_range]; rcases hx with rfl | ⟨j, -, rfl⟩ <;> omega
  have hex : ∀ T : Fin m → Finset (Fin m),
      ∃ c : (Fin N → Option (Fin (2 * m)) ⊕ (Fin N × Fin N)) × (Fin m → Fin N),
        ∀ i : Fin m, eval360 c.1 (c.2 i).1 = blk T i := by
    intro T
    let A := univ.image (blk T)
    obtain ⟨F, hAF, hFc, hFcard⟩ := hC A
    let F' := F.filter (· ⊆ range (2 * m))
    have hAF' : A ⊆ F' := fun s hs => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨hAF hs, hblkU T i⟩
    have hAU : A.biUnion id ⊆ range (2 * m) := by
      intro x hx; obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hs; exact hblkU T i hxs
    have hF'N : F'.card ≤ N := by
      have h1 : A.card ≤ m := (card_image_le).trans (by simp)
      have h2 : (A.biUnion id).card ≤ 2 * m := (card_le_card hAU).trans (by simp)
      calc F'.card ≤ F.card := card_filter_le _ _
        _ ≤ C * (A.card + (A.biUnion id).card) := hFcard
        _ ≤ C * (m + 2 * m) := Nat.mul_le_mul_left _ (add_le_add h1 h2)
        _ ≤ N := by nlinarith
    have hF'c : UnionChain F' := by
      intro X hX h2
      obtain ⟨hXF, hXU⟩ := mem_filter.mp hX
      obtain ⟨Y, hY, Z, hZ, hYX, hZX, hYZ⟩ := hFc X hXF h2
      exact ⟨Y, mem_filter.mpr ⟨hY, (hYZ.symm ▸ subset_union_left).trans hXU⟩,
        Z, mem_filter.mpr ⟨hZ, (hYZ.symm ▸ subset_union_right).trans hXU⟩, hYX, hZX, hYZ⟩
    let L := F'.toList.mergeSort (fun a b => decide (a.card ≤ b.card))
    have hLlen : L.length = F'.card := by simp [L]
    have hLmem : ∀ X, X ∈ L ↔ X ∈ F' := fun X => by simp [L]
    have hLpw : L.Pairwise (fun a b => a.card ≤ b.card) :=
      List.pairwise_mergeSort' (r := fun a b : Finset ℕ => a.card ≤ b.card) F'.toList
    have hLlt : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
        L[j].card < L[i].card → j < i := fun hi hj hlt => by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact not_le_of_gt hlt ((List.pairwise_iff_getElem.mp hLpw) _ _ hi hj hgt)
    have hstep : ∀ s : Fin N, ∃ g : Option (Fin (2 * m)) ⊕ (Fin N × Fin N),
        ∀ (hs : s.1 < L.length), match g with
          | .inl none => L[s.1] = ∅
          | .inl (some x) => L[s.1] = {x.1}
          | .inr (i, j) => ∃ hi : i.1 < s.1, ∃ hj : j.1 < s.1,
              L[s.1] = L[i.1]'(hi.trans hs) ∪ L[j.1]'(hj.trans hs) := by
      intro s
      by_cases hs : s.1 < L.length
      · set X := L[s.1]
        have hXF' : X ∈ F' := (hLmem X).mp (List.getElem_mem hs)
        by_cases h2 : 2 ≤ X.card
        · obtain ⟨Y, hY, Z, hZ, hYX, hZX, hYZ⟩ := hF'c X hXF' h2
          obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem ((hLmem Y).mpr hY)
          obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem ((hLmem Z).mpr hZ)
          have hYi : i < s.1 := hLlt hs hi (by
            rw [hLi]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨by change Y ⊆ X; rw [hYZ]; exact subset_union_left, hYX⟩))
          have hZj : j < s.1 := hLlt hs hj (by
            rw [hLj]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨by change Z ⊆ X; rw [hYZ]; exact subset_union_right, hZX⟩))
          exact ⟨.inr (⟨i, by omega⟩, ⟨j, by omega⟩), fun _ => ⟨hYi, hZj, by simpa [hLi, hLj] using hYZ⟩⟩
        · rcases X.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
          · exact ⟨.inl none, fun _ => h0⟩
          · have hXx : X = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one.mp (by omega) y hy x hx⟩
            have hxm : x < 2 * m := mem_range.mp ((mem_filter.mp hXF').2 hx)
            exact ⟨.inl (some ⟨x, hxm⟩), fun _ => hXx⟩
      · exact ⟨.inl none, fun h => absurd h hs⟩
    let prog : Fin N → Option (Fin (2 * m)) ⊕ (Fin N × Fin N) := fun s => (hstep s).choose
    have heval : ∀ r : ℕ, (hr : r < L.length) → eval360 prog r = L[r] := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hr
        have hspec := (hstep ⟨r, by omega⟩).choose_spec hr
        rw [eval360, dif_pos (by omega : r < N)]
        change (match prog ⟨r, by omega⟩ with
          | .inl none => ∅
          | .inl (some x) => {x.1}
          | .inr (i, j) => if i.1 < r ∧ j.1 < r then eval360 prog i.1 ∪ eval360 prog j.1 else ∅)
          = L[r]
        cases hpg : prog ⟨r, by omega⟩ with
        | inl o => cases o with
          | none => exact (by simpa [prog, hpg] using hspec : L[r] = ∅).symm
          | some x => exact (by simpa [prog, hpg] using hspec : L[r] = {x.1}).symm
        | inr ij =>
          obtain ⟨hi, hj, hU⟩ := by simpa [prog, hpg] using hspec
          dsimp only
          rw [if_pos ⟨hi, hj⟩, ih ij.1.1 hi (by omega), ih ij.2.1 hj (by omega), ← hU]
    have hidx : ∀ i : Fin m, ∃ s : Fin N, eval360 prog s.1 = blk T i := by
      intro i
      have hmem : blk T i ∈ L := (hLmem _).mpr (hAF' (mem_image_of_mem _ (mem_univ i)))
      obtain ⟨r, hr, hLr⟩ := List.getElem_of_mem hmem
      exact ⟨⟨r, by omega⟩, (heval r hr).trans hLr⟩
    exact ⟨(prog, fun i => (hidx i).choose), fun i => (hidx i).choose_spec⟩
  let code : (Fin m → Finset (Fin m)) →
      (Fin N → Option (Fin (2 * m)) ⊕ (Fin N × Fin N)) × (Fin m → Fin N) := fun T => (hex T).choose
  have hinj : Function.Injective code := by
    intro T T' hTT
    funext i; ext j
    have h1 : blk T i = blk T' i := by
      rw [← (hex T).choose_spec i, ← (hex T').choose_spec i]; exact congrArg (fun c => eval360 c.1 (c.2 i).1) hTT
    have recT (S : Fin m → Finset (Fin m)) : j ∈ S i ↔ m + j.1 ∈ blk S i := by
      simp only [blk, mem_insert, mem_image]
      constructor
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      · rintro (h | ⟨j', hj', he⟩)
        · have := i.isLt; omega
        · exact (Fin.ext (by omega) : j' = j) ▸ hj'
    rw [recT T, recT T', h1]
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_option, ← pow_mul] at hcard
  have hB : 2 * m + 1 + N * N ≤ (2 * N) ^ 2 := by nlinarith
  have h1 : (2 * m + 1 + N * N) ^ N * N ^ m ≤ (2 * N) ^ (3 * N) := by
    calc _ ≤ ((2 * N) ^ 2) ^ N * (2 * N) ^ N :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hB N)
            ((Nat.pow_le_pow_left (by omega : N ≤ 2 * N) m).trans (Nat.pow_le_pow_right (by omega) hNm))
      _ = (2 * N) ^ (3 * N) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2N : 2 * N ≤ 2 ^ (3 + K + k) := by
    have hK' : K < 2 ^ K := Nat.lt_two_pow_self
    rw [show 2 ^ (3 + K + k) = 8 * 2 ^ K * m by rw [hm, pow_add, pow_add]; norm_num]
    nlinarith
  have hcore : (3 + K + k) * (9 * K) < m := by
    have hK' : K < 2 ^ K := Nat.lt_two_pow_self
    have hpow : (2 ^ K) ^ 2 ≤ (2 ^ K) ^ 8 := Nat.pow_le_pow_right Nat.one_le_two_pow (by norm_num)
    have hm_eq : m = 256 * (2 ^ K) ^ 8 := by
      rw [hm, hk, pow_add, mul_comm 8 K, pow_mul]; norm_num; ring
    nlinarith
  have hlt : (2 * N) ^ (3 * N) < 2 ^ (m * m) := by
    calc (2 * N) ^ (3 * N) ≤ (2 ^ (3 + K + k)) ^ (3 * N) := Nat.pow_le_pow_left h2N _
      _ = 2 ^ ((3 + K + k) * (9 * K) * m) := by rw [← pow_mul]; congr 1; rw [hN]; ring
      _ < 2 ^ (m * m) := Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_right hcore (by omega))
  omega
