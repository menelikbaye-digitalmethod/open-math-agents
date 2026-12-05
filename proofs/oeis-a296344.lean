import OMAStatements.S_oeis_a296344

namespace OMA.S_oeis_a296344

private theorem moves_succ (k : ℕ) : moves (k + 1) = moves k ++ ringMoves (k + 1) := by
  simp [moves, List.range_succ, List.flatMap_append]

private theorem len_ge (k : ℕ) : k + 1 ≤ (moves k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [moves_succ]
    simp [ringMoves]
    omega

private theorem take_moves (i k : ℕ) (h : i ≤ (moves k).length) :
    (moves i).take i = (moves k).take i := by
  have stab : ∀ d l : ℕ, i ≤ (moves l).length →
      (moves (l + d)).take i = (moves l).take i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro l hl
      rw [Nat.add_succ, moves_succ, List.take_append_of_le_length]
      · exact ih l hl
      · have hp : (moves (l + d)).take i = (moves l).take i := ih l hl
        have := congrArg List.length hp
        simp only [List.length_take] at this
        omega
  rcases le_total i k with hi | hk
  · simpa [Nat.add_sub_of_le hi] using (stab (k-i) i (by have := len_ge i; omega)).symm
  · simpa [Nat.add_sub_of_le hk] using stab (i-k) k h

private theorem moves_sum (k : ℕ) : (moves k).sum = ((k : ℤ) + 1, -(k : ℤ)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [moves_succ]
    simp [ringMoves, List.sum_append, ih]; omega

private theorem ring_eq (k : ℕ) : ringMoves (k+1) =
    List.replicate k (0,1) ++ List.replicate (k+1) (-1,1) ++
    List.replicate (k+1) (-1,0) ++ List.replicate (k+1) (0,-1) ++
    List.replicate (k+1) (1,-1) ++ List.replicate (k+2) (1,0) := by
  simp only [ringMoves, Nat.add_sub_cancel]
  simp only [show k + 2 = (k+1) + 1 by omega, List.replicate_add]
  simp only [List.append_assoc]
  rfl

-- Each capped length counts the steps taken along one side of the ring.
private theorem ring_take (k t : ℕ) :
    let u := min t k
    let v := min (t-k) (k+1)
    let w := min (t-k-(k+1)) (k+1)
    let x := min (t-k-(k+1)-(k+1)) (k+1)
    let y := min (t-k-(k+1)-(k+1)-(k+1)) (k+1)
    let z := min (t-k-(k+1)-(k+1)-(k+1)-(k+1)) (k+2)
    ((ringMoves (k+1)).take t).sum =
      (-(v : ℤ) - (w : ℤ) + (y : ℤ) + (z : ℤ),
        (u : ℤ) + (v : ℤ) - (x : ℤ) - (y : ℤ)) := by
  simp [ring_eq, List.take_append, List.sum_append]
  constructor <;> ring

private def vertex (k : ℕ) := (moves k).length + (2*k+1)

private theorem pos_ring (k j : ℕ) (hj : j ≤ (moves (k+1)).length)
    (hl : (moves k).length ≤ j) :
    pos j = ((k : ℤ)+1, -(k : ℤ)) + ((ringMoves (k+1)).take (j-(moves k).length)).sum := by
  unfold pos
  rw [take_moves j (k+1) hj, moves_succ, List.take_append,
    List.take_of_length_le hl, List.sum_append, moves_sum]

private theorem vert_le (k : ℕ) : vertex k ≤ (moves (k+1)).length := by
  rw [moves_succ, ring_eq]
  simp [vertex]
  omega

private theorem vert_pos (k : ℕ) : pos (vertex k) = (0, (k : ℤ)+1) := by
  rw [pos_ring k _ (vert_le k) (by simp [vertex]), ring_take]
  simp only [vertex, Nat.add_sub_cancel_left, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega

private theorem earlier_bound (k : ℕ) {j : ℕ} (hj : j < (moves k).length) :
    (pos j).2 ≤ (k : ℤ) ∧ (pos j).1 + (pos j).2 ≤ (k : ℤ) := by
  induction k with
  | zero =>
    have : j = 0 := by change j < 1 at hj; omega
    subst j
    decide
  | succ k ih =>
    by_cases h : j < (moves k).length
    · have := ih h
      omega
    · rw [pos_ring k j (by omega) (by omega), ring_take]
      simp only [Prod.mk_add_mk]
      generalize j - (moves k).length = t
      constructor
      · omega
      · by_cases ht : t ≤ k + 4*(k+1)
        · have hz : t-k-(k+1)-(k+1)-(k+1)-(k+1) = 0 := by omega
          simp only [hz, Nat.zero_min, Nat.cast_zero, add_zero]
          omega
        · have hw : min (t-k-(k+1)) (k+1) = k+1 := by omega
          have hx : min (t-k-(k+1)-(k+1)) (k+1) = k+1 := by omega
          rw [hw, hx]
          omega

-- Earlier rings cannot meet either transverse line through the vertex.
private theorem blocker_geom {k j : ℕ} (hj : j < vertex k)
    (hc : Collinear (pos j) (pos (vertex k))) (hq : (pos j).1 ≠ 0) :
    0 < (pos j).1 ∧ 0 ≤ (pos j).2 ∧ (pos j).1 + (pos j).2 = (k : ℤ)+1 := by
  unfold Collinear at hc
  rw [vert_pos] at hc
  simp only [zero_add] at hc
  by_cases hl : j < (moves k).length
  · have := earlier_bound k hl
    rcases hc with h | h | h <;> omega
  · have hp := pos_ring k j (by have := vert_le k; omega) (by omega)
    rw [ring_take] at hp
    have ht : j - (moves k).length < 2*k+1 := by unfold vertex at hj; omega
    generalize j - (moves k).length = t at hp ht
    have hw : t-k-(k+1) = 0 := by omega
    simp only [hw, Nat.zero_sub, Nat.zero_min, Nat.cast_zero, sub_zero, add_zero,
      Prod.mk_add_mk] at hp
    rw [hp] at hc ⊢
    simp only at hc ⊢
    rcases hc with h | h | h <;> omega


private theorem tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem tab_get {j n : ℕ} (hj : j < n) : (tab n).getD j 0 = a j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < n
    · rw [tab, List.getD_append _ _ _ _ (by simpa [tab_len] using h)]
      exact ih h
    · have : j = n := by omega
      subst j
      rfl

private theorem a_eq (n : ℕ) :
    a n = sInf {m : ℕ | ∀ j < n, Collinear (pos j) (pos n) → a j ≠ m} := by
  change (tab (n+1)).getD n 0 = _
  rw [tab, List.getD_append_right _ _ _ _ (by simp [tab_len])]
  simp only [tab_len, Nat.sub_self, List.getD_cons_zero]
  congr 1
  ext m
  exact ⟨fun h j hj hc => tab_get hj ▸ h j hj hc,
    fun h j hj hc => (tab_get hj).symm ▸ h j hj hc⟩

open Finset BigOperators

private theorem a_ne {i j : ℕ} (hne : i ≠ j) (hc : Collinear (pos i) (pos j)) :
    a i ≠ a j := by
  have forward : ∀ i j, i < j → Collinear (pos i) (pos j) → a i ≠ a j := by
    intro i j hij hcol
    have hnon : {m : ℕ | ∀ k < j, Collinear (pos k) (pos j) → a k ≠ m}.Nonempty := by
      refine ⟨(∑ k ∈ range j, a k) + 1, ?_⟩
      intro k hk _
      have : a k ≤ ∑ l ∈ range j, a l :=
        single_le_sum (fun l _ => Nat.zero_le (a l)) (mem_range.mpr hk)
      omega
    rw [a_eq j]
    exact Nat.sInf_mem hnon i hij hcol
  rcases lt_or_gt_of_ne hne with h | h
  · exact forward i j h hc
  · exact (forward j i h (by
      rcases hc with hc | hc | hc
      · exact Or.inl hc.symm
      · exact Or.inr (Or.inl hc.symm)
      · exact Or.inr (Or.inr hc.symm))).symm

-- An injective coordinate list omits exactly N - T integers from the ambient range.
private theorem coordinate_sum_bound {N T : ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f ↑(range T)) (hb : ∀ i < T, f i < N) :
    (∑ i ∈ range N, i) ≤ (∑ i ∈ range T, f i) + (N-T)*N := by
  let S := (range T).image f
  have hs : S ⊆ range N := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hb j (mem_range.mp hj))
  have hc : S.card = T := by rw [show S = (range T).image f from rfl, card_image_of_injOn hf, card_range]
  have hsum := sum_sdiff (f := id) hs
  have hbound := sum_le_card_nsmul (range N \ S) id N
    (fun i hi => (mem_range.mp (mem_sdiff.mp hi).1).le)
  rw [card_sdiff_of_subset hs, card_range, hc, nsmul_eq_mul] at hbound
  rw [show S = (range T).image f from rfl, sum_image hf] at hsum
  change (∑ i ∈ range N \ S, i) + (∑ i ∈ range T, f i) = (∑ i ∈ range N, i) at hsum
  change (∑ i ∈ range N \ S, i) ≤ (N-T)*N at hbound
  rw [← hsum]
  omega

private theorem no_blocker_family (B : ℕ) (f g : ℕ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i, f i + g i = B+i+1) : False := by
  let T := 4*B+8
  let N := B+T+1
  have hb (i : ℕ) (hi : i < T) : f i < N ∧ g i < N := by
    have := hfg i
    dsimp [N]
    omega
  have h₁ := coordinate_sum_bound f hf.injOn (fun i hi => (hb i hi).1)
  have h₂ := coordinate_sum_bound g hg.injOn (fun i hi => (hb i hi).2)
  have hsum : (∑ i ∈ range T, f i) + (∑ i ∈ range T, g i) =
      T*(B+1) + ∑ i ∈ range T, i := by
    rw [← sum_add_distrib]
    simp only [hfg]
    simp_rw [show ∀ i, B+i+1 = (B+1)+i by omega]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rfl
  have hn := sum_range_id_mul_two N
  have ht := sum_range_id_mul_two T
  have hdiff : N-T = B+1 := by
    dsimp [N]
    omega
  have hn' : N-1 = B+T := by dsimp [N]
  have ht' : T-1 = 4*B+7 := by dsimp [T]
  rw [hdiff] at h₁ h₂
  rw [hn'] at hn
  rw [ht'] at ht
  have h := Nat.add_le_add h₁ h₂
  dsimp [N, T] at h hn ht hsum
  nlinarith only [h, hn, ht, hsum, Nat.zero_le B, Nat.zero_le (B*B)]

private theorem exists_on_line (m : ℕ) : ∃ i, (pos i).1 = 0 ∧ a i = m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hmissing
    have hex : ∀ l : Fin m, ∃ i, (pos i).1 = 0 ∧ a i = l.val :=
      fun l => ih l.val l.isLt
    choose ind hind using hex
    let B := ∑ l : Fin m, ind l
    have hprev (k l : ℕ) (hk : B ≤ k) (hl : l < m) : a (vertex k) ≠ l := by
      let t : Fin m := ⟨l, hl⟩
      have ht : ind t ≤ B :=
        single_le_sum (fun l _ => Nat.zero_le (ind l)) (mem_univ t)
      have hv : k < vertex k := by unfold vertex; omega
      have hne : ind t ≠ vertex k := by omega
      have hc : Collinear (pos (ind t)) (pos (vertex k)) :=
        Or.inr (Or.inl (by rw [vert_pos]; exact (hind t).1))
      simpa only [(hind t).2] using (a_ne hne hc).symm
    -- Once every smaller value has appeared on the line, each later vertex needs a blocker.
    have hall (i : ℕ) : ∃ j < vertex (B+i),
        Collinear (pos j) (pos (vertex (B+i))) ∧ a j = m := by
      by_contra hn
      push Not at hn
      have ham : a (vertex (B+i)) ≤ m := by
        rw [a_eq]
        exact Nat.sInf_le hn
      have hne : a (vertex (B+i)) ≠ m := fun he =>
        hmissing ⟨vertex (B+i), by rw [vert_pos]; exact ⟨rfl, he⟩⟩
      exact hprev (B+i) _ (by omega) (by omega) rfl
    choose j hj hcol using hall
    have geom (i : ℕ) : 0 < (pos (j i)).1 ∧ 0 ≤ (pos (j i)).2 ∧
        (pos (j i)).1 + (pos (j i)).2 = (B : ℤ)+i+1 := by
      have h := blocker_geom (hj i) (hcol i).1
        (fun hz => hmissing ⟨j i, hz, (hcol i).2⟩)
      push_cast at h
      exact h
    let f (i : ℕ) := (pos (j i)).1.toNat
    let g (i : ℕ) := (pos (j i)).2.toNat
    have hf (i : ℕ) : (f i : ℤ) = (pos (j i)).1 := Int.toNat_of_nonneg (geom i).1.le
    have hg (i : ℕ) : (g i : ℤ) = (pos (j i)).2 := Int.toNat_of_nonneg (geom i).2.1
    have jin : Function.Injective j := by
      intro x y h
      have hx := (geom x).2.2
      have hy := (geom y).2.2
      rw [h] at hx
      omega
    have distinct {x y : ℕ} (hne : x ≠ y) (hc : Collinear (pos (j x)) (pos (j y))) : False :=
      a_ne (fun h => hne (jin h)) hc ((hcol x).2.trans (hcol y).2.symm)
    apply no_blocker_family B f g
    · intro x y h
      by_contra hne
      apply distinct hne
      exact Or.inr (Or.inl (by rw [← hf, ← hf, h]))
    · intro x y h
      by_contra hne
      apply distinct hne
      exact Or.inl (by rw [← hg, ← hg, h])
    · intro i
      have := (geom i).2.2
      rw [← hf, ← hg] at this
      omega

private theorem spoke_permutation : ∀ m : ℕ, ∃! i : ℕ, (pos i).1 = 0 ∧ a i = m := by
  intro m
  obtain ⟨i, hi⟩ := exists_on_line m
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hn
  exact a_ne hn (Or.inr (Or.inl (hj.1.trans hi.1.symm))) (hj.2.trans hi.2.symm)

end OMA.S_oeis_a296344

theorem OMA.solution : type_of% @OMA.S_oeis_a296344.main :=
  OMA.S_oeis_a296344.spoke_permutation
