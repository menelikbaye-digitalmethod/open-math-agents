import OMAStatements.S_oeis_a237424

open OMA.S_oeis_a237424

private theorem repEq (n : ℕ) : 9 * repunit n + 1 = 10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repunit, pow_succ, ← ih]
    ring

private def column (es : List ℕ) (i : ℕ) : ℕ :=
  es.countP fun e => decide (i < e)

private def columns (es : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map (column es)

private theorem colMono (es : List ℕ) {i j : ℕ} (h : i ≤ j) :
    column es j ≤ column es i := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [column, List.countP_cons] at *
    split <;> split <;> simp_all <;> omega

private theorem colsValue (k : ℕ) (es : List ℕ) (he : ∀ e ∈ es, e ≤ k) :
    Nat.ofDigits 10 (columns es k) = (es.map repunit).sum := by
  induction k generalizing es with
  | zero =>
    simp only [columns, List.range_zero, List.map_nil, Nat.ofDigits_nil]
    induction es with
    | nil => rfl
    | cons e es ih =>
      have hz : e = 0 := Nat.eq_zero_of_le_zero (he e (by simp))
      have htail := ih (fun x hx => he x (by simp [hx]))
      rw [List.map_cons,List.sum_cons,hz,repunit,← htail]
  | succ k ih =>
    simp only [columns, List.range_succ_eq_map, List.map_cons, Nat.ofDigits_cons, List.map_map]
    have hcol : column es ∘ Nat.succ = column (es.map Nat.pred) := by
      funext j
      unfold column
      rw [List.countP_map]
      apply congrArg (fun f : ℕ → Bool => es.countP f)
      funext e
      change decide (j.succ < e) = decide (j < e.pred)
      have hb : j.succ < e ↔ j < e.pred := by cases e <;> simp
      simp [hb]
    rw [hcol]
    change column es 0 + 10*Nat.ofDigits 10 (columns (es.map Nat.pred) k) = _
    rw [ih _ (by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      have h := he v hv
      cases v with
      | zero => simp
      | succ v => simpa only [Nat.pred_succ, Nat.succ_le_succ_iff] using h)]
    clear he hcol
    induction es with
    | nil => rfl
    | cons e es ih' =>
      cases e with
      | zero => simpa [column, repunit] using ih'
      | succ e =>
        simp only [column, List.countP_cons, Nat.zero_lt_succ, decide_true, if_true, List.map_cons,
          Nat.pred_succ, List.sum_cons, repunit] at *
        omega

private theorem goodRepSum (es : List ℕ) (hlen : es.length ≤ 8) :
    IncreasingDigits (1 + (es.map repunit).sum) := by
  let k := es.sum + 1
  have bound (e : ℕ) (he : e ∈ es) : e ≤ k := by
    exact (List.le_sum_of_mem he).trans (Nat.le_succ _)
  have hvalue := colsValue k es bound
  have hcols : columns es k = column es 0 :: (List.range es.sum).map (column es ∘ Nat.succ) := by
    simp [columns,k,List.range_succ_eq_map,List.map_map]
  let tail := (List.range es.sum).map (column es ∘ Nat.succ)
  refine ⟨(1+column es 0)::tail, ?_, ?_, ?_⟩
  · rw [hcols, Nat.ofDigits_cons] at hvalue
    rw [Nat.ofDigits_cons, ← hvalue]
    dsimp [tail]
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have h := List.countP_le_length (l := es) (p := fun e => decide (0 < e))
      change column es 0 ≤ es.length at h
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have h := List.countP_le_length (l := es) (p := fun e => decide (i.succ < e))
      change column es i.succ ≤ es.length at h
      exact (h.trans hlen).trans_lt (by decide)
  · apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact (colMono es (Nat.zero_le i.succ)).trans (by omega)
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h =>
        colMono es (Nat.succ_le_succ h.le))

private theorem wholeGood {x y : ℕ} (hx : x ∈ whole) (hy : y ∈ whole) :
    IncreasingDigits (x*y) := by
  obtain ⟨a,b,ha⟩ := hx
  obtain ⟨c,d,hc⟩ := hy
  have hm := congrArg₂ (· * ·) ha hc
  have hrep : x*y = 1 + ([a+c,a+d,a,b+c,b+d,b,c,d].map repunit).sum := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hAC := repEq (a+c)
    have hAD := repEq (a+d)
    have hBC := repEq (b+c)
    have hBD := repEq (b+d)
    rw [pow_add] at hAC hAD hBC hBD
    have hA := repEq a
    have hB := repEq b
    have hC := repEq c
    have hD := repEq d
    nlinarith
  rw [hrep]
  exact goodRepSum _ (by simp)

private theorem replicateValue (k c : ℕ) :
    Nat.ofDigits 10 (List.replicate k c) = c * repunit k := by
  induction k with
  | zero => simp [repunit]
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, repunit]; ring

private theorem twiceLeft (k : ℕ) : IncreasingDigits (2 * (1+3*repunit k)) := by
  cases k with
  | zero =>
    refine ⟨[2], rfl, by simp, by simp⟩
  | succ k =>
    refine ⟨8 :: List.replicate k 6, ?_, by simp, ?_⟩
    · rw [Nat.ofDigits_cons, replicateValue, repunit]
      ring
    · simp [List.pairwise_cons, List.pairwise_replicate]

private theorem twiceRight (k : ℕ) : IncreasingDigits (2 * (1+6*repunit k)) := by
  cases k with
  | zero =>
    refine ⟨[2], rfl, by simp, by simp⟩
  | succ k =>
    let tail := List.replicate k 3 ++ [1]
    refine ⟨4 :: tail, ?_, ?_, ?_⟩
    · rw [Nat.ofDigits_cons]
      unfold tail
      rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton,
        replicateValue, ← repEq k, repunit]
      ring
    · simp [tail]
      intro a ha
      omega
    · simp [tail,List.pairwise_cons,List.pairwise_append,List.pairwise_replicate]
      intro a ha
      omega

private theorem leftWhole : leftFamily ⊆ whole := by
  rintro x ⟨k,rfl⟩
  refine ⟨k,0,?_⟩
  rw [← repEq k]
  ring

private theorem rightWhole : rightFamily ⊆ whole := by
  rintro x ⟨k,rfl⟩
  refine ⟨k,k,?_⟩
  rw [← repEq k]
  ring

private theorem repMono : StrictMono repunit := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [repunit]
  omega

private theorem leftOutside : (leftFamily \ rightFamily).Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f := fun k : ℕ => 1 + 3*repunit (k+1)) (by
      intro a b h
      dsimp at h
      have he : repunit (a+1) = repunit (b+1) := by omega
      have := repMono.injective he
      omega))
  rintro x ⟨k,rfl⟩
  refine ⟨⟨k+1,rfl⟩, ?_⟩
  rintro ⟨j,hj⟩
  cases j <;> simp only [repunit] at hj <;> omega

private theorem rightOutside : (rightFamily \ leftFamily).Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f := fun k : ℕ => 1 + 6*repunit (k+1)) (by
      intro a b h
      dsimp at h
      have he : repunit (a+1) = repunit (b+1) := by omega
      have := repMono.injective he
      omega))
  rintro x ⟨k,rfl⟩
  refine ⟨⟨k+1,rfl⟩, ?_⟩
  rintro ⟨j,hj⟩
  cases j <;> simp only [repunit] at hj <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a237424.main) := by
  intro h
  let B := insert 2 (leftFamily ∪ rightFamily)
  have hB : HasProperty B := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases hx with rfl | ⟨k,hk⟩ | ⟨k,hk⟩
      · decide
      · change 1+3*repunit k = x at hk
        omega
      · change 1+6*repunit k = x at hk
        omega
    · intro x hx y hy
      rcases hx with rfl | hx
      · rcases hy with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
        · exact ⟨[4],rfl,by simp,by simp⟩
        · exact twiceLeft k
        · exact twiceRight k
      · rcases hy with rfl | hy
        · rw [mul_comm]
          rcases hx with ⟨k,rfl⟩ | ⟨k,rfl⟩
          · exact twiceLeft k
          · exact twiceRight k
        · exact wholeGood (hx.elim (fun hh => leftWhole hh) (fun hh => rightWhole hh))
            (hy.elim (fun hh => leftWhole hh) (fun hh => rightWhole hh))
  let C := {s : Set ℕ | HasProperty s}
  have chainBound (c : Set (Set ℕ)) (hc : c ⊆ C) (hchain : IsChain (· ⊆ ·) c) :
      ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_⟩
    · rintro x ⟨s,hs,hx⟩
      exact (hc hs).1 x hx
    · rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩
      rcases hchain.total hs ht with hst | hts
      · exact (hc ht).2 x (hst hx) y hy
      · exact (hc hs).2 x hx y (hts hy)
  obtain ⟨M,hBM,hM⟩ := zorn_subset_nonempty C (fun c hc hh _ => chainBound c hc hh) B hB
  rcases h M hM with hw | ⟨e,he,hleft⟩ | ⟨e,he,hright⟩
  · have h2 := hBM (show 2 ∈ B from Or.inl rfl)
    rw [hw] at h2
    obtain ⟨i,j,hij⟩ := h2
    have big (k : ℕ) (hk : k ≠ 0) : 10 ≤ (10 : ℕ)^k := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ]
      have : 0 < (10 : ℕ)^l := by positivity
      omega
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · norm_num [hi, hj] at hij
      · have h₁ : (10 : ℕ) ≤ 10^j := big j hj
        rw [hi,pow_zero] at hij
        omega
    · have h₁ : (10 : ℕ) ≤ 10^i := big i hi
      have h₂ : (10 : ℕ)^i ≤ 10^i + 10^j + 1 :=
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      rw [← hij] at h₂
      omega
  · apply rightOutside (he.subset ?_)
    intro x hx
    have hm := hBM (show x ∈ B from Or.inr (Or.inr hx.1))
    rw [hleft] at hm
    exact hm.resolve_right hx.2
  · apply leftOutside (he.subset ?_)
    intro x hx
    have hm := hBM (show x ∈ B from Or.inr (Or.inl hx.1))
    rw [hright] at hm
    exact hm.resolve_right hx.2
