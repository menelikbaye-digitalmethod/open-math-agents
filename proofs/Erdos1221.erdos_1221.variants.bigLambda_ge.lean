import FormalConjectures.ErdosProblems.«1221»

open Filter Finset Erdos1221

theorem OMA.solution : type_of% @Erdos1221.erdos_1221.variants.bigLambda_ge := by
  classical
  have uadd (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) : unrolled a n (j + n) = unrolled a n j + 1 := by
    simp only [unrolled, dif_pos hn]
    have h3 : sortedPoint a n ⟨(j + n) % n, Nat.mod_lt _ hn⟩ = sortedPoint a n ⟨j % n, Nat.mod_lt _ hn⟩ :=
      congrArg (sortedPoint a n) (Fin.ext (Nat.add_mod_right j n))
    rw [h3, Nat.add_div_right j hn]; push_cast; ring
  have uaddm (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j m : ℕ) : unrolled a n (j + m * n) = unrolled a n j + m := by
    induction m with
    | zero => simp
    | succ k ih => rw [show j + (k + 1) * n = j + k * n + n by ring, uadd a hn, ih]; push_cast; ring
  have htel {G : Type} [AddCommGroup G] (f : ℕ → G) (c : G) (n : ℕ) (hf : ∀ j, f (j + n) = f j + c) (r : ℕ) :
      ∑ i ∈ range n, (f (i + r) - f i) = r • c := by
    induction r with
    | zero => simp
    | succ k ih =>
      have e : ∑ i ∈ range n, (f (i + (k + 1)) - f i) =
          ∑ i ∈ range n, (f (i + k) - f i) + ∑ i ∈ range n, (f (i + 1 + k) - f (i + k)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [show i + 1 + k = i + (k + 1) by omega]; abel
      rw [e, ih, sum_range_sub (fun i => f (i + k)), zero_add, show n + k = k + n by omega, hf, succ_nsmul]; abel
  intro r hr
  unfold bigLambda; apply le_iInf₂; intro a ha
  by_contra! hcon
  obtain ⟨x, hx1, hx2⟩ := exists_between hcon
  set L := x.toReal
  have hxL : x = ENNReal.ofReal L := (ENNReal.ofReal_toReal (ne_top_of_lt hx2)).symm
  rw [hxL] at hx1 hx2
  have hL : 0 < L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hx1)
  have hLc : L < 1 / Real.log (1 + 1 / (r : ℝ)) := (ENNReal.ofReal_lt_ofReal_iff'.mp hx2).1
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hx1)
  have hM (N : ℕ) (hN : n0 ≤ N) : (N : ℝ) * maxSpan a N r < L := (ENNReal.ofReal_lt_ofReal_iff hL).mp (hn0 N hN)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlogpos : 0 < Real.log (1 + 1 / (r : ℝ)) := Real.log_pos (by have := one_div_pos.mpr hr0; linarith)
  have hgap : 0 < 1 - L * Real.log (1 + 1 / (r : ℝ)) := by rw [lt_div_iff₀ hlogpos] at hLc; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (L / (1 - L * Real.log (1 + 1 / (r : ℝ))))
  set n := max (max n0 2) (m + 2)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn1 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmono {N : ℕ} (hN : 0 < N) : StrictMono (unrolled a N) := fun j j' hjj => by
    simp only [unrolled, dif_pos hN]
    rcases (Nat.div_le_div_right hjj.le).lt_or_eq with hlt | heq
    · have : ((j / N : ℕ) : ℝ) + 1 ≤ ((j' / N : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [show sortedPoint a N ⟨j % N, Nat.mod_lt _ hN⟩ < 1 from Int.fract_lt_one _,
        show 0 ≤ sortedPoint a N ⟨j' % N, Nat.mod_lt _ hN⟩ from Int.fract_nonneg _]
    · have hm : j % N < j' % N := by have := Nat.div_add_mod j N; have := Nat.div_add_mod j' N; rw [heq] at *; omega
      have hsm : StrictMono (sortedPoint a N) := (Tuple.monotone_sort (pts a N)).strictMono_of_injective fun x y hxy =>
        (Tuple.sort (pts a N)).injective (Fin.ext (ha hxy))
      have := hsm (show (⟨j % N, Nat.mod_lt _ hN⟩ : Fin N) < ⟨j' % N, Nat.mod_lt _ hN⟩ from hm)
      rw [heq]; linarith
  let Ins (i t : ℕ) : Prop := ∃ m : ℤ, unrolled a n i < Int.fract (a t) + m ∧ Int.fract (a t) + m < unrolled a n (i + r)
  let P (i s : ℕ) : Prop := ∀ t, n ≤ t → t < n + s → ¬Ins i t
  let s (i : ℕ) : ℕ := Nat.findGreatest (P i) n
  have hP (i : ℕ) : P i (s i) := Nat.findGreatest_spec (Nat.zero_le n) fun _ _ h => absurd h (by omega)
  have hsurv (i : ℕ) : rSpan a n r i ≤ maxSpan a (n + s i) r := by
    set N := n + s i; have hN : 0 < N := by omega
    have hu := hmono hn1; have hv := hmono hN
    have umem {M : ℕ} (hM : 0 < M) (j : ℕ) : ∃ t < M, ∃ m : ℕ, unrolled a M j = Int.fract (a t) + m := by
      simp only [unrolled, dif_pos hM]; exact ⟨(Tuple.sort (pts a M) ⟨j % M, Nat.mod_lt _ hM⟩ : ℕ), Fin.is_lt _, j / M, rfl⟩
    have memu {M t : ℕ} (ht : t < M) (m : ℕ) : ∃ j, unrolled a M j = Int.fract (a t) + m := by
      have hM : 0 < M := by omega
      set k := (Tuple.sort (pts a M)).symm ⟨t, ht⟩
      refine ⟨k + m * M, ?_⟩; simp only [unrolled, dif_pos hM]
      have h1 : sortedPoint a M ⟨(k + m * M) % M, Nat.mod_lt _ hM⟩ = sortedPoint a M k :=
        congrArg (sortedPoint a M) (Fin.ext (by change (k + m * M) % M = k; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]))
      rw [h1, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt k.2, zero_add]
      congr 1; show pts a M (Tuple.sort (pts a M) k) = _; rw [Equiv.apply_symm_apply]; rfl
    have hsub (j : ℕ) : ∃ k, unrolled a N k = unrolled a n j := by
      obtain ⟨t, ht, m, hm⟩ := umem hn1 j; obtain ⟨k, hk⟩ := memu (show t < N by omega) m; exact ⟨k, hk.trans hm.symm⟩
    obtain ⟨i', hi'⟩ := hsub i; obtain ⟨i'', hi''⟩ := hsub (i + r)
    have hkey : (Icc i' i'').image (unrolled a N) = (Icc i (i + r)).image (unrolled a n) := by
      ext y; simp only [mem_image, mem_Icc]; constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        have l1 : unrolled a n i ≤ unrolled a N k := hi' ▸ hv.monotone hk1
        have l2 : unrolled a N k ≤ unrolled a n (i + r) := hi'' ▸ hv.monotone hk2
        obtain ⟨j, hj⟩ : ∃ j, unrolled a n j = unrolled a N k := by
          rcases l1.lt_or_eq with l1 | l1
          · rcases l2.lt_or_eq with l2 | l2
            · obtain ⟨t, ht, m, hm⟩ := umem hN k
              by_cases htn : t < n
              · obtain ⟨j, hj⟩ := memu htn m; exact ⟨j, hj.trans hm.symm⟩
              · exact (hP i t (by omega) ht ⟨m, by push_cast; rw [← hm]; exact l1, by push_cast; rw [← hm]; exact l2⟩).elim
            · exact ⟨_, l2.symm⟩
          · exact ⟨_, l1⟩
        exact ⟨j, ⟨hu.le_iff_le.mp (hj.symm ▸ l1), hu.le_iff_le.mp (hj.symm ▸ l2)⟩, hj⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; obtain ⟨k, hk⟩ := hsub j
        exact ⟨k, ⟨hv.le_iff_le.mp (hk.symm ▸ hi'.symm ▸ hu.monotone hj1), hv.le_iff_le.mp (hk.symm ▸ hi''.symm ▸ hu.monotone hj2)⟩, hk⟩
    have hle : i' ≤ i'' := hv.le_iff_le.mp (hi'.symm ▸ hi''.symm ▸ hu.monotone (by omega))
    have hc := congrArg card hkey
    rw [card_image_of_injective _ hv.injective, card_image_of_injective _ hu.injective, Nat.card_Icc, Nat.card_Icc] at hc
    have hsp : rSpan a n r i = rSpan a N r i' := by unfold rSpan; rw [show i'' = i' + r by omega] at hi''; rw [hi'', hi']
    rw [hsp]
    have hper : rSpan a N r i' = rSpan a N r (i' % N) := by
      unfold rSpan
      have hi : i' = i' % N + i' / N * N := by have := Nat.mod_add_div i' N; rw [mul_comm] at this; omega
      conv_lhs => rw [hi, show i' % N + i' / N * N + r = i' % N + r + i' / N * N by ring]
      rw [uaddm a hN, uaddm a hN]; ring
    rw [hper]; exact le_ciSup (Set.finite_range fun j : Fin N => rSpan a N r j).bddAbove ⟨i' % N, Nat.mod_lt _ hN⟩
  have hlen (i : ℕ) : rSpan a n r i ≤ L / ((n : ℝ) + (s i : ℝ)) := by
    have h2 := hM (n + s i) (by have := le_max_left n0 2; have := le_max_left (max n0 2) (m + 2); omega)
    push_cast at h2; have hpos : (0 : ℝ) < (n : ℝ) + (s i : ℝ) := add_pos_of_pos_of_nonneg hnpos (Nat.cast_nonneg _)
    rw [le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right (hsurv i) hpos.le).trans (by rw [mul_comm]; exact h2.le)
  have hcount (k : ℕ) : ((range n).filter fun i => s i < k).card ≤ r * k := by
    by_cases hk : n < k; · exact (card_filter_le _ _).trans (by rw [card_range]; nlinarith)
    have hsub : (range n).filter (fun i => s i < k) ⊆ (range k).biUnion fun d => (range n).filter fun i => Ins i (n + d) := fun i hi => by
      obtain ⟨hin, hik⟩ := mem_filter.mp hi; rw [mem_range] at hin
      refine mem_biUnion.mpr ⟨s i, mem_range.mpr hik, mem_filter.mpr ⟨mem_range.mpr hin, ?_⟩⟩
      by_contra hcon
      exact Nat.findGreatest_is_greatest (P := P i) (by omega : s i < s i + 1) (by omega : s i + 1 ≤ n) fun t ht1 ht2 =>
        if htt : t < n + s i then hP i t ht1 htt else (show t = n + s i by omega) ▸ hcon
    refine (card_le_card hsub).trans (card_biUnion_le.trans <| (sum_le_sum (g := fun _ => r) fun d _ => ?_).trans_eq (by simp [mul_comm]))
    set S := (range n).filter fun i => Ins i (n + d)
    set f : ℕ → ℤ := fun j => ⌈unrolled a n j - Int.fract (a (n + d))⌉
    have hper (j : ℕ) : f (j + n) = f j + 1 := by
      simp only [f]; rw [uadd a hn1, show unrolled a n j + 1 - Int.fract (a (n + d)) = (unrolled a n j - Int.fract (a (n + d))) + 1 by ring, Int.ceil_add_one]
    have hnn (i : ℕ) : 0 ≤ f (i + r) - f i := by
      have : f i ≤ f (i + r) := Int.ceil_mono (by linarith [(hmono hn1).monotone (by omega : i ≤ i + r)]); omega
    have h1 (i : ℕ) (hi : i ∈ S) : (1 : ℤ) ≤ f (i + r) - f i := by
      obtain ⟨m, hm1, hm2⟩ := (mem_filter.mp hi).2
      have : f i ≤ m := Int.ceil_le.mpr (by linarith); have : m < f (i + r) := Int.lt_ceil.mpr (by linarith); omega
    exact_mod_cast (calc (S.card : ℤ) = ∑ _ ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ S, (f (i + r) - f i) := sum_le_sum h1
      _ ≤ ∑ i ∈ range n, (f (i + r) - f i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hnn i
      _ = r := by rw [htel f 1 n hper r]; simp)
  have hre (S : Finset ℕ) (hS : ∀ k, (S.filter fun i => s i < k).card ≤ r * k) :
      ∑ i ∈ S, L / ((n : ℝ) + (s i : ℝ)) ≤ ∑ j ∈ range S.card, L / ((n : ℝ) + ((j / r : ℕ) : ℝ)) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne; · simp
      obtain ⟨i0, hi0, hmax⟩ := S.exists_max_image s hne
      have h4 : 0 < S.card := card_pos.mpr hne
      have hq : (S.card - 1) / r ≤ s i0 := by
        by_contra! hlt
        have h1 := hS ((S.card - 1) / r)
        rw [filter_true_of_mem fun i hi => lt_of_le_of_lt (hmax i hi) hlt] at h1
        have := Nat.mul_div_le (S.card - 1) r; omega
      have ih' := ih _ (erase_ssubset hi0) fun k => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hS k)
      rw [card_erase_of_mem hi0] at ih'; rw [← add_sum_erase S _ hi0, show S.card = S.card - 1 + 1 by omega, sum_range_succ]
      have hanti : L / ((n : ℝ) + (s i0 : ℝ)) ≤ L / ((n : ℝ) + (((S.card - 1) / r : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hL.le (add_pos_of_pos_of_nonneg hnpos (Nat.cast_nonneg _)) (by exact_mod_cast Nat.add_le_add_left hq n)
      linarith
  have hhar : ∑ j ∈ range n, (1 : ℝ) / ((n : ℝ) + ((j / r : ℕ) : ℝ)) ≤ r * (Real.log (1 + 1 / (r : ℝ)) + 1 / ((n : ℝ) - 1)) := by
    set B : ℝ := (r : ℝ) * ((n : ℝ) - 1)
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hB0 : 0 < B := mul_pos (by linarith) (by linarith)
    have hst (j : ℕ) (_ : j ∈ range n) : (1 : ℝ) / ((n : ℝ) + ((j / r : ℕ) : ℝ)) ≤ r * (Real.log (B + (j + 1 : ℕ)) - Real.log (B + j)) := by
      push_cast
      have hj' : (j : ℝ) + 1 ≤ r * ((j / r : ℕ) : ℝ) + r := by
        exact_mod_cast (by have := Nat.div_add_mod j r; have := Nat.mod_lt j (by omega : 0 < r); omega : j + 1 ≤ r * (j / r) + r)
      have hpos : 0 < (n : ℝ) + ((j / r : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j / r)]
      have hx : 1 < B + ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : 1 / (B + ((j : ℝ) + 1)) ≤ Real.log (B + ((j : ℝ) + 1)) - Real.log (B + j) := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < (B + j) / (B + ((j : ℝ) + 1)))
        rw [Real.log_div (by linarith) (by linarith)] at h
        have : (B + j) / (B + ((j : ℝ) + 1)) - 1 = -(1 / (B + ((j : ℝ) + 1))) := by field_simp; ring
        linarith
      have h3 : (1 : ℝ) / ((n : ℝ) + ((j / r : ℕ) : ℝ)) ≤ r * (1 / (B + ((j : ℝ) + 1))) := by
        rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]; dsimp only [B]; nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hsum := sum_range_sub (fun j : ℕ => Real.log (B + j)) n; simp only [Nat.cast_zero, add_zero] at hsum
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B + n) (mul_pos hB0 (by positivity)) : 0 < (B + n) / (B * (1 + 1 / (r : ℝ))))
    rw [Real.log_div (by linarith) (by positivity), Real.log_mul hB0.ne' (by positivity)] at hlog
    have hy1 : (B + n) / (B * (1 + 1 / (r : ℝ))) ≤ 1 + 1 / ((n : ℝ) - 1) := by
      have hR : (1 + 1 / ((n : ℝ) - 1)) * (B * (1 + 1 / (r : ℝ))) = n * (r + 1) := by
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        have : (r : ℝ) ≠ 0 := by linarith
        dsimp only [B]; field_simp; ring
      rw [div_le_iff₀ (by positivity), hR]; dsimp only [B]; nlinarith
    exact (sum_le_sum hst).trans <| by rw [← mul_sum, hsum]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h1 : (r : ℝ) ≤ ∑ i ∈ range n, L / ((n : ℝ) + (s i : ℝ)) := by
    rw [← show ∑ i ∈ range n, rSpan a n r i = r by unfold rSpan; rw [htel (unrolled a n) 1 n (uadd a hn1) r]; simp]
    exact sum_le_sum fun i _ => hlen i
  have h2 : (r : ℝ) ≤ L * (r * (Real.log (1 + 1 / (r : ℝ)) + 1 / ((n : ℝ) - 1))) := by
    have hr' := hre (range n) hcount; rw [card_range] at hr'
    have he : ∑ j ∈ range n, L / ((n : ℝ) + ((j / r : ℕ) : ℝ)) = L * ∑ j ∈ range n, (1 : ℝ) / ((n : ℝ) + ((j / r : ℕ) : ℝ)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [mul_one_div]
    exact h1.trans (hr'.trans (he.symm ▸ mul_le_mul_of_nonneg_left hhar hL.le))
  have key : 1 ≤ L * (Real.log (1 + 1 / (r : ℝ)) + 1 / ((n : ℝ) - 1)) :=
    le_of_mul_le_mul_left (by linarith [show L * (r * (Real.log (1 + 1 / (r : ℝ)) + 1 / ((n : ℝ) - 1))) =
      r * (L * (Real.log (1 + 1 / (r : ℝ)) + 1 / ((n : ℝ) - 1))) by ring]) hr0
  have hn1R : (m : ℝ) + 1 ≤ (n : ℝ) - 1 := by
    have : ((m + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_max_right (max n0 2) (m + 2)
    push_cast at this; linarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h5 : L * (1 / ((n : ℝ) - 1)) < 1 - L * Real.log (1 + 1 / (r : ℝ)) := by
    rw [mul_one_div, div_lt_iff₀ hpos]; rw [div_lt_iff₀ hgap] at hm
    nlinarith [mul_le_mul_of_nonneg_left hn1R hgap.le]
  rw [mul_add] at key; linarith
