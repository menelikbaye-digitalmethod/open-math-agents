import FormalConjectures.ErdosProblems.«1182»
/-! A linear upper bound for the triangle-goodness threshold `F`, shortened from the proof
of @steveDOTdigital (`OMA.FiveCycleBound`).

Reused from the incumbent: the whole strategy. Assume every connected graph with at most `84 n`
edges is triangle-good. For a list `L` of linearly many ordered pairs, take the graph formed by `L`
together with the spokes at one vertex (connected by a universal vertex; edge count via
`edgeSet_fromEdgeSet`). Compare it with the blow-up of the five-cycle on `2n-1` vertices, which is
triangle-free (checked by `decide`); the value of the Ramsey number is attained by its infimum set,
so `G` embeds in the complement, giving a five-colouring with all classes bounded and no listed pair
joining adjacent colours. Then count lists: at most `5^n` colourings, each avoided by few lists
(`piFinset`). The final passage to `F` through `csSup_le'` is the incumbent's too.

New here: the class-size case analysis with rectangles is replaced by a spectral estimate. With
`v = (1,1,-1,-1,0)` on `Fin 5`, the cyclic autocorrelation of `v` equals `7 [i=j] + 1 - 4 [i,j not
adjacent]`, so summing squares bounds the number of nonadjacent-coloured pairs by
`(n^2 + 7 * #monochromatic pairs) / 4 < 49/50 n^2` in one step. The list count is one pigeonhole on
the chosen colouring of each list, and the explicit embedding into `Fin 5 × Fin k` is replaced by
residues mod 5 (classes injected by the quotient by 5). All helper lemmas disappear. -/
open SimpleGraph Finset
abbrev C := cycleGraph 5
theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.brandt := by
  filter_upwards [Filter.eventually_ge_atTop 99] with n hn
  apply csSup_le'
  rintro q ⟨_, hq⟩
  by_contra! h
  have (L : Fin (83*n) → Fin n × Fin n) : ∃ c : Fin n → Fin 5,
      (∀ x, #{y | c x = c y} ≤ 5*n/12) ∧ ∀ t, ¬C.Adj (c (L t).1) (c (L t).2) := by
    let E := Sum.elim (fun t => s((L t).1,(L t).2)) fun v : Fin n => s(⟨0,by omega⟩,v)
    have g : sInf _ = _ := hq (fromEdgeSet (Set.range E))
      (.of_isUniversal fun w h => (fromEdgeSet_adj _).2 ⟨⟨.inr w, rfl⟩, h⟩) (by
        have a := Set.ncard_le_ncard (Set.sdiff_subset (s := .range E) (t := Sym2.diagSet))
        have b := Set.ncard_image_le (f := E) (s := .univ)
        simp_all [Set.ncard_univ]
        omega)
    have m := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (g ▸ (by omega : 0 < 2*n-1)))
    rw [g] at m
    obtain ⟨⟨T⟩⟩ | ⟨⟨f⟩⟩ := m (C.comap fun a => Fin.ofNat 5 a)
    · cases (by decide : ∀ i j l, C.Adj i j → C.Adj j l → ¬C.Adj i l) _ _ _
        (T.1.2 (a := 0) (b := 1) (by decide)) (T.1.2 (b := 2) (by decide)) (T.1.2 (by decide))
    · refine ⟨fun x => Fin.ofNat 5 (f x), fun x => (card_le_card_of_injOn (fun y => (f y).val/5) (fun y _ => ?_) fun y hy z hz h => f.injective ?_).trans_eq (card_range _), fun t h => (f.1.2 ((fromEdgeSet_adj _).2 ⟨⟨.inl t, rfl⟩, fun e => by simp [e] at h⟩)).2 h⟩
      · simp
        omega
      · simp [Fin.ext_iff] at hy hz h ⊢
        omega
  choose c k d using this
  have ⟨z, hz⟩ := Fintype.exists_lt_card_fiber_of_nsmul_lt_card c (b := (49/50*n^2:ℝ)^(83*n)) (by
    have := mul_lt_of_lt_one_left (show 0 < ((n:ℝ)^2)^(83*n) by positivity)
      (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 5*(49/50)^83) (by norm_num) (by omega : n ≠ 0))
    rw [mul_pow, ← pow_mul, mul_assoc, ← mul_pow] at this
    simpa [← sq] using this)
  have ⟨L, l⟩ := card_pos.1 (Nat.cast_pos.1 (hz.trans_le' (by positivity)))
  simp at l
  subst l
  have a := hz.trans_le (Nat.cast_le.2 (card_le_card (t := Fintype.piFinset fun _ =>
    {p : _ × _ | ¬C.Adj (c L p.1) (c L p.2)}) fun M e => by
      simp at e ⊢
      exact e ▸ d M))
  rw [Fintype.card_piFinset_const, Nat.cast_pow] at a
  have a := lt_of_pow_lt_pow_left₀ _ (by positivity) a
  have ⟨v, hv⟩ : ∃ v : Fin 5 → ℤ, ∀ i j, ∑ l, v (i-l) * v (j-l) = 7*(if i = j then 1 else 0) + 1 - 4*if ¬C.Adj i j then 1 else 0 :=
    ⟨![1,1,-1,-1,0], by decide⟩
  have s : 0 ≤ ∑ p : Fin n × Fin n, ∑ l, v (c L p.1 - l) * v (c L p.2 - l) := by
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_five, sum_add_distrib, ← sum_mul_sum, ← sq]
    positivity
  simp_rw [hv, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole] at s
  have b := sum_le_card_nsmul univ _ _ fun x _ => k L x
  simp_rw [card_filter, ← Fintype.sum_prod_type'] at b
  simp at s b
  have := Nat.mul_le_mul_left n (Nat.div_mul_le_self (5*n) 12)
  rify at *
  linarith
