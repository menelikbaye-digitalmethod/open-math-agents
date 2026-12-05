import FormalConjectures.ErdosProblems.«615»

/-!
# Erdős Problem 615 — Sudakov's theorem

If `f n / sqrt (log n) → ∞`, then every `K₄`-free graph on `n` vertices whose independence
number is at most `n * exp (-f n)` has `o(n²)` edges. The proof is Sudakov's dependent random
choice argument, carried out with finite sums only (no measure theory).
-/

open Filter SimpleGraph Real Finset

/- ## Combinatorics: common neighbourhoods -/

/-- In a `K₄`-free graph, the common neighbourhood of an edge is an independent set. -/
lemma isIndepSet_common {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) {x y : Fin m} (hxy : G.Adj x y) :
    G.IsIndepSet ((G.neighborFinset x ∩ G.neighborFinset y : Finset (Fin m)) : Set (Fin m)) := by
  intro z hz w hw _ hzw
  simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_neighborFinset] at hz hw
  obtain ⟨hxz, hyz⟩ := hz
  obtain ⟨hxw, hyw⟩ := hw
  refine hK4 ({x, y, z, w} : Finset (Fin m)) ?_
  have h1 : G.IsNClique 1 ({w} : Finset (Fin m)) := isNClique_one.2 ⟨w, rfl⟩
  have h2 : G.IsNClique 2 ({z, w} : Finset (Fin m)) := h1.insert (by simp [hzw])
  have h3 : G.IsNClique 3 ({y, z, w} : Finset (Fin m)) := h2.insert (by simp [hyz, hyw])
  exact h3.insert (by simp [hxz, hxw, hxy])

/-- Deleting one vertex per ordered adjacent pair turns a finite vertex set into an independent
set: there is an independent `I ⊆ S` with `|I| ≥ |S| - #{ordered adjacent pairs in S}`. -/
lemma exists_indep_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ S : Finset V, ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
      S.card ≤ I.card + ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
  intro S
  refine strongInductionOn S (fun S ih => ?_)
  by_cases hS : G.IsIndepSet (S : Set V)
  · exact ⟨S, Subset.refl S, hS, by simp⟩
  · obtain ⟨x, hxS, y, hyS, hne, hxy⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
      by_contra hcon
      apply hS
      intro a ha b hb hab hadj
      exact hcon ⟨a, ha, b, hb, hab, hadj⟩
    obtain ⟨I, hIS, hIind, hIcard⟩ := ih (S.erase x) (erase_ssubset hxS)
    refine ⟨I, hIS.trans (erase_subset x S), hIind, ?_⟩
    have hsub : ((S.erase x) ×ˢ (S.erase x)).filter (fun p => G.Adj p.1 p.2)
        ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) := by
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨mem_of_mem_erase hp.1.1, mem_of_mem_erase hp.1.2⟩, hp.2⟩
    have hmemA : (x, y) ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) := by
      simp [hxS, hyS, hxy]
    have hnot : (x, y) ∉ ((S.erase x) ×ˢ (S.erase x)).filter (fun p => G.Adj p.1 p.2) := by
      simp
    have hins : insert (x, y) (((S.erase x) ×ˢ (S.erase x)).filter (fun p => G.Adj p.1 p.2))
        ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) := by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact hmemA
      · exact hsub hp
    have hcard : (((S.erase x) ×ˢ (S.erase x)).filter (fun p => G.Adj p.1 p.2)).card + 1
        ≤ ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
      have heq : (insert (x, y) (((S.erase x) ×ˢ (S.erase x)).filter
          (fun p => G.Adj p.1 p.2))).card
          = (((S.erase x) ×ˢ (S.erase x)).filter (fun p => G.Adj p.1 p.2)).card + 1 := by
        rw [card_insert_of_notMem hnot]
      rw [← heq]
      exact card_le_card hins
    have herase : (S.erase x).card + 1 = S.card := by
      rw [card_erase_of_mem hxS]
      have hpos : 0 < S.card := card_pos.2 ⟨x, hxS⟩
      omega
    omega

/- ## Counting tuples -/

section Counting

variable {n : ℕ}

/-- The set of common neighbours of a tuple of vertices. -/
noncomputable def sudakovCmn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (T : Fin t → Fin n) : Finset (Fin n) :=
  univ.filter (fun u => ∀ i, G.Adj u (T i))

/-- The number of ordered adjacent pairs inside `sudakovCmn G t T`. -/
noncomputable def sudakovApr (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (T : Fin t → Fin n) : ℕ :=
  ((sudakovCmn G t T ×ˢ sudakovCmn G t T).filter (fun p => G.Adj p.1 p.2)).card

/-- The number of `t`-tuples all of whose entries are neighbours of `u` is `deg u ^ t`. -/
lemma card_filter_tuple (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) (u : Fin n) :
    (univ.filter (fun T : Fin t → Fin n => ∀ i, G.Adj u (T i))).card = G.degree u ^ t := by
  have hcard : (univ.filter (fun T : Fin t → Fin n => ∀ i, G.Adj u (T i))).card
      = Fintype.card {T : Fin t → Fin n // ∀ i, G.Adj u (T i)} :=
    (Fintype.card_ofFinset (s := univ.filter (fun T : Fin t → Fin n => ∀ i, G.Adj u (T i)))
      (p := {T : Fin t → Fin n | ∀ i, G.Adj u (T i)}) (by simp)).symm
  rw [hcard, Fintype.card_congr
    (Equiv.subtypePiEquivPi (β := fun _ => Fin n) (p := fun (_ : Fin t) (v : Fin n) => G.Adj u v))]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hdeg : Fintype.card {v : Fin n // G.Adj u v} = G.degree u := by
    have e : {v : Fin n // G.Adj u v} ≃ {v : Fin n // v ∈ G.neighborFinset u} :=
      Equiv.subtypeEquivRight (fun v => by simp [SimpleGraph.mem_neighborFinset])
    rw [Fintype.card_congr e, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdeg]

/-- The total size of the common neighbourhoods of all `t`-tuples is the sum of the `t`-th powers
of the degrees. -/
lemma sum_sudakovCmn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card : ℝ) = ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
  have h1 : ∀ T : Fin t → Fin n,
      ((sudakovCmn G t T).card : ℝ)
        = ∑ u : Fin n, (if (∀ i, G.Adj u (T i)) then (1 : ℝ) else 0) := by
    intro T
    rw [sudakovCmn, natCast_card_filter]
  have h2 : ∀ u : Fin n,
      (∑ T : Fin t → Fin n, (if (∀ i, G.Adj u (T i)) then (1 : ℝ) else 0))
        = (G.degree u : ℝ) ^ t := by
    intro u
    rw [sum_boole, card_filter_tuple, Nat.cast_pow]
  calc ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card : ℝ)
      = ∑ T : Fin t → Fin n, ∑ u : Fin n, (if (∀ i, G.Adj u (T i)) then (1 : ℝ) else 0) :=
        sum_congr rfl (fun T _ => h1 T)
    _ = ∑ u : Fin n, ∑ T : Fin t → Fin n, (if (∀ i, G.Adj u (T i)) then (1 : ℝ) else 0) :=
        sum_comm
    _ = ∑ u : Fin n, (G.degree u : ℝ) ^ t := sum_congr rfl (fun u _ => h2 u)

/-- The number of ordered adjacent pairs inside a common neighbourhood, written as a double sum. -/
lemma apr_cast (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) (T : Fin t → Fin n) :
    ((sudakovApr G t T : ℕ) : ℝ) = ∑ x : Fin n, ∑ y : Fin n,
      (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0) := by
  rw [sudakovApr, sudakovCmn, natCast_card_filter, sum_product, sum_filter]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_filter]
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : (∀ i, G.Adj x (T i))
  · rw [if_pos hx]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases hy : (∀ i, G.Adj y (T i))
    · rw [if_pos hy]
      by_cases hxy : G.Adj x y <;> simp [hx, hy, hxy]
    · rw [if_neg hy]
      simp [hx, hy]
  · rw [if_neg hx]
    simp [hx]

/-- The number of `t`-tuples sitting in the common neighbourhood of two vertices `x`, `y`
is `|N x ∩ N y| ^ t`. -/
lemma card_filter_tuple_pair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) (x y : Fin n) :
    (univ.filter (fun T : Fin t → Fin n =>
        (∀ i, G.Adj x (T i)) ∧ (∀ i, G.Adj y (T i)))).card
      = (G.neighborFinset x ∩ G.neighborFinset y).card ^ t := by
  have hpred : (univ.filter (fun T : Fin t → Fin n =>
      (∀ i, G.Adj x (T i)) ∧ (∀ i, G.Adj y (T i))))
      = (univ.filter (fun T : Fin t → Fin n =>
          ∀ i, (G.Adj x (T i) ∧ G.Adj y (T i)))) := by
    refine filter_congr (fun T _ => ?_)
    exact forall_and.symm
  rw [hpred]
  have hcard : (univ.filter (fun T : Fin t → Fin n =>
      ∀ i, (G.Adj x (T i) ∧ G.Adj y (T i)))).card
      = Fintype.card {T : Fin t → Fin n // ∀ i, (G.Adj x (T i) ∧ G.Adj y (T i))} :=
    (Fintype.card_ofFinset
      (s := univ.filter (fun T : Fin t → Fin n => ∀ i, (G.Adj x (T i) ∧ G.Adj y (T i))))
      (p := {T : Fin t → Fin n | ∀ i, (G.Adj x (T i) ∧ G.Adj y (T i))}) (by simp)).symm
  rw [hcard, Fintype.card_congr
    (Equiv.subtypePiEquivPi (β := fun _ => Fin n)
      (p := fun (_ : Fin t) (v : Fin n) => G.Adj x v ∧ G.Adj y v))]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hmem : (G.neighborFinset x ∩ G.neighborFinset y)
      = (univ.filter (fun v : Fin n => G.Adj x v ∧ G.Adj y v)) := by
    ext v
    simp [mem_inter, mem_neighborFinset]
  have hd : Fintype.card {v : Fin n // G.Adj x v ∧ G.Adj y v}
      = (G.neighborFinset x ∩ G.neighborFinset y).card := by
    rw [hmem]
    exact Fintype.card_ofFinset (univ.filter (fun v : Fin n => G.Adj x v ∧ G.Adj y v))
      (p := {v : Fin n | G.Adj x v ∧ G.Adj y v}) (by simp)
  rw [hd]

/-- The total number of ordered adjacent pairs inside the common neighbourhoods, summed over all
`t`-tuples, as a triple sum. -/
lemma sum_apr (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    ∑ T : Fin t → Fin n, ((sudakovApr G t T : ℕ) : ℝ)
      = ∑ x : Fin n, ∑ y : Fin n, ∑ T : Fin t → Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0) := by
  calc ∑ T : Fin t → Fin n, ((sudakovApr G t T : ℕ) : ℝ)
      = ∑ T : Fin t → Fin n, ∑ x : Fin n, ∑ y : Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0) :=
        sum_congr rfl (fun T _ => apr_cast G t T)
    _ = ∑ x : Fin n, ∑ T : Fin t → Fin n, ∑ y : Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0) :=
        sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ T : Fin t → Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0) :=
        sum_congr rfl (fun x _ => sum_comm)

/-- Bound on the total number of ordered adjacent pairs inside common neighbourhoods. -/
lemma sum_apr_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hK4 : G.CliqueFree 4) (t : ℕ)
    {α : ℝ} (hα : (G.indepNum : ℝ) ≤ α) :
    ∑ T : Fin t → Fin n, ((sudakovApr G t T : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * α ^ t := by
  classical
  have hα0 : (0 : ℝ) ≤ α := le_trans (Nat.cast_nonneg _) hα
  have hterm : ∀ x y : Fin n, (∑ T : Fin t → Fin n,
      (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0)) ≤ α ^ t := by
    intro x y
    by_cases hxy : G.Adj x y
    · have hf : (univ.filter (fun T : Fin t → Fin n =>
          (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y)))
          = (univ.filter (fun T : Fin t → Fin n =>
              (∀ i, G.Adj x (T i)) ∧ (∀ i, G.Adj y (T i)))) := by
        refine filter_congr (fun T _ => ?_)
        simp [sudakovCmn, hxy]
      have hsum : (∑ T : Fin t → Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0))
          = ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ t := by
        rw [sum_boole, hf, card_filter_tuple_pair, Nat.cast_pow]
      have hind : ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ≤ α := by
        have hI := SimpleGraph.IsIndepSet.card_le_indepNum (G := G)
          (isIndepSet_common G hK4 hxy)
        have hcast : ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ≤ (G.indepNum : ℝ) := by
          exact_mod_cast hI
        linarith
      rw [hsum]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hind t
    · have hzero : (∑ T : Fin t → Fin n,
          (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0)) = 0 := by
        simp [hxy]
      rw [hzero]
      exact pow_nonneg hα0 t
  rw [sum_apr]
  calc ∑ x : Fin n, ∑ y : Fin n, ∑ T : Fin t → Fin n,
        (if (x ∈ sudakovCmn G t T ∧ y ∈ sudakovCmn G t T ∧ G.Adj x y) then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n, ∑ y : Fin n, α ^ t :=
        sum_le_sum (fun x _ => sum_le_sum (fun y _ => hterm x y))
    _ = (n : ℝ) * ((n : ℝ) * α ^ t) := by
        simp [sum_const, card_univ, Fintype.card_fin]
    _ = (n : ℝ) ^ 2 * α ^ t := by ring

end Counting

/- ## The main theorem -/

/-- Sudakov's theorem: `rt(n; 4, n e^{-f(n)}) = o(n²)` when `f(n)/sqrt(log n) → ∞`. -/
theorem OMA.solution : type_of% @Erdos615.erdos_615.variants.sudakov := by
  intro f hf ε hε
  classical
  set δ : ℝ := min ε (1 / 4) with hδdef
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδle : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  have h2δpos : (0 : ℝ) < 2 * δ := by linarith
  set L : ℝ := log (1 / (2 * δ)) with hLdef
  have hLpos : 0 < L := log_pos (by rw [lt_div_iff₀ h2δpos]; linarith)
  set M : ℝ := sqrt (200 * L) + 12 * L + 8
  have := sqrt_nonneg (200 * L)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)).and (hf.eventually (eventually_ge_atTop M)))
  refine eventually_atTop.2 ⟨max N 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by positivity
  have hlog : (1 : ℝ) ≤ log n := (hN n (by omega)).1
  have hfM : M * sqrt (log n) ≤ f n := (le_div_iff₀ (by linarith [one_le_sqrt.2 hlog])).1 (hN n (by omega)).2
  have := one_le_sqrt.2 hlog
  have hfM' : M ≤ f n := by nlinarith
  have hfpos : 0 < f n := by linarith
  have hfsq : 200 * L * log n ≤ f n ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
      (show sqrt (200 * L) ≤ M by linarith) (sqrt_nonneg _)).trans hfM) 2
    rwa [mul_pow, sq_sqrt (by positivity), sq_sqrt (by linarith)] at this
  set t : ℕ := ⌈2 * log n / f n⌉₊ + 2 with htdef
  have ht1 : 1 ≤ t := by omega
  have hu : 2 * log n / f n * f n = 2 * log n := div_mul_cancel₀ _ hfpos.ne'
  have hxt : 2 * log n / f n + 2 ≤ (t : ℝ) := by push_cast [htdef]; linarith [Nat.le_ceil (2 * log n / f n)]
  have hxt2 : (t : ℝ) < 2 * log n / f n + 3 := by
    push_cast [htdef]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * log n / f n by positivity)]
  have htf : 2 * log n + 2 * f n ≤ (t : ℝ) * f n := by nlinarith
  have htL : (t : ℝ) * L < f n / 2 := by
    have : 2 * log n / f n * L ≤ f n / 100 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfpos]; nlinarith
    nlinarith
  set α : ℝ := (n : ℝ) * exp (-(f n)) with hαdef
  have hαn : α / (n : ℝ) = exp (-(f n)) := by rw [hαdef]; field_simp
  have hB : (n : ℝ) ^ 2 * (α / (n : ℝ)) ^ t ≤ α := by
    rw [hαn, hαdef, ← exp_log hnR, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast
    nlinarith
  have hA : 2 * α < (n : ℝ) * (2 * δ) ^ t := by
    rw [hαdef, ← exp_log h2δpos, ← exp_nat_mul, show log (2 * δ) = -L by
      rw [hLdef, one_div, log_inv, neg_neg], ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hnR
    rw [← exp_log two_pos, ← exp_add, exp_lt_exp]
    nlinarith [log_two_lt_d9]
  have hdiv : α + (n : ℝ) ^ 2 * (α / (n : ℝ)) ^ t < (n : ℝ) * (2 * δ) ^ t := by
    linarith [hA, hB]
  -- counting
  intro G hK4 hα
  by_contra hcon
  have hcon' : ε * (n : ℝ) ^ 2 < (G.edgeFinset.card : ℝ) := not_le.1 hcon
  have hm : δ * (n : ℝ) ^ 2 < (G.edgeFinset.card : ℝ) := by
    have h1 : δ * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hδle (by positivity)
    linarith
  have hD : ∑ u : Fin n, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    have hdeg := G.sum_degrees_eq_twice_card_edges
    have h' : ((∑ u : Fin n, G.degree u : ℕ) : ℝ) = ((2 * G.edgeFinset.card : ℕ) : ℝ) := by
      rw [hdeg]
    push_cast at h'
    linarith [h']
  have hntpos : (0 : ℝ) < (n : ℝ) ^ t := by positivity
  have hNt : ((univ : Finset (Fin t → Fin n)).card : ℝ) = (n : ℝ) ^ t := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hsumA : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t
      ≤ ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card : ℝ) := by
    rw [sum_sudakovCmn]
    have hDge : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ u : Fin n, (G.degree u : ℝ) := by linarith
    have hJ := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin n)))
      (f := fun u : Fin n => (G.degree u : ℝ)) (fun i _ => Nat.cast_nonneg _) (t - 1)
    rw [card_univ, Fintype.card_fin, Nat.sub_add_cancel ht1] at hJ
    have hkey : (2 * δ) ^ t * (n : ℝ) ^ (2 * t)
        ≤ (∑ u : Fin n, (G.degree u : ℝ)) ^ t := by
      rw [show (2 * δ) ^ t * (n : ℝ) ^ (2 * t) = (2 * δ * (n : ℝ) ^ 2) ^ t by
        conv_rhs => rw [mul_pow]
        rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) hDge t
    have hnsub : (0 : ℝ) < (n : ℝ) ^ (t - 1) := by positivity
    have hstep : (2 * δ) ^ t * (n : ℝ) ^ (2 * t) ≤ (∑ u : Fin n, (G.degree u : ℝ) ^ t)
        * (n : ℝ) ^ (t - 1) := by
      calc (2 * δ) ^ t * (n : ℝ) ^ (2 * t)
          ≤ (∑ u : Fin n, (G.degree u : ℝ)) ^ t := hkey
        _ ≤ (n : ℝ) ^ (t - 1) * (∑ u : Fin n, (G.degree u : ℝ) ^ t) := hJ
        _ = (∑ u : Fin n, (G.degree u : ℝ) ^ t) * (n : ℝ) ^ (t - 1) := by ring
    have hfin : (2 * δ) ^ t * (n : ℝ) ^ (t + 1) ≤ ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
      have h1 : (2 * δ) ^ t * (n : ℝ) ^ (2 * t) / (n : ℝ) ^ (t - 1)
          ≤ ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
        rw [div_le_iff₀ hnsub]
        linarith [hstep]
      have h2 : (2 * δ) ^ t * (n : ℝ) ^ (2 * t) / (n : ℝ) ^ (t - 1)
          = (2 * δ) ^ t * (n : ℝ) ^ (t + 1) := by
        rw [div_eq_mul_inv, mul_assoc,
          ← pow_sub₀ (n : ℝ) (ne_of_gt hnR) (by omega : t - 1 ≤ 2 * t),
          show 2 * t - (t - 1) = t + 1 by omega]
      linarith [h1, h2]
    have hfin' : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t ≤ ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
      rw [mul_comm]
      exact hfin
    linarith [hfin']
  have hsumP : ∑ T : Fin t → Fin n, ((sudakovApr G t T : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * α ^ t :=
    sum_apr_le G hK4 t hα
  have hpowdiv : (n : ℝ) ^ t * ((n : ℝ) ^ 2 * (α / (n : ℝ)) ^ t) = (n : ℝ) ^ 2 * α ^ t := by
    have hnt : (n : ℝ) ^ t ≠ 0 := ne_of_gt hntpos
    rw [div_pow]
    field_simp
  have hmul : (n : ℝ) ^ t * (α + (n : ℝ) ^ 2 * (α / (n : ℝ)) ^ t)
      < (n : ℝ) ^ t * ((n : ℝ) * (2 * δ) ^ t) :=
    mul_lt_mul_of_pos_left hdiv hntpos
  have hexp : (n : ℝ) ^ t * (α + (n : ℝ) ^ 2 * (α / (n : ℝ)) ^ t)
      = (n : ℝ) ^ t * α + (n : ℝ) ^ 2 * α ^ t := by
    rw [mul_add, hpowdiv]
  have hexp2 : (n : ℝ) ^ t * ((n : ℝ) * (2 * δ) ^ t) = (n : ℝ) ^ (t + 1) * (2 * δ) ^ t := by
    rw [pow_succ]
    ring
  obtain ⟨T, hT⟩ : ∃ T : Fin t → Fin n, α < (sudakovCmn G t T).card - (sudakovApr G t T : ℝ) := by
    by_contra hc
    push Not at hc
    have hsub : ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card - (sudakovApr G t T : ℝ))
        = ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card : ℝ)
          - ∑ T : Fin t → Fin n, ((sudakovApr G t T : ℕ) : ℝ) := by
      simp only [sum_sub_distrib]
    have hle : ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card - (sudakovApr G t T : ℝ)) ≤ (n : ℝ) ^ t * α := by
      have h1 : ∑ T : Fin t → Fin n, ((sudakovCmn G t T).card - (sudakovApr G t T : ℝ))
          ≤ ∑ _T : Fin t → Fin n, α := sum_le_sum (fun T _ => hc T)
      rw [sum_const, nsmul_eq_mul, hNt] at h1
      exact h1
    rw [hsub] at hle
    linarith [hle, hsumA, hsumP, hmul, hexp, hexp2]
  obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_indep_subset G (sudakovCmn G t T)
  have hindep : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by
    have h := SimpleGraph.IsIndepSet.card_le_indepNum (G := G) hIind
    exact_mod_cast h
  have hcast : ((sudakovCmn G t T).card : ℝ) ≤ (I.card : ℝ) + ((sudakovApr G t T : ℕ) : ℝ) := by
    exact_mod_cast hIcard
  rw [hαdef] at hα
  linarith [hT, hindep, hcast, hα]
