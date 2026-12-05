import FormalConjectures.ErdosProblems.«760»

/-!
The Erdős–Gimbel bound follows by comparing the cochromatic number of the
original graph with that of a graph on a maximum clique. A finite union bound
gives a graph on the clique whose homogeneous sets have logarithmic size.
The previous proof adapted work by Matteo Del Vecchio in
https://github.com/plby/lean-proofs (Apache 2.0), following
Alon, Krivelevich and Sudakov (1997).
-/

open SimpleGraph Finset
open scoped ENat

variable {V W : Type*}

private lemma induce_eq_bot_iff_indep (G : SimpleGraph V) (s : Set V) :
    G.induce s = ⊥ ↔ G.IsIndepSet s := by
  rw [eq_bot_iff_forall_not_adj]
  constructor
  · intro h u hu v hv _ hadj
    exact h ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · intro h u v hadj
    exact h u.2 v.2 (fun e => hadj.ne (Subtype.ext e)) hadj

private lemma cocolorable_iff_fibers (G : SimpleGraph V) (k : ℕ) :
    G.Cocolorable k ↔ ∃ f : V → Fin k, ∀ i,
      G.IsIndepSet {v | f v = i} ∨ G.IsClique {v | f v = i} := by
  simp only [Cocolorable, induce_eq_bot_iff_indep, induce_eq_top]

private lemma cochromatic_attained [Fintype V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.cochromaticNumber = k ∧ G.Cocolorable k := by
  classical
  obtain ⟨f, hf⟩ := (colorable_iff_induce_eq_bot G _).mp G.colorable_of_fintype
  have he : ∃ k, G.Cocolorable k := ⟨_, f, fun i => Or.inl (hf i)⟩
  have hc := Nat.find_spec he
  refine ⟨Nat.find he, le_antisymm (iInf₂_le _ hc) ?_, hc⟩
  exact le_iInf₂ fun _ h => by exact_mod_cast Nat.find_min' he h

private lemma cochromatic_le_of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) : G.cochromaticNumber ≤ H.cochromaticNumber := by
  unfold cochromaticNumber
  refine le_iInf₂ fun k hk => iInf₂_le k ((cocolorable_iff_fibers G k).2 ?_)
  obtain ⟨f, hf⟩ := (cocolorable_iff_fibers H k).1 hk
  refine ⟨f ∘ e, fun i => ?_⟩
  rcases hf i with hi | hi
  · exact Or.inl fun u hu v hv hne h =>
      hi hu hv (e.injective.ne hne) (e.map_adj_iff.mpr h)
  · exact Or.inr fun u hu v hv hne =>
      e.map_adj_iff.mp (hi hu hv (e.injective.ne hne))

-- Refine each cocolor class by a proper coloring with at most the clique number of colors.
private lemma colorable_mul_cliqueNum [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.Cocolorable k) (hω : 0 < G.cliqueNum) :
    G.Colorable (k * G.cliqueNum) := by
  classical
  obtain ⟨f, hf⟩ := hk
  have localColor (i : Fin k) : (G.induce {v | f v = i}).Colorable G.cliqueNum := by
    rcases hf i with hi | hi
    · rw [hi]
      exact ⟨Coloring.mk (fun _ => ⟨0, hω⟩) (by simp)⟩
    · apply (colorable_of_fintype _).mono
      have hclique : G.IsClique ↑(univ.filter (fun v => f v = i)) := by
        simpa using (induce_eq_top.mp hi)
      simpa [Fintype.card_subtype] using hclique.card_le_cliqueNum
  let g (i : Fin k) := Classical.choice (localColor i)
  have valid (i j : Fin k) (u : {v // f v = i}) (v : {v // f v = j})
      (h : G.Adj u v) : (i, g i u) ≠ (j, g j v) := by
    intro he
    have hij : i = j := congrArg Prod.fst he
    subst j
    exact (g i).valid h (congrArg Prod.snd he)
  let c := Coloring.mk (fun v => (f v, g (f v) ⟨v, rfl⟩))
    (fun {u v} h => valid (f u) (f v) ⟨u, rfl⟩ ⟨v, rfl⟩ h)
  simpa using c.colorable

private lemma card_le_mul_of_cocolorable [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hk : G.Cocolorable k)
    (hd : ∀ S : Finset V, G.IsClique S ∨ G.IsIndepSet S → S.card ≤ d) :
    Fintype.card V ≤ k * d := by
  classical
  obtain ⟨f, hf⟩ := (cocolorable_iff_fibers G k).1 hk
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
  simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    hd (univ.filter (fun v => f v = i)) (by simpa [or_comm] using hf i))

-- A pair is represented by its two-element vertex set.
private lemma exists_small_homogeneous [Fintype V] (L : ℕ) (hL : 1 ≤ L)
    (hV : Fintype.card V ≤ 2 ^ L) :
    ∃ R : SimpleGraph V, ∀ S : Finset V, R.IsClique S ∨ R.IsIndepSet S → S.card ≤ 4 * L := by
  classical
  let r := 4 * L
  by_cases hfit : Fintype.card V < r
  · exact ⟨⊥, fun S _ => (card_le_univ S).trans hfit.le⟩
  let U := (univ : Finset V).powersetCard 2
  let family := (univ : Finset V).powersetCard r
  let bad (S : Finset V) := Icc (S.powersetCard 2) U ∪ (U \ S.powersetCard 2).powerset
  have hbad (S : Finset V) (hS : S ∈ family) :
      (bad S).card ≤ 2 * 2 ^ (U.card - r.choose 2) := by
    have hA : S.powersetCard 2 ⊆ U := powersetCard_mono (subset_univ _)
    have hScard : S.card = r := (mem_powersetCard.mp hS).2
    simpa [bad, card_Icc_finset hA, card_sdiff_of_subset hA, hScard, two_mul] using
      card_union_le (Icc (S.powersetCard 2) U) (U \ S.powersetCard 2).powerset
  have hchoose : r.choose 2 ≤ U.card := by simpa [U] using Nat.choose_le_choose 2 (le_of_not_gt hfit)
  have hexp : L * r + 1 < r.choose 2 := by
    rw [Nat.choose_two_right]
    have hl : 2 * L + 1 ≤ r - 1 := by dsimp [r]; omega
    have hr : 4 ≤ r := by dsimp [r]; omega
    exact (show L * r + 1 < L * r + 2 by omega).trans_le
      ((Nat.le_div_iff_mul_le (by decide)).2 (by nlinarith [Nat.mul_le_mul_right r hl]))
  have hfamily : family.card ≤ 2 ^ (L * r) := by
    simpa [family, pow_mul] using (Nat.choose_le_pow (Fintype.card V) r).trans
      (pow_le_pow_left' hV r)
  have hcount : (family.biUnion bad).card < U.powerset.card := calc
    _ ≤ family.card * (2 * 2 ^ (U.card - r.choose 2)) := card_biUnion_le_card_mul _ _ _ hbad
    _ ≤ 2 ^ (L * r) * (2 * 2 ^ (U.card - r.choose 2)) := Nat.mul_le_mul_right _ hfamily
    _ = 2 ^ (L * r + 1 + (U.card - r.choose 2)) := by simp [pow_add, mul_assoc]
    _ < _ := by rw [card_powerset]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨T, hTU, hT⟩ := exists_mem_notMem_of_card_lt_card hcount
  let R := fromEdgeSet {e : Sym2 V | e.toFinset ∈ T}
  have hadj (u v : V) : R.Adj u v ↔ ({u, v} : Finset V) ∈ T ∧ u ≠ v := by
    simp [R, Sym2.toFinset_mk_eq]
  refine ⟨R, fun S hS => ?_⟩
  by_contra! hlarge
  obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (show r ≤ S.card by omega)
  have hf : A ∈ family := mem_powersetCard.2 ⟨subset_univ _, hA⟩
  have hp (e : Finset V) (he : e ∈ A.powersetCard 2) :
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = {u, v} := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    obtain ⟨u, v, hne, rfl⟩ := card_eq_two.mp hc
    exact ⟨u, hAS (hs (by simp)), v, hAS (hs (by simp)), hne, rfl⟩
  apply hT
  refine mem_biUnion.2 ⟨A, hf, ?_⟩
  rcases hS with hc | hi
  · apply mem_union_left
    refine mem_Icc.2 ⟨?_, mem_powerset.mp hTU⟩
    intro e he
    obtain ⟨u, hu, v, hv, hne, rfl⟩ := hp e he
    exact ((hadj u v).1 (hc hu hv hne)).1
  · apply mem_union_right
    apply mem_powerset.2
    intro e he
    refine mem_sdiff.2 ⟨mem_powerset.mp hTU he, fun h => ?_⟩
    obtain ⟨u, hu, v, hv, hne, rfl⟩ := hp e h
    exact hi hu hv hne ((hadj u v).2 ⟨he, hne⟩)

private def cliqueSubgraph {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsClique S) (R : SimpleGraph S) : G.Subgraph where
  verts := S
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), R.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨hu, hv, h⟩ => hS hu hv (fun e => h.ne (Subtype.ext e))
  edge_vert := fun ⟨hu, _, _⟩ => hu
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩

private lemma coe_cliqueSubgraph {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsClique S) (R : SimpleGraph S) : (cliqueSubgraph hS R).coe = R := by
  ext u v
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩

private lemma gimbel_bound {m k : ℕ} (hm : 2 ≤ m)
    (h : m ≤ 4 * (Nat.log 2 m + 1) * k ^ 2) :
    (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / Real.log m) ≤ k := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hp : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : (1 : ℝ) ≤ Nat.log 2 m := by
    exact_mod_cast Nat.log_pos (by decide : 1 < (2 : ℕ)) hm
  have hLr : (Nat.log 2 m : ℝ) + 1 ≤ 4 * Real.log m := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ Nat.log 2 m by positivity)]
  have hmk : (m : ℝ) ≤ 4 * ((Nat.log 2 m : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast h
  have hx : (m : ℝ) / Real.log m ≤ (4 * (k : ℝ)) ^ 2 := by
    apply (div_le_iff₀ hlog).2
    nlinarith [mul_le_mul_of_nonneg_right hLr (sq_nonneg (k : ℝ))]
  have hs := (Real.sqrt_le_left (show 0 ≤ (4 : ℝ) * k by positivity)).2 hx
  linarith

theorem OMA.solution : type_of% @Erdos760.erdos_760.variants.erdos_gimbel := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro V _ G m hχ
  by_cases hm : m < 2
  · refine ⟨⊤, 0, by simp, ?_⟩
    interval_cases m <;> simp
  let := Fintype.ofFinite V
  have hω : 0 < G.cliqueNum := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · let := hV
      have h0 := (Colorable.of_isEmpty (G := G) 0).chromaticNumber_le
      rw [hχ] at h0
      norm_cast at h0
      omega
    · have hsingle : G.IsClique ↑({v} : Finset V) := by
        simpa only [coe_singleton] using isClique_singleton (G := G) v
      have hsize : 1 ≤ G.cliqueNum := by
        simpa only [card_singleton] using hsingle.card_le_cliqueNum
      omega
  obtain ⟨k, hk, hc⟩ := cochromatic_attained G
  have hmain : m ≤ k * G.cliqueNum := by
    have h := (colorable_mul_cliqueNum G hc hω).chromaticNumber_le
    rw [hχ] at h
    exact_mod_cast h
  have htop : (k : ℕ∞) ≤ (⊤ : G.Subgraph).coe.cochromaticNumber := by
    rw [← hk]
    exact cochromatic_le_of_embedding Subgraph.topIso.symm.toEmbedding
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  let L := Nat.log 2 m + 1
  have hSm : Fintype.card S ≤ m := by
    have h := G.cliqueNum_le_chromaticNumber.trans_eq hχ
    have h' : G.cliqueNum ≤ m := by exact_mod_cast h
    simpa [hS.card_eq] using h'
  obtain ⟨R, hR⟩ := exists_small_homogeneous (V := S) L (by dsimp [L]; omega)
    (hSm.trans (Nat.lt_pow_succ_log_self (by decide) m).le)
  obtain ⟨j, hj, hRc⟩ := cochromatic_attained R
  have hclique : G.cliqueNum ≤ j * (4 * L) := by
    simpa [hS.card_eq] using card_le_mul_of_cocolorable hRc hR
  have hreal (n : ℕ) (hkn : k ≤ n) (hjn : j ≤ n) :
      (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / Real.log m) ≤ n := by
    apply gimbel_bound (by omega)
    calc
      m ≤ k * G.cliqueNum := hmain
      _ ≤ n * (n * (4 * L)) := Nat.mul_le_mul hkn (hclique.trans (Nat.mul_le_mul_right _ hjn))
      _ = 4 * L * n ^ 2 := by ring
  rcases le_total j k with h | h
  · exact ⟨⊤, k, htop, hreal k le_rfl h⟩
  · refine ⟨cliqueSubgraph hS.isClique R, j, ?_, hreal j h le_rfl⟩
    rw [coe_cliqueSubgraph]
    change (j : ℕ∞) ≤ R.cochromaticNumber
    exact hj.ge
