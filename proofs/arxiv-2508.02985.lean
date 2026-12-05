import OMAStatements.S_arxiv_2508_02985

/-!
Proof of Theorem 1.1 of arXiv:2508.02985 (triangle-free graphs have chromatic discrepancy at
least `χ(G) - 2`), following Lemma 3.4 and Theorem 3.3 of the source.

* `key` (Lemma 3.4): for a proper colouring `σ` with colour set `P` and `χ(G) ≥ |P| - k`,
  and any colour `i ∈ P`, some set `X` with `|X| ≤ k + 1` meeting colour `i` has a closed
  neighbourhood `N[X]` that meets every colour of `P`. Induction on `k`: if no vertex of
  colour `i` sees every colour, recolour each vertex of colour `i` with the least colour of
  `P \ {i}` missing from its neighbourhood, apply the induction hypothesis to the largest new
  colour `j`, and add one vertex.
* `induce_cn_colorable` (Theorem 3.3 for `s = 2`): in a triangle-free graph every open
  neighbourhood is independent, so `G[N[X]]` is `|X| + 1`-colourable.
* Taking `S = N[X]` with `k = |P| - χ(G)` gives `χ(G) + χ(G[S]) ≤ |P| + 2 = |σ(S)| + 2`.
-/

namespace OMA.P_arxiv_2508_02985

open Classical

variable {V : Type} [Fintype V]

/-- The closed neighbourhood `N[X]` of a finite vertex set. -/
noncomputable def cn (G : SimpleGraph V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun w => ∃ x ∈ X, w = x ∨ G.Adj x w)

lemma mem_cn {G : SimpleGraph V} {X : Finset V} {w : V} :
    w ∈ cn G X ↔ ∃ x ∈ X, w = x ∨ G.Adj x w := by
  simp [cn]

lemma cn_mono {G : SimpleGraph V} {X Y : Finset V} (h : X ⊆ Y) : cn G X ⊆ cn G Y := by
  intro w hw
  obtain ⟨x, hx, h'⟩ := mem_cn.1 hw
  exact mem_cn.2 ⟨x, h hx, h'⟩

lemma self_mem_cn {G : SimpleGraph V} {X : Finset V} {x : V} (hx : x ∈ X) : x ∈ cn G X :=
  mem_cn.2 ⟨x, hx, Or.inl rfl⟩

lemma adj_mem_cn {G : SimpleGraph V} {X : Finset V} {x w : V} (hx : x ∈ X) (h : G.Adj x w) :
    w ∈ cn G X :=
  mem_cn.2 ⟨x, hx, Or.inr h⟩

lemma colorable_of_image (G : SimpleGraph V) (τ : V → ℕ)
    (hτ : ∀ u v, G.Adj u v → τ u ≠ τ v) : G.Colorable (Finset.univ.image τ).card := by
  have c : G.Coloring (Finset.univ.image τ) :=
    SimpleGraph.Coloring.mk (fun v => ⟨τ v, Finset.mem_image_of_mem τ (Finset.mem_univ v)⟩)
      (fun {u v} h heq => hτ u v h (congrArg Subtype.val heq))
  simpa using c.colorable

/-- The recolouring step of Lemma 3.4. -/
lemma recolour (G : SimpleGraph V) (σ : V → ℕ) (hσ : ∀ u v, G.Adj u v → σ u ≠ σ v) (i : ℕ)
    (hB : ∀ v, σ v = i → ∃ c, c ∈ Finset.univ.image σ ∧ c ≠ i ∧ ∀ w, G.Adj v w → σ w ≠ c) :
    ∃ σ' : V → ℕ, (∀ u v, G.Adj u v → σ' u ≠ σ' v) ∧
      (∀ v, σ v ≠ i → σ' v = σ v) ∧
      (∀ v, σ v = i → σ' v ∈ Finset.univ.image σ ∧ σ' v ≠ i ∧
        (∀ w, G.Adj v w → σ w ≠ σ' v) ∧
        ∀ c ∈ Finset.univ.image σ, c ≠ i → c < σ' v → ∃ w, G.Adj v w ∧ σ w = c) := by
  let σ' : V → ℕ := fun v => if h : σ v = i then Nat.find (hB v h) else σ v
  have ha : ∀ v, σ v ≠ i → σ' v = σ v := fun v h => by simp [σ', h]
  have hb : ∀ v, σ v = i → σ' v ∈ Finset.univ.image σ ∧ σ' v ≠ i ∧
      (∀ w, G.Adj v w → σ w ≠ σ' v) ∧
      ∀ c ∈ Finset.univ.image σ, c ≠ i → c < σ' v → ∃ w, G.Adj v w ∧ σ w = c := by
    intro v h
    have e : σ' v = Nat.find (hB v h) := by simp [σ', h]
    have hs := Nat.find_spec (hB v h)
    refine ⟨e ▸ hs.1, e ▸ hs.2.1, e ▸ hs.2.2, ?_⟩
    intro c hc hci hlt
    rw [e] at hlt
    have hm := Nat.find_min (hB v h) hlt
    by_contra hcon
    exact hm ⟨hc, hci, fun w hw e => hcon ⟨w, hw, e⟩⟩
  refine ⟨σ', ?_, ha, hb⟩
  intro u w huw
  by_cases hu : σ u = i
  · have hw : σ w ≠ i := fun hw => hσ u w huw (hu.trans hw.symm)
    rw [ha w hw]
    exact fun e => (hb u hu).2.2.1 w huw e.symm
  · by_cases hw : σ w = i
    · rw [ha u hu]
      exact (hb w hw).2.2.1 u huw.symm
    · rw [ha u hu, ha w hw]
      exact hσ u w huw

/-- If no vertex of colour `i` sees every colour, recolour. -/
lemma recolour' (G : SimpleGraph V) (σ : V → ℕ) (hσ : ∀ u v, G.Adj u v → σ u ≠ σ v) (i : ℕ)
    (hA : ¬ ∃ v, σ v = i ∧ Finset.univ.image σ ⊆ (cn G {v}).image σ) :
    ∃ σ' : V → ℕ, (∀ u v, G.Adj u v → σ' u ≠ σ' v) ∧
      (∀ v, σ v ≠ i → σ' v = σ v) ∧
      (∀ v, σ v = i → σ' v ∈ Finset.univ.image σ ∧ σ' v ≠ i ∧
        (∀ w, G.Adj v w → σ w ≠ σ' v) ∧
        ∀ c ∈ Finset.univ.image σ, c ≠ i → c < σ' v → ∃ w, G.Adj v w ∧ σ w = c) ∧
      Finset.univ.image σ' ⊆ (Finset.univ.image σ).erase i := by
  have hB : ∀ v, σ v = i → ∃ c, c ∈ Finset.univ.image σ ∧ c ≠ i ∧
      ∀ w, G.Adj v w → σ w ≠ c := by
    intro v hv
    have hn : ¬ Finset.univ.image σ ⊆ (cn G {v}).image σ := fun h => hA ⟨v, hv, h⟩
    obtain ⟨c, hc, hc'⟩ := Finset.not_subset.1 hn
    refine ⟨c, hc, ?_, ?_⟩
    · rintro rfl
      exact hc' (Finset.mem_image.2 ⟨v, self_mem_cn (by simp), hv⟩)
    · intro w hw e
      exact hc' (Finset.mem_image.2 ⟨w, adj_mem_cn (by simp) hw, e⟩)
  obtain ⟨σ', hσ', ha, hb⟩ := recolour G σ hσ i hB
  refine ⟨σ', hσ', ha, hb, ?_⟩
  intro c hc
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
  by_cases hv : σ v = i
  · exact Finset.mem_erase.2 ⟨(hb v hv).2.1, (hb v hv).1⟩
  · rw [ha v hv]
    exact Finset.mem_erase.2 ⟨hv, Finset.mem_image_of_mem σ (Finset.mem_univ v)⟩

/-- Lemma 3.4 of the source. -/
lemma key (G : SimpleGraph V) (k : ℕ) :
    ∀ (σ : V → ℕ), (∀ u v, G.Adj u v → σ u ≠ σ v) →
      (∀ m, G.Colorable m → (Finset.univ.image σ).card ≤ m + k) →
      ∀ i ∈ Finset.univ.image σ,
        ∃ X : Finset V, X.card ≤ k + 1 ∧ (∃ x ∈ X, σ x = i) ∧
          Finset.univ.image σ ⊆ (cn G X).image σ := by
  induction k with
  | zero =>
    intro σ hσ hk i hi
    by_cases hA : ∃ v, σ v = i ∧ Finset.univ.image σ ⊆ (cn G {v}).image σ
    · obtain ⟨v, hv, hcov⟩ := hA
      exact ⟨{v}, by simp, ⟨v, by simp, hv⟩, hcov⟩
    · exfalso
      obtain ⟨σ', hσ', -, -, hsub⟩ := recolour' G σ hσ i hA
      have h1 := hk _ (colorable_of_image G σ' hσ')
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi] at h2
      have h3 : 0 < (Finset.univ.image σ).card := Finset.card_pos.2 ⟨i, hi⟩
      omega
  | succ k ih =>
    intro σ hσ hk i hi
    by_cases hA : ∃ v, σ v = i ∧ Finset.univ.image σ ⊆ (cn G {v}).image σ
    · obtain ⟨v, hv, hcov⟩ := hA
      exact ⟨{v}, by simp, ⟨v, by simp, hv⟩, hcov⟩
    obtain ⟨σ', hσ', ha, hb, hsub⟩ := recolour' G σ hσ i hA
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at h2
    have hk' : ∀ m, G.Colorable m → (Finset.univ.image σ').card ≤ m + k := by
      intro m hm
      have := hk m hm
      omega
    obtain ⟨v0, -, hv0⟩ := Finset.mem_image.1 hi
    obtain ⟨r, hrU, hrmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun v => σ v = i)) σ'
      ⟨v0, by simp [hv0]⟩
    have hri : σ r = i := (Finset.mem_filter.1 hrU).2
    set j := σ' r with hj
    have hjP' : j ∈ Finset.univ.image σ' := Finset.mem_image_of_mem σ' (Finset.mem_univ r)
    obtain ⟨X', hX'card, ⟨u, huX', hu⟩, hcov'⟩ := ih σ' hσ' hk' j hjP'
    -- one vertex `R` of colour `i` recoloured `j`, one vertex `T` of colour `j`
    obtain ⟨v, R, T, hR, hT, hRi, hRj, hTj⟩ : ∃ v R T, R ∈ insert v X' ∧ T ∈ insert v X' ∧
        σ R = i ∧ σ' R = j ∧ σ T = j := by
      by_cases hui : σ u = i
      · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (hu ▸ (hb u hui).1)
        exact ⟨t, u, t, Finset.mem_insert_of_mem huX', Finset.mem_insert_self t X', hui, hu, ht⟩
      · refine ⟨r, r, u, Finset.mem_insert_self r X', Finset.mem_insert_of_mem huX', hri, rfl, ?_⟩
        rw [← ha u hui, hu]
    refine ⟨insert v X', ?_, ⟨R, hR, hRi⟩, ?_⟩
    · have := Finset.card_insert_le v X'
      omega
    intro c hc
    have hsubX : X' ⊆ insert v X' := Finset.subset_insert v X'
    by_cases hci : c = i
    · exact Finset.mem_image.2 ⟨R, self_mem_cn hR, hRi.trans hci.symm⟩
    by_cases hcj : c = j
    · exact Finset.mem_image.2 ⟨T, self_mem_cn hT, hTj.trans hcj.symm⟩
    rcases lt_or_gt_of_ne hcj with hlt | hgt
    · obtain ⟨w, hw, hwc⟩ := (hb R hRi).2.2.2 c hc hci (hRj ▸ hlt)
      exact Finset.mem_image.2 ⟨w, adj_mem_cn hR hw, hwc⟩
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hc
      have hyi : σ y ≠ i := fun h => hci (hy ▸ h)
      have hcP' : c ∈ Finset.univ.image σ' :=
        Finset.mem_image.2 ⟨y, Finset.mem_univ y, (ha y hyi).trans hy⟩
      obtain ⟨w, hw, hwc⟩ := Finset.mem_image.1 (hcov' hcP')
      have hwi : σ w ≠ i := by
        intro h
        have := hrmax w (by simp [h])
        omega
      exact Finset.mem_image.2 ⟨w, cn_mono hsubX hw, (ha w hwi).symm.trans hwc⟩

/-- Theorem 3.3 of the source for `s = 2`: in a triangle-free graph, `G[N[X]]` is
`(|X| + 1)`-colourable. -/
lemma induce_cn_colorable (G : SimpleGraph V) (hG : G.CliqueFree 3) (X : Finset V) :
    (G.induce (↑(cn G X) : Set V)).Colorable (X.card + 1) := by
  let c : (↑(cn G X) : Set V) → Option X := fun s =>
    if h : ∃ x ∈ X, G.Adj x s.1 then some ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    else none
  have hc : ∀ {s t : (↑(cn G X) : Set V)}, (G.induce (↑(cn G X) : Set V)).Adj s t →
      c s ≠ c t := by
    intro s t hst heq
    have hst' : G.Adj s.1 t.1 := hst
    by_cases hs : ∃ x ∈ X, G.Adj x s.1
    · by_cases ht : ∃ x ∈ X, G.Adj x t.1
      · simp only [c, dif_pos hs, dif_pos ht, Option.some.injEq, Subtype.mk.injEq] at heq
        have h1 := (Classical.choose_spec hs).2
        have h2 := (Classical.choose_spec ht).2
        rw [heq] at h1
        exact hG {Classical.choose ht, s.1, t.1}
          (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, hst'⟩)
      · simp [c, dif_pos hs, dif_neg ht] at heq
    · by_cases ht : ∃ x ∈ X, G.Adj x t.1
      · simp [c, dif_neg hs, dif_pos ht] at heq
      · obtain ⟨x, hx, hx'⟩ := mem_cn.1 (Finset.mem_coe.1 s.2)
        rcases hx' with h | h
        · exact ht ⟨s.1, h ▸ hx, hst'⟩
        · exact hs ⟨x, hx, h⟩
  have col : (G.induce (↑(cn G X) : Set V)).Coloring (Option X) :=
    SimpleGraph.Coloring.mk c (fun h => hc h)
  simpa using col.colorable

theorem main_nat (G : SimpleGraph V) (hG : G.CliqueFree 3) (τ : V → ℕ)
    (hτ : ∀ u v, G.Adj u v → τ u ≠ τ v) :
    ∃ S : Set V,
      G.chromaticNumber + (G.induce S).chromaticNumber ≤ ((τ '' S).ncard : ℕ∞) + 2 := by
  have hcol := colorable_of_image G τ hτ
  have hex : ∃ n, G.Colorable n := ⟨_, hcol⟩
  set n0 := Nat.find hex with hn0
  have hχ : G.chromaticNumber ≤ n0 := (Nat.find_spec hex).chromaticNumber_le
  have hmin : ∀ m, G.Colorable m → n0 ≤ m := fun m hm => Nat.find_min' hex hm
  have hn0P : n0 ≤ (Finset.univ.image τ).card := hmin _ hcol
  obtain ⟨X, hXcard, hXcov⟩ : ∃ X : Finset V,
      X.card ≤ (Finset.univ.image τ).card - n0 + 1 ∧
        Finset.univ.image τ ⊆ (cn G X).image τ := by
    by_cases hP : (Finset.univ.image τ).Nonempty
    · obtain ⟨i, hi⟩ := hP
      obtain ⟨X, h1, -, h3⟩ := key G ((Finset.univ.image τ).card - n0) τ hτ
        (fun m hm => by have := hmin m hm; omega) i hi
      exact ⟨X, h1, h3⟩
    · refine ⟨∅, by simp, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hP]
      exact Finset.empty_subset _
  refine ⟨↑(cn G X), ?_⟩
  have hS := (induce_cn_colorable G hG X).chromaticNumber_le
  have hcard : (Finset.univ.image τ).card ≤ (τ '' ↑(cn G X)).ncard := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_le_card hXcov
  calc G.chromaticNumber + (G.induce (↑(cn G X) : Set V)).chromaticNumber
      ≤ (n0 : ℕ∞) + ((X.card + 1 : ℕ) : ℕ∞) := add_le_add hχ hS
    _ = ((n0 + (X.card + 1) : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (((τ '' ↑(cn G X)).ncard + 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : n0 + (X.card + 1) ≤ (τ '' ↑(cn G X)).ncard + 2)
    _ = ((τ '' ↑(cn G X)).ncard : ℕ∞) + 2 := by push_cast; ring

theorem main_proof : type_of% @OMA.S_arxiv_2508_02985.main := by
  intro V _ G hG C σ hσ
  -- relabel the colours injectively by natural numbers
  obtain ⟨e⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  let f : C → ℕ := fun c => if h : ∃ w, σ w = c then (e (Classical.choose h) : ℕ) else 0
  have hf : ∀ a b, f (σ a) = f (σ b) → σ a = σ b := by
    intro a b hab
    have ha : ∃ w, σ w = σ a := ⟨a, rfl⟩
    have hb : ∃ w, σ w = σ b := ⟨b, rfl⟩
    simp only [f, dif_pos ha, dif_pos hb] at hab
    have := e.injective (Fin.ext hab)
    rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, this]
  obtain ⟨S, hS⟩ := main_nat G hG (f ∘ σ) (fun u v h e' => hσ u v h (hf u v e'))
  refine ⟨S, ?_⟩
  have hinj : Set.InjOn f (σ '' S) := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    exact hf a b h
  rw [Set.image_comp, hinj.ncard_image] at hS
  exact hS

end OMA.P_arxiv_2508_02985

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_02985.main :=
  OMA.P_arxiv_2508_02985.main_proof
