import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

-- Credit: @Oceanswave
/-!
# Gallai–Hasse–Roy–Vitaver theorem for directed paths in Burr's conjecture

Proves `opg-oriented-trees-in-n-chromatic-digraphs.R1.H1`: if the underlying simple graph of a
finite digraph `D` has chromatic number at least `2k - 2` (`k ≥ 2`), then `D` contains a
directed path on `k` vertices. Otherwise, choosing a maximum-size acyclic arc subset `A ⊆ D`
makes every arc of `D` comparable under `Relation.TransGen` of `A`, and coloring each vertex by
the maximum length of an `A`-path starting from it yields a proper `(k - 1)`-coloring,
contradicting `2k - 2 ≤ χ(D)`.
-/

open scoped Classical

private lemma transGen_insert {V : Type*} {A : Finset (V × V)} {u v a b : V}
    (h : Relation.TransGen (fun x y ↦ (x, y) ∈ insert (u, v) A) a b) :
    Relation.TransGen (fun x y ↦ (x, y) ∈ A) a b ∨
      (a = u ∨ Relation.TransGen (fun x y ↦ (x, y) ∈ A) a u) ∧
        (v = b ∨ Relation.TransGen (fun x y ↦ (x, y) ∈ A) v b) := by
  induction h with
  | single hstep =>
    rcases Finset.mem_insert.mp hstep with hpair | hr
    · cases hpair
      exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (.single hr)
  | tail _ hstep ih =>
    rcases Finset.mem_insert.mp hstep with hpair | hr
    · cases hpair
      rcases ih with hR | ⟨ha, _⟩
      · exact Or.inr ⟨Or.inr hR, Or.inl rfl⟩
      · exact Or.inr ⟨ha, Or.inl rfl⟩
    · rcases ih with hR | ⟨ha, hv⟩
      · exact Or.inl (hR.tail hr)
      · refine Or.inr ⟨ha, Or.inr ?_⟩
        rcases hv with rfl | hvc
        · exact .single hr
        · exact hvc.tail hr

private lemma isChain_mem_transGen {V : Type*} {R : V → V → Prop} :
    ∀ {a : V} {t : List V}, (a :: t).IsChain R → ∀ b ∈ t, Relation.TransGen R a b
  | _, [], _, _, hb => absurd hb (by simp)
  | _, c :: t', hc, b, hb => by
    obtain ⟨hac, hct⟩ := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hb with rfl | hbt'
    · exact .single hac
    · exact .head hac (isChain_mem_transGen hct b hbt')

private lemma isChain_nodup {V : Type*} {R : V → V → Prop}
    (hacyc : ∀ v, ¬ Relation.TransGen R v v) :
    ∀ {L : List V}, L.IsChain R → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, hc =>
    List.nodup_cons.mpr ⟨fun ha ↦ hacyc a (isChain_mem_transGen hc a ha),
      isChain_nodup hacyc (by
        cases t with
        | nil => exact .nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hc).2)⟩

private lemma exists_dir_path {V : Type} [Fintype V] (D : Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (hχ : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ L : List V, L.length = k ∧ L.Nodup ∧ L.IsChain D.Adj := by
  by_contra hno
  have hlt : ∀ L : List V, L.Nodup → L.IsChain D.Adj → L.length < k := fun L hnd hc ↦ by
    by_contra hge
    have hle : k ≤ L.length := Nat.le_of_not_lt hge
    exact hno ⟨L.take k, by rw [List.length_take, Nat.min_eq_left hle],
      List.Nodup.sublist (List.take_sublist k L) hnd, hc.take k⟩
  let E : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2
  let isAcyc (A : Finset (V × V)) : Prop :=
    ∀ v : V, ¬ Relation.TransGen (fun x y ↦ (x, y) ∈ A) v v
  let P : Finset (Finset (V × V)) := E.powerset.filter isAcyc
  have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset E), fun _ hv ↦ by
      cases hv with
      | single h => exact Finset.notMem_empty _ h
      | tail _ h => exact Finset.notMem_empty _ h⟩⟩
  obtain ⟨A, hAP, hAmax⟩ := Finset.exists_max_image P Finset.card hPne
  obtain ⟨hAE, hAacyc⟩ := Finset.mem_filter.mp hAP
  rw [Finset.mem_powerset] at hAE
  let R : V → V → Prop := fun x y ↦ (x, y) ∈ A
  have hcomp : ∀ u v : V, (u, v) ∈ E → Relation.TransGen R u v ∨ Relation.TransGen R v u := by
    intro u v huv
    by_cases hmem : (u, v) ∈ A
    · exact Or.inl (.single hmem)
    · right
      have hBnot : ¬ isAcyc (insert (u, v) A) := fun hBa ↦ by
        have hle := hAmax (insert (u, v) A)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huv hAE), hBa⟩)
        rw [Finset.card_insert_of_notMem hmem] at hle
        omega
      dsimp only [isAcyc] at hBnot
      push Not at hBnot
      obtain ⟨w, hw⟩ := hBnot
      rcases transGen_insert hw with hR | ⟨hwu, hvw⟩
      · exact absurd hR (hAacyc w)
      · have huv_ne : u ≠ v := (Finset.mem_filter.mp huv).2.1
        rcases hvw with rfl | hvw' <;> rcases hwu with rfl | hwu'
        · exact absurd rfl huv_ne
        · exact hwu'
        · exact hvw'
        · exact hvw'.trans hwu'
  have hA_lt : ∀ L : List V, L.IsChain R → L.length < k := fun L hc ↦
    hlt L (isChain_nodup hAacyc hc)
      (List.isChain_iff_getElem.mpr fun i hi ↦
        (Finset.mem_filter.mp (hAE (List.isChain_iff_getElem.mp hc i hi))).2.2)
  let S : V → Finset ℕ := fun v ↦
    (Finset.range k).filter fun m ↦ ∃ L : List V, L.length = m + 1 ∧ L.head? = some v ∧ L.IsChain R
  have hS0 : ∀ v : V, 0 ∈ S v := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨[v], rfl, rfl, by simp⟩⟩
  let rk : V → ℕ := fun v ↦ (S v).max' ⟨0, hS0 v⟩
  have hrk_lt : ∀ v : V, rk v < k - 1 := fun v ↦ by
    obtain ⟨_, ⟨L, hlen, _, hc⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem (S v) ⟨0, hS0 v⟩)
    have := hA_lt L hc
    dsimp only [rk]
    omega
  have hrk_step : ∀ {x y : V}, R x y → rk y < rk x := by
    intro x y hxy
    obtain ⟨_, ⟨L, hlen, hhd, hc⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem (S y) ⟨0, hS0 y⟩)
    cases L with
    | nil => cases hhd
    | cons y' t =>
      have hy' : y' = y := Option.some.inj hhd
      subst y'
      have hc' : (x :: y :: t).IsChain R := List.isChain_cons_cons.mpr ⟨hxy, hc⟩
      have hlen' : (x :: y :: t).length < k := hA_lt (x :: y :: t) hc'
      have hmem : rk y + 1 ∈ S x := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [rk]; rw [List.length_cons, hlen] at hlen'; omega),
          ⟨x :: y :: t, by dsimp only [rk]; rw [List.length_cons, hlen], rfl, hc'⟩⟩
      have hle : rk y + 1 ≤ rk x := Finset.le_max' (S x) (rk y + 1) hmem
      omega
  have hrk_trans : ∀ {x y : V}, Relation.TransGen R x y → rk y < rk x := by
    intro x y h
    induction h with
    | single hxy => exact hrk_step hxy
    | tail _ hbc ih => exact lt_trans (hrk_step hbc) ih
  have hcol : (SimpleGraph.fromRel D.Adj).Colorable (k - 1) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨rk v, hrk_lt v⟩) fun {u v} huv ↦ ?_⟩
    rw [SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne, hadj⟩ := huv
    have hcmp : Relation.TransGen R u v ∨ Relation.TransGen R v u := by
      rcases hadj with h | h
      · exact hcomp u v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h⟩)
      · exact (hcomp v u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h⟩)).symm
    intro heq
    have hrkeq : rk u = rk v := congrArg Fin.val heq
    rcases hcmp with h | h
    · exact absurd (hrk_trans h) (by omega)
    · exact absurd (hrk_trans h) (by omega)
  have hle : ((2 * k - 2 : ℕ) : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := by
    refine le_trans hχ ?_
    rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact hcol
  have hle' : 2 * k - 2 ≤ k - 1 := Nat.cast_le.mp hle
  omega

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H1 := by
  intro k hk V _ D hχ T _ ⟨σ, hσ⟩
  obtain ⟨L, hlen, hnd, hc⟩ := exists_dir_path D hk hχ
  have hle : k ≤ L.length := le_of_eq hlen.symm
  have hget : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i = j → L[i]'hi = L[j]'hj := by
    rintro i _ hi hj rfl; rfl
  refine ⟨fun a ↦ L[(σ a).val]'(lt_of_lt_of_le (σ a).isLt hle),
    fun a b heq ↦ σ.injective (Fin.ext (hnd.getElem_inj_iff.mp heq)), fun a b hab ↦ ?_⟩
  have hab' : (σ b).val = (σ a).val + 1 := hσ a b hab
  have hi : (σ a).val + 1 < L.length := hab' ▸ lt_of_lt_of_le (σ b).isLt hle
  dsimp only
  rw [hget (lt_of_lt_of_le (σ b).isLt hle) hi hab']
  exact List.isChain_iff_getElem.mp hc (σ a).val hi
