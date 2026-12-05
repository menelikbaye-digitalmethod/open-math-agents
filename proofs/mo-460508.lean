import OMAStatements.S_mo_460508

-- Problem: Some version of graph removal lemma (MathOverflow 460508)
-- Upstream: statements/mo-460508.lean (declaration OMA.S_mo_460508.main)
-- Proof outline (Szemerédi regularity + greedy hom-removal):
-- 1. Choose δ = min (α / 8) (1 / 2), ε₀ = min (α / 16) (min (δ / 2) ((δ / 2)^k / (2 * k))),
--    l = ⌈8 / α⌉₊ + 1, and n₀ large enough that every part of an ε₀-regular equipartition
--    of size ≤ bound ε₀ l has size > 2 * k / (δ / 2)^k.
-- 2. Take H = G.regularityReduced P ε₀ δ; Mathlib's regularity bounds give e(G) - e(H) ≤ α n².
-- 3. Any homomorphism F →g H maps edges of F into distinct ε₀-uniform pairs of density ≥ δ;
--    greedy vertex-by-vertex embedding produces a copy of F in G, contradicting F.Free G.

namespace OMA.P460508

open Finset Fintype SimpleGraph

private lemma card_interedges_eq_sum_filter {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (s t : Finset α) :
    #(G.interedges s t) = ∑ x ∈ s, #{y ∈ t | G.Adj x y} := by
  dsimp only [SimpleGraph.interedges]
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpq1 hpq2
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hpq1 hpq2
    obtain ⟨_, _, rfl⟩ := hpq1
    obtain ⟨_, _, h2⟩ := hpq2
    exact hxy (congrArg Prod.fst h2).symm

private lemma regularityReduced_edge_loss {α : Type*} [DecidableEq α] [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset α))
    (hP_eq : P.IsEquipartition) {ε₀ δ α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hP_unif : P.IsUniform G ε₀)
    (hα₀ : 0 < α₀) (hε₀_le : ε₀ ≤ α₀ / 16)
    (hδ : 0 < δ) (hδ_le : δ ≤ α₀ / 8)
    (hP_parts : 4 / (α₀ / 2) ≤ (#P.parts : ℝ))
    (hA_ne : (Finset.univ : Finset α).Nonempty) :
    let H := G.regularityReduced P ε₀ δ
    (G.edgeSet.ncard : ℝ) - α₀ * (Fintype.card α : ℝ) ^ 2 ≤ (H.edgeSet.ncard : ℝ) := by
  classical
  intro H
  let n := Fintype.card α
  have hHle : H ≤ G := SimpleGraph.regularityReduced_le
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    simpa [SimpleGraph.mem_edgeFinset] using SimpleGraph.edgeSet_mono hHle (by simpa using he)
  have hncardG : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  have hncardH : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
  have hdiff_eq : (G.edgeSet.ncard : ℝ) - (H.edgeSet.ncard : ℝ) =
      (#(G.edgeFinset \ H.edgeFinset) : ℝ) := by
    rw [hncardG, hncardH, ← Nat.cast_sub (Finset.card_le_card hsub), Finset.card_sdiff_of_subset hsub]
  have hS_card : (#(G.edgeFinset \ H.edgeFinset) : ℝ) ≤
      (#((Finset.univ ×ˢ Finset.univ : Finset (α × α)).filter
        (fun p => G.Adj p.1 p.2 ∧ ¬H.Adj p.1 p.2)) : ℝ) := by
    norm_cast
    refine Finset.card_le_card_of_injOn (fun e => Quot.out e) ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
      have hmk : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_⟩)
      · rw [← SimpleGraph.mem_edgeSet, hmk]; exact he.1
      · rw [← SimpleGraph.mem_edgeSet, hmk]; exact he.2
    · intro e₁ _ e₂ _ h
      have h1 : s((Quot.out e₁).1, (Quot.out e₁).2) = e₁ := Quot.out_eq e₁
      have h2 : s((Quot.out e₂).1, (Quot.out e₂).2) = e₂ := Quot.out_eq e₂
      rw [← h1, ← h2]
      exact congrArg (fun p => s(p.1, p.2)) h
  have hfilter_sub :
      (Finset.univ ×ˢ Finset.univ : Finset (α × α)).filter
        (fun p => G.Adj p.1 p.2 ∧ ¬H.Adj p.1 p.2) ⊆
      (P.nonUniforms G ε₀).biUnion (fun (U, V) => U ×ˢ V) ∪ P.parts.biUnion Finset.offDiag ∪
        (P.sparsePairs G δ).biUnion (fun (U, V) => G.interedges U V) := by
    rintro ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      H, SimpleGraph.regularityReduced_adj, not_and, not_exists, not_le,
      Finset.mem_biUnion, Finset.mem_union, Prod.exists, Finset.mem_offDiag, and_imp,
      or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs,
      SimpleGraph.mem_interedges_iff]
    intro hG hnot
    replace hnot := hnot hG
    obtain ⟨U, hU, hx⟩ := P.exists_mem (Finset.mem_univ x)
    obtain ⟨V, hV, hy⟩ := P.exists_mem (Finset.mem_univ y)
    obtain rfl | hUV := eq_or_ne U V
    · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj hG⟩)
    · by_cases hUnif : G.IsUniform ε₀ U V
      · exact Or.inr (Or.inr ⟨U, V, hU, hV, hUV, hnot _ hU _ hV hx hy hUV hUnif, hx, hy, hG⟩)
      · exact Or.inl ⟨U, V, hU, hV, hUV, hUnif, hx, hy⟩
  have h1_bd : (#((P.nonUniforms G ε₀).biUnion (fun (U, V) => U ×ˢ V)) : ℝ) ≤
      4 * ε₀ * (n : ℝ) ^ 2 := by
    simpa [n] using (hP_eq.sum_nonUniforms_lt (G := G) hA_ne hε₀ hP_unif).le
  have h2_bd : (#(P.parts.biUnion Finset.offDiag) : ℝ) ≤ (α₀ / 2) / 2 * (n : ℝ) ^ 2 := by
    simpa [n] using hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (show (0 : ℝ) < α₀ / 2 by positivity) hP_parts
  have h3_bd : (#((P.sparsePairs G δ).biUnion (fun (U, V) => G.interedges U V)) : ℝ) ≤
      4 * δ * (n : ℝ) ^ 2 := by
    simpa [n] using hP_eq.card_interedges_sparsePairs_le (G := G) hδ.le
  have h_union_bd : (#((P.nonUniforms G ε₀).biUnion (fun (U, V) => U ×ˢ V) ∪
      P.parts.biUnion Finset.offDiag ∪
      (P.sparsePairs G δ).biUnion (fun (U, V) => G.interedges U V)) : ℝ) ≤
      α₀ * (n : ℝ) ^ 2 := by
    have hcard : (#((P.nonUniforms G ε₀).biUnion (fun (U, V) => U ×ˢ V) ∪
        P.parts.biUnion Finset.offDiag ∪
        (P.sparsePairs G δ).biUnion (fun (U, V) => G.interedges U V)) : ℝ) ≤
        (#((P.nonUniforms G ε₀).biUnion (fun (U, V) => U ×ˢ V)) : ℝ) +
        (#(P.parts.biUnion Finset.offDiag) : ℝ) +
        (#((P.sparsePairs G δ).biUnion (fun (U, V) => G.interedges U V)) : ℝ) := by
      norm_cast
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff_le : (G.edgeSet.ncard : ℝ) - (H.edgeSet.ncard : ℝ) ≤ α₀ * (n : ℝ) ^ 2 := by
    rw [hdiff_eq]
    exact hS_card.trans ((Nat.cast_le.mpr (Finset.card_le_card hfilter_sub)).trans h_union_bd)
  linarith

private lemma bad_vertices_lt {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {ε₀ δ : ℝ}
    {U V S T : Finset α} (hUnif : G.IsUniform ε₀ U V) (hDens : δ ≤ (G.edgeDensity U V : ℝ))
    (hε₀ : 0 < ε₀) (hU : 0 < #U) (hV : 0 < #V)
    (hSU : S ⊆ U) (hTV : T ⊆ V) (hT : ε₀ * #V ≤ #T) :
    (#(S.filter (fun v => (#(T.filter (G.Adj v)) : ℝ) < (δ - ε₀) * #T)) : ℝ) < ε₀ * #U := by
  by_contra hge
  push Not at hge
  let B := S.filter (fun v => (#(T.filter (G.Adj v)) : ℝ) < (δ - ε₀) * #T)
  have hB_pos : (0 : ℝ) < #B := lt_of_lt_of_le (mul_pos hε₀ (Nat.cast_pos.mpr hU)) hge
  have hT_pos : (0 : ℝ) < #T := lt_of_lt_of_le (mul_pos hε₀ (Nat.cast_pos.mpr hV)) hT
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)
  have hBT_unif : |(G.edgeDensity B T : ℝ) - (G.edgeDensity U V : ℝ)| < ε₀ :=
    hUnif (Finset.filter_subset _ _ |>.trans hSU) hTV (by linarith) (by linarith)
  have hBT_gt : δ - ε₀ < (G.edgeDensity B T : ℝ) := by
    linarith [(abs_lt.mp hBT_unif).1]
  have hinter_lt : (#(G.interedges B T) : ℝ) < (#B : ℝ) * ((δ - ε₀) * (#T : ℝ)) := by
    rw [card_interedges_eq_sum_filter, Nat.cast_sum]
    have hsum := Finset.sum_lt_sum_of_nonempty hB_ne (f := fun v => (#(T.filter (G.Adj v)) : ℝ))
      (g := fun _ => (δ - ε₀) * (#T : ℝ)) (fun v hv => (Finset.mem_filter.mp hv).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hBT_lt : (G.edgeDensity B T : ℝ) < δ - ε₀ := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, div_lt_iff₀ (mul_pos hB_pos hT_pos)]
    calc
      (#(Rel.interedges G.Adj B T) : ℝ) = #(G.interedges B T) := rfl
      _ < (#B : ℝ) * ((δ - ε₀) * (#T : ℝ)) := hinter_lt
      _ = (δ - ε₀) * ((#B : ℝ) * (#T : ℝ)) := by ring
  linarith

private lemma greedy_embed {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hε_half : ε₀ ≤ δ / 2) (hδ_half : δ ≤ 1 / 2)
    (hε_k : (k : ℝ) * ε₀ ≤ (δ / 2) ^ k / 2)
    (U : Fin k → Finset α)
    (hU_size : ∀ j : Fin k, (2 * (k : ℝ)) / (δ / 2) ^ k < (#(U j) : ℝ))
    (hU_pairs : ∀ i j : Fin k, F.Adj i j → G.IsUniform ε₀ (U i) (U j) ∧ δ ≤ (G.edgeDensity (U i) (U j) : ℝ)) :
    Nonempty (F.Copy G) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (mul_pos zero_lt_two hε₀) (by linarith)
  have hc_pos : 0 < (δ / 2) ^ k := pow_pos (by positivity) k
  have hc_mono : ∀ i : ℕ, i ≤ k → (δ / 2) ^ k ≤ (δ / 2) ^ i := fun i hi =>
    pow_le_pow_of_le_one (by positivity) (by linarith) hi
  have hε_ck : ε₀ ≤ (δ / 2) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  suffices h : ∀ (i : ℕ) (hi : i ≤ k),
      ∃ (ψ : Fin i → α) (S : Fin k → Finset α),
        Function.Injective ψ ∧
        (∀ a b : Fin i, F.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ → G.Adj (ψ a) (ψ b)) ∧
        (∀ a : Fin i, ∀ j : Fin k, i ≤ j.1 → F.Adj ⟨a.1, by omega⟩ j → ∀ y ∈ S j, G.Adj (ψ a) y) ∧
        (∀ j : Fin k, i ≤ j.1 → S j ⊆ U j ∧ (δ / 2) ^ i * (#(U j) : ℝ) ≤ (#(S j) : ℝ)) by
    obtain ⟨ψ, _, hinj, hadj, _, _⟩ := h k le_rfl
    exact ⟨⟨⟨ψ, fun {a b} hab => hadj a b hab⟩, hinj⟩⟩
  intro i hi
  induction i with
  | zero =>
      refine ⟨Fin.elim0, U, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      intro j _
      exact ⟨Subset.rfl, by simp⟩
  | succ i ih =>
      obtain ⟨ψ, S, hinj, hadj, hcand, hS⟩ := ih (Nat.le_of_succ_le hi)
      let i_fin : Fin k := ⟨i, hi⟩
      have hUi_sub := (hS i_fin (le_refl i)).1
      have hUi_card := (hS i_fin (le_refl i)).2
      have hUi_pos : 0 < #(U i_fin) := by
        have : (0 : ℝ) < #(U i_fin) := lt_trans (div_pos (by positivity) hc_pos) (hU_size i_fin)
        exact Nat.cast_pos.mp this
      let B : Fin k → Finset α := fun j =>
        (S i_fin).filter (fun v => (#((S j).filter (G.Adj v)) : ℝ) < (δ - ε₀) * (#(S j) : ℝ))
      have hB_lt : ∀ j : Fin k, i < j.1 → F.Adj i_fin j → (#(B j) : ℝ) < ε₀ * (#(U i_fin) : ℝ) := by
        intro j hij hFij
        have hUj_sub := (hS j (Nat.le_of_lt hij)).1
        have hUj_card := (hS j (Nat.le_of_lt hij)).2
        have hUj_pos : 0 < #(U j) := by
          have : (0 : ℝ) < #(U j) := lt_trans (div_pos (by positivity) hc_pos) (hU_size j)
          exact Nat.cast_pos.mp this
        obtain ⟨hUnif, hDens⟩ := hU_pairs i_fin j hFij
        have hSi_ge : ε₀ * (#(U i_fin) : ℝ) ≤ (#(S i_fin) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (hε_ck.trans (hc_mono i (Nat.le_of_succ_le hi)))
            (Nat.cast_nonneg _)) hUi_card
        have hSj_ge : ε₀ * (#(U j) : ℝ) ≤ (#(S j) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (hε_ck.trans (hc_mono i (Nat.le_of_succ_le hi)))
            (Nat.cast_nonneg _)) hUj_card
        exact bad_vertices_lt G hUnif hDens hε₀ hUi_pos hUj_pos hUi_sub hUj_sub hSj_ge
      let J_adj := Finset.univ.filter (fun j : Fin k => i < j.1 ∧ F.Adj i_fin j)
      let bad : Finset α := J_adj.biUnion B ∪ Finset.univ.image ψ
      have hbad_lt : (#bad : ℝ) < (#(S i_fin) : ℝ) := by
        have hJ_card : (#J_adj : ℝ) ≤ (k : ℝ) := by
          norm_cast
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h1 : (#(J_adj.biUnion B) : ℝ) ≤ (#J_adj : ℝ) * (ε₀ * (#(U i_fin) : ℝ)) := by
          calc
            (#(J_adj.biUnion B) : ℝ) ≤ ∑ j ∈ J_adj, (#(B j) : ℝ) := by
                norm_cast; exact Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ J_adj, ε₀ * (#(U i_fin) : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hmem := Finset.mem_filter.mp hj
                exact (hB_lt j hmem.2.1 hmem.2.2).le
            _ = (#J_adj : ℝ) * (ε₀ * (#(U i_fin) : ℝ)) := by simp
        have h2 : (#(Finset.univ.image ψ) : ℝ) ≤ (i : ℝ) := by
          norm_cast
          exact Finset.card_image_le.trans (by simp)
        have h3 : (#bad : ℝ) ≤ (k : ℝ) * ε₀ * (#(U i_fin) : ℝ) + (i : ℝ) := by
          have hcup : (#bad : ℝ) ≤ (#(J_adj.biUnion B) : ℝ) + (#(Finset.univ.image ψ) : ℝ) := by
            norm_cast; exact Finset.card_union_le _ _
          have hJ_nonneg : 0 ≤ ε₀ * (#(U i_fin) : ℝ) := by positivity
          nlinarith
        have hU_gt : (k : ℝ) < (δ / 2) ^ k / 2 * (#(U i_fin) : ℝ) := by
          have := mul_lt_mul_of_pos_left (hU_size i_fin) (show 0 < (δ / 2) ^ k / 2 by positivity)
          have heq : (δ / 2) ^ k / 2 * (2 * (k : ℝ) / (δ / 2) ^ k) = (k : ℝ) := by
            field_simp [hc_pos.ne']
          linarith
        have hi_lt_k : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi
        have h_ck_le : (δ / 2) ^ k ≤ (δ / 2) ^ i := hc_mono i (Nat.le_of_succ_le hi)
        have h_cU : (δ / 2) ^ k * (#(U i_fin) : ℝ) ≤ (#(S i_fin) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right h_ck_le (Nat.cast_nonneg _)) hUi_card
        have h_kεU : (k : ℝ) * ε₀ * (#(U i_fin) : ℝ) ≤ (δ / 2) ^ k / 2 * (#(U i_fin) : ℝ) :=
          mul_le_mul_of_nonneg_right hε_k (Nat.cast_nonneg _)
        linarith
      have hsdiff_ne : (S i_fin \ bad).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have hle : (#(S i_fin) : ℝ) ≤ (#bad : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        linarith
      obtain ⟨v, hv⟩ := hsdiff_ne
      rw [Finset.mem_sdiff] at hv
      obtain ⟨hvSi, hv_nbad⟩ := hv
      have hv_nimg : ∀ a : Fin i, ψ a ≠ v := fun a ha =>
        hv_nbad (Finset.mem_union_right _ (Finset.mem_image_of_mem ψ (Finset.mem_univ a) |> fun hm => ha ▸ hm))
      let ψ' : Fin (i + 1) → α := fun a => if h : a.1 < i then ψ ⟨a.1, h⟩ else v
      let S' : Fin k → Finset α := fun j =>
        if i < j.1 ∧ F.Adj i_fin j then (S j).filter (G.Adj v) else S j
      refine ⟨ψ', S', ?_, ?_, ?_, ?_⟩
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha : a.1 < i <;> by_cases hb : b.1 < i
        · simp only [ψ', dif_pos ha, dif_pos hb] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
        · simp only [ψ', dif_pos ha, dif_neg hb] at hab
          exact (hv_nimg ⟨a.1, ha⟩ hab).elim
        · simp only [ψ', dif_neg ha, dif_pos hb] at hab
          exact (hv_nimg ⟨b.1, hb⟩ hab.symm).elim
        · ext; omega
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha : a.1 < i <;> by_cases hb : b.1 < i
        · simp only [ψ', dif_pos ha, dif_pos hb]
          exact hadj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
        · simp only [ψ', dif_pos ha, dif_neg hb]
          have hb' : (⟨b.1, by omega⟩ : Fin k) = i_fin := Fin.ext (by dsimp [i_fin]; omega)
          rw [hb'] at hab
          exact hcand ⟨a.1, ha⟩ i_fin (le_refl i) hab v hvSi
        · simp only [ψ', dif_neg ha, dif_pos hb]
          have ha' : (⟨a.1, by omega⟩ : Fin k) = i_fin := Fin.ext (by dsimp [i_fin]; omega)
          rw [ha'] at hab
          exact (hcand ⟨b.1, hb⟩ i_fin (le_refl i) hab.symm v hvSi).symm
        · exfalso
          have ha' : (⟨a.1, by omega⟩ : Fin k) = i_fin := Fin.ext (by dsimp [i_fin]; omega)
          have hb' : (⟨b.1, by omega⟩ : Fin k) = i_fin := Fin.ext (by dsimp [i_fin]; omega)
          rw [ha', hb'] at hab
          exact F.ne_of_adj hab rfl
      · intro a j hij hFaj y hy
        have ha_lt := a.isLt
        by_cases ha : a.1 < i
        · simp only [ψ', dif_pos ha]
          have hysj : y ∈ S j := by
            dsimp only [S'] at hy
            split_ifs at hy with hcond
            · exact (Finset.mem_filter.mp hy).1
            · exact hy
          exact hcand ⟨a.1, ha⟩ j (by omega) hFaj y hysj
        · simp only [ψ', dif_neg ha]
          have ha' : (⟨a.1, by omega⟩ : Fin k) = i_fin := Fin.ext (by dsimp [i_fin]; omega)
          rw [ha'] at hFaj
          have hcond : i < j.1 ∧ F.Adj i_fin j := ⟨by omega, hFaj⟩
          dsimp only [S'] at hy
          rw [if_pos hcond] at hy
          exact (Finset.mem_filter.mp hy).2
      · intro j hij
        by_cases hFij : F.Adj i_fin j
        · have hcond : i < j.1 ∧ F.Adj i_fin j := ⟨by omega, hFij⟩
          have hv_nB : v ∉ B j := fun hvB =>
            hv_nbad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcond⟩, hvB⟩))
          have hfilt_ge : (δ - ε₀) * (#(S j) : ℝ) ≤ (#((S j).filter (G.Adj v)) : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hv_nB (Finset.mem_filter.mpr ⟨hvSi, hlt⟩)
          have hSj_sub := (hS j (by omega)).1
          have hSj_card := (hS j (by omega)).2
          refine ⟨?_, ?_⟩
          · dsimp only [S']; rw [if_pos hcond]; exact (Finset.filter_subset _ _).trans hSj_sub
          · dsimp only [S']; rw [if_pos hcond]
            have h1 : (δ / 2) * (#(S j) : ℝ) ≤ (δ - ε₀) * (#(S j) : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            have h2 : (δ / 2) ^ (i + 1) * (#(U j) : ℝ) ≤ (δ / 2) * (#(S j) : ℝ) := by
              rw [pow_succ', mul_assoc]
              exact mul_le_mul_of_nonneg_left hSj_card (by positivity)
            exact h2.trans (h1.trans hfilt_ge)
        · have hnot : ¬(i < j.1 ∧ F.Adj i_fin j) := fun h => hFij h.2
          have hSj_sub := (hS j (by omega)).1
          have hSj_card := (hS j (by omega)).2
          refine ⟨?_, ?_⟩
          · dsimp only [S']; rw [if_neg hnot]; exact hSj_sub
          · dsimp only [S']; rw [if_neg hnot]
            have hpow : (δ / 2) ^ (i + 1) ≤ (δ / 2) ^ i := by
              rw [pow_succ']
              exact mul_le_of_le_one_left (by positivity) (by linarith)
            exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hSj_card

theorem solution : type_of% @OMA.S_mo_460508.main := by
  classical
  intro V _ F α hα
  let k := Fintype.card V
  by_cases hk0 : k = 0
  · refine ⟨0, fun n _ G hFree => ?_⟩
    exfalso
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hk0
    exact hFree ⟨⟨isEmptyElim, fun {a} => isEmptyElim a⟩, isEmptyElim⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let δ : ℝ := min (α / 8) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_α : δ ≤ α / 8 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hc_pos : 0 < (δ / 2) ^ k := pow_pos (by positivity) k
  let ε₀ : ℝ := min (α / 16) (min (δ / 2) ((δ / 2) ^ k / (2 * (k : ℝ))))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₀_le_α : ε₀ ≤ α / 16 := min_le_left _ _
  have hε₀_half : ε₀ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_k : (k : ℝ) * ε₀ ≤ (δ / 2) ^ k / 2 := by
    have hle : ε₀ ≤ (δ / 2) ^ k / (2 * (k : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left hle hk_pos.le
    have heq : (k : ℝ) * ((δ / 2) ^ k / (2 * (k : ℝ))) = (δ / 2) ^ k / 2 := by
      field_simp [hk_pos.ne']
    linarith
  let l : ℕ := Nat.ceil (8 / α) + 1
  let M : ℕ := SzemerediRegularity.bound ε₀ l
  let n₀ : ℕ := max l (M * (Nat.ceil ((2 * (k : ℝ)) / (δ / 2) ^ k) + 2))
  refine ⟨n₀, fun n hn G hFree => ?_⟩
  have hl_le : l ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact le_trans (le_max_left _ _) hn.le
  obtain ⟨P, hP_eq, hP_ge, hP_le, hP_unif⟩ := szemeredi_regularity G hε₀_pos hl_le
  let H := G.regularityReduced P ε₀ δ
  have hH_le : H ≤ G := SimpleGraph.regularityReduced_le
  have hP_parts : 4 / (α / 2) ≤ (#P.parts : ℝ) := by
    have h4 : 4 / (α / 2) = 8 / α := by ring
    rw [h4]
    have hl_real : 8 / α ≤ (l : ℝ) := (Nat.le_ceil _).trans (by norm_cast; omega)
    exact hl_real.trans (by exact_mod_cast hP_ge)
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le n₀) hn
  have hA_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]
    exact hn_pos
  have hEdge : (G.edgeSet.ncard : ℝ) - α * (n : ℝ) ^ 2 ≤ (H.edgeSet.ncard : ℝ) := by
    simpa [Fintype.card_fin] using
      regularityReduced_edge_loss G P hP_eq hε₀_pos hP_unif hα hε₀_le_α hδ_pos hδ_le_α hP_parts hA_ne
  refine ⟨H, hH_le, ⟨fun φ => ?_⟩, hEdge⟩
  let eV : Fin k ≃ V := (Fintype.equivFin V).symm
  let F' : SimpleGraph (Fin k) := F.comap eV
  let φ' : F' →g H := φ.comp (SimpleGraph.Iso.comap eV F).toHom
  have hmem : ∀ j : Fin k, ∃ U ∈ P.parts, φ' j ∈ U := fun j =>
    P.exists_mem (Finset.mem_univ (φ' j))
  let U : Fin k → Finset (Fin n) := fun j => (hmem j).choose
  have hU_mem : ∀ j : Fin k, U j ∈ P.parts := fun j => (hmem j).choose_spec.1
  have hU_in : ∀ j : Fin k, φ' j ∈ U j := fun j => (hmem j).choose_spec.2
  have hU_size : ∀ j : Fin k, (2 * (k : ℝ)) / (δ / 2) ^ k < (#(U j) : ℝ) := by
    intro j
    have hM_pos : 0 < M := SzemerediRegularity.bound_pos ε₀ l
    have havg : n / M ≤ #(U j) := by
      have h1 := hP_eq.average_le_card_part (hU_mem j)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact le_trans (Nat.div_le_div_left hP_le (lt_of_lt_of_le (by omega) (hP_ge.trans (by omega)))) h1
    have hn_ge : M * (Nat.ceil ((2 * (k : ℝ)) / (δ / 2) ^ k) + 2) ≤ n :=
      le_trans (le_max_right _ _) hn.le
    have hdiv_ge : Nat.ceil ((2 * (k : ℝ)) / (δ / 2) ^ k) + 2 ≤ n / M :=
      (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hn_ge)
    have hceil_lt : (2 * (k : ℝ)) / (δ / 2) ^ k < (Nat.ceil ((2 * (k : ℝ)) / (δ / 2) ^ k) + 2 : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    exact lt_of_lt_of_le hceil_lt (by exact_mod_cast le_trans hdiv_ge havg)
  have hU_pairs : ∀ i j : Fin k, F'.Adj i j →
      G.IsUniform ε₀ (U i) (U j) ∧ δ ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
    intro i j hFij
    have hHij : H.Adj (φ' i) (φ' j) := φ'.map_adj hFij
    rw [SimpleGraph.regularityReduced_adj] at hHij
    obtain ⟨_, U₁, hU₁, V₁, hV₁, hi₁, hj₁, _, hUnif, hDens⟩ := hHij
    have hUi_eq : U i = U₁ := P.eq_of_mem_parts (hU_mem i) hU₁ (hU_in i) hi₁
    have hUj_eq : U j = V₁ := P.eq_of_mem_parts (hU_mem j) hV₁ (hU_in j) hj₁
    rw [hUi_eq, hUj_eq]
    exact ⟨hUnif, by exact_mod_cast hDens⟩
  obtain ⟨c⟩ := greedy_embed G hk F' hε₀_pos hε₀_half hδ_half hε₀_k U hU_size hU_pairs
  have hcopyF : F.Copy G := c.comp (SimpleGraph.Iso.comap eV F).symm.toCopy
  exact hFree ⟨hcopyF⟩

end OMA.P460508

theorem OMA.solution : type_of% @OMA.S_mo_460508.main := OMA.P460508.solution
