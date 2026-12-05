import OMAStatements.S_arxiv_2302_11668

-- Reduction arxiv-2302.11668.R1 of Graphs with minimum fractional domatic number
-- Credit: @auto-network
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is Theorem 2 of Chuet, Demaret, La and Pirot, Fractional domatic number and minimum degree,
-- arXiv 2508.19617 (2025): outside an explicit family B of eight graphs, each on at most 7 vertices,
-- every connected graph of minimum degree at least 2 has fractional domatic number at least 5/2.
-- H2 is a finite check (numerically: of the 583 connected graphs of minimum degree at least 2 on at
-- most 7 vertices, the 4-cycle has value 2, seven have value 7/3 and all others at least 5/2).
-- Proved here: degree at most 1 forces fdn at most 2; a 4-cycle component forces fdn at most 2;
-- packings of the components glue (product construction) into a packing of the whole graph.

namespace OMA.R_arxiv_2302_11668_R1
open OMA.S_arxiv_2302_11668

section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma fdn_set_nonempty (G : SimpleGraph V) :
    ({t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S}).Nonempty :=
  ⟨0, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun v => by simp, by simp⟩

/-- If every dominating set meets `N` in at least `k ≥ 1` vertices, then `fdn G ≤ |N| / k`. -/
lemma fdn_le_of_meet (G : SimpleGraph V) (N : Finset V) (k : ℕ) (hk : 0 < k)
    (hN : ∀ S, IsDominating G S → k ≤ (S ∩ N).card) : fdn G ≤ (N.card : ℝ) / k := by
  apply csSup_le (fdn_set_nonempty G)
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkpos]
  have key : ∀ S : Finset V, w S * k ≤ ∑ x ∈ N, (if x ∈ S then w S else 0) := by
    intro S
    by_cases hS : IsDominating G S
    · have h1 : ∑ x ∈ N, (if x ∈ S then w S else 0) = ((S ∩ N).card : ℝ) * w S := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [h1, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN S hS) (hw0 S)
    · rw [hwd S hS, zero_mul]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  calc (∑ S, w S) * k = ∑ S, w S * k := Finset.sum_mul _ _ _
    _ ≤ ∑ S, ∑ x ∈ N, (if x ∈ S then w S else 0) := Finset.sum_le_sum fun S _ => key S
    _ = ∑ x ∈ N, ∑ S, (if x ∈ S then w S else 0) := Finset.sum_comm
    _ ≤ ∑ x ∈ N, (1 : ℝ) := Finset.sum_le_sum fun x _ => hcov x
    _ = N.card := by simp

/-- Scaling a packing on `C` down to an exact total. -/
lemma scale_packing (G : SimpleGraph V) (C : Finset V) (w : Finset V → ℝ)
    (hw0 : ∀ S, 0 ≤ w S)
    (hws : ∀ S, w S ≠ 0 → S ⊆ C ∧ ∀ v ∈ C, v ∈ S ∨ ∃ u ∈ S, G.Adj u v)
    (hcov : ∀ v ∈ C, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1)
    (s : ℝ) (hs : 0 < s) (hst : s ≤ ∑ S, w S) :
    ∃ w' : Finset V → ℝ, (∀ S, 0 ≤ w' S) ∧
      (∀ S, w' S ≠ 0 → S ⊆ C ∧ ∀ v ∈ C, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧
      (∀ v ∈ C, ∑ S : Finset V, (if v ∈ S then w' S else 0) ≤ 1) ∧ ∑ S, w' S = s := by
  set t := ∑ S, w S with ht
  have htpos : 0 < t := lt_of_lt_of_le hs hst
  have hc0 : 0 ≤ s / t := div_nonneg hs.le htpos.le
  have hc1 : s / t ≤ 1 := (div_le_one htpos).2 hst
  refine ⟨fun S => s / t * w S, fun S => mul_nonneg hc0 (hw0 S), ?_, ?_, ?_⟩
  · intro S hS
    exact hws S (fun h => hS (by simp [h]))
  · intro v hv
    have : ∑ S : Finset V, (if v ∈ S then s / t * w S else 0) =
        s / t * ∑ S : Finset V, (if v ∈ S then w S else 0) := by
      rw [Finset.mul_sum]; congr 1; ext S; split_ifs <;> simp
    rw [this]
    have hc := hcov v hv
    have hnn : 0 ≤ ∑ S : Finset V, (if v ∈ S then w S else 0) :=
      Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw0 S]
    nlinarith
  · rw [← Finset.mul_sum, ← ht]; field_simp

/-- Gluing packings of exact total `s` on two disjoint vertex sets. -/
lemma glue_packing (G : SimpleGraph V) (C₁ C₂ : Finset V) (hd : Disjoint C₁ C₂)
    (s : ℝ) (hs : 0 < s) (w₁ w₂ : Finset V → ℝ)
    (h₁0 : ∀ S, 0 ≤ w₁ S)
    (h₁s : ∀ S, w₁ S ≠ 0 → S ⊆ C₁ ∧ ∀ v ∈ C₁, v ∈ S ∨ ∃ u ∈ S, G.Adj u v)
    (h₁c : ∀ v ∈ C₁, ∑ S : Finset V, (if v ∈ S then w₁ S else 0) ≤ 1) (h₁t : ∑ S, w₁ S = s)
    (h₂0 : ∀ S, 0 ≤ w₂ S)
    (h₂s : ∀ S, w₂ S ≠ 0 → S ⊆ C₂ ∧ ∀ v ∈ C₂, v ∈ S ∨ ∃ u ∈ S, G.Adj u v)
    (h₂c : ∀ v ∈ C₂, ∑ S : Finset V, (if v ∈ S then w₂ S else 0) ≤ 1) (h₂t : ∑ S, w₂ S = s) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, w S ≠ 0 → S ⊆ C₁ ∪ C₂ ∧ ∀ v ∈ C₁ ∪ C₂, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧
      (∀ v ∈ C₁ ∪ C₂, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ ∑ S, w S = s := by
  let w : Finset V → ℝ := fun S =>
    ∑ A : Finset V, ∑ B : Finset V, if A ∪ B = S then w₁ A * w₂ B / s else 0
  -- sums over S of a function of S, weighted by w, collapse to sums over A, B
  have collapse : ∀ f : Finset V → ℝ, ∑ S, f S * w S =
      ∑ A : Finset V, ∑ B : Finset V, f (A ∪ B) * (w₁ A * w₂ B / s) := by
    intro f
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro B _
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro S
    exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
      split_ifs
      · exact div_nonneg (mul_nonneg (h₁0 A) (h₂0 B)) hs.le
      · exact le_rfl
  · intro S hS
    obtain ⟨A, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    by_cases hAB : A ∪ B = S
    · rw [if_pos hAB] at hB
      have hA0 : w₁ A ≠ 0 := fun h => hB (by simp [h])
      have hB0 : w₂ B ≠ 0 := fun h => hB (by simp [h])
      obtain ⟨hAC, hAd⟩ := h₁s A hA0
      obtain ⟨hBC, hBd⟩ := h₂s B hB0
      subst hAB
      refine ⟨Finset.union_subset_union hAC hBC, ?_⟩
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases hAd v hv with h | ⟨u, hu, h⟩
        · exact Or.inl (Finset.mem_union_left _ h)
        · exact Or.inr ⟨u, Finset.mem_union_left _ hu, h⟩
      · rcases hBd v hv with h | ⟨u, hu, h⟩
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, h⟩
    · rw [if_neg hAB] at hB; exact absurd rfl hB
  · intro v hv
    have e : ∑ S : Finset V, (if v ∈ S then w S else 0) =
        ∑ S, (if v ∈ S then (1 : ℝ) else 0) * w S := by
      congr 1; ext S; split_ifs <;> simp
    rw [e, collapse]
    rcases Finset.mem_union.1 hv with hv | hv
    · have hv2 : ∀ B, w₂ B ≠ 0 → v ∉ B := fun B hB hvB =>
        Finset.disjoint_left.1 hd hv ((h₂s B hB).1 hvB)
      calc _ = ∑ A : Finset V, ∑ B : Finset V,
            (if v ∈ A then w₁ A else 0) * w₂ B / s := by
            apply Finset.sum_congr rfl; intro A _; apply Finset.sum_congr rfl; intro B _
            by_cases hB : w₂ B = 0
            · simp [hB]
            · have := hv2 B hB
              by_cases hvA : v ∈ A <;> simp [hvA, this]
        _ = (∑ A : Finset V, (if v ∈ A then w₁ A else 0)) * (∑ B, w₂ B) / s := by
            rw [Finset.sum_mul, Finset.sum_div]
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.mul_sum, Finset.sum_div]
        _ ≤ 1 := by rw [h₂t, mul_div_assoc, div_self hs.ne', mul_one]; exact h₁c v hv
    · have hv1 : ∀ A, w₁ A ≠ 0 → v ∉ A := fun A hA hvA =>
        Finset.disjoint_left.1 hd ((h₁s A hA).1 hvA) hv
      calc _ = ∑ A : Finset V, ∑ B : Finset V,
            w₁ A * (if v ∈ B then w₂ B else 0) / s := by
            apply Finset.sum_congr rfl; intro A _; apply Finset.sum_congr rfl; intro B _
            by_cases hA : w₁ A = 0
            · simp [hA]
            · have := hv1 A hA
              by_cases hvB : v ∈ B <;> simp [hvB, this]
        _ = (∑ A, w₁ A) * (∑ B : Finset V, (if v ∈ B then w₂ B else 0)) / s := by
            rw [Finset.sum_mul, Finset.sum_div]
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.mul_sum, Finset.sum_div]
        _ ≤ 1 := by
            rw [h₁t, mul_comm, mul_div_assoc, div_self hs.ne', mul_one]; exact h₂c v hv
  · have e : ∑ S, w S = ∑ S, (1 : ℝ) * w S := by simp
    rw [e, collapse]
    calc _ = (∑ A, w₁ A) * (∑ B, w₂ B) / s := by
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro B _; ring
      _ = s := by rw [h₁t, h₂t]; field_simp


lemma sum_subtype_transfer (p : V → Prop) [DecidablePred p] (f : Finset {x // p x} → ℝ) :
    ∑ S : Finset V, (if ∀ x ∈ S, p x then f (S.subtype p) else 0) = ∑ S', f S' := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun S => S.subtype p) (fun S' => S'.map (Function.Embedding.subtype p))
  · intro S _; exact Finset.mem_univ _
  · intro S' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    rintro x ⟨y, -, rfl⟩; exact y.2
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.subtype_map_of_mem hS
  · intro S' _
    ext x; simp [Finset.mem_subtype, x.2]
  · intro S _; rfl

lemma degree_le_one_fdn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : G.degree v ≤ 1) :
    fdn G ≤ 2 := by
  have h := fdn_le_of_meet G (insert v (G.neighborFinset v)) 1 one_pos ?_
  · refine h.trans ?_
    have : ((insert v (G.neighborFinset v)).card : ℝ) ≤ 2 := by
      have := Finset.card_insert_le v (G.neighborFinset v)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      exact_mod_cast (by omega : (insert v (G.neighborFinset v)).card ≤ 2)
    simpa using this
  · intro S hS
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    rcases hS v with h | ⟨u, hu, huv⟩
    · exact ⟨v, Finset.mem_inter.2 ⟨h, Finset.mem_insert_self _ _⟩⟩
    · exact ⟨u, Finset.mem_inter.2 ⟨hu, Finset.mem_insert_of_mem
        ((G.mem_neighborFinset v u).2 huv.symm)⟩⟩


lemma c4_component_fdn (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [DecidablePred (fun v => G.connectedComponentMk v = c)]
    (hcard : (Finset.univ.filter (fun v => G.connectedComponentMk v = c)).card = 4)
    (hdeg : ∀ v, G.connectedComponentMk v = c → G.degree v = 2) : fdn G ≤ 2 := by
  set N := Finset.univ.filter (fun v => G.connectedComponentMk v = c) with hN
  have h := fdn_le_of_meet G N 2 two_pos ?_
  · rw [hcard] at h; norm_num at h; exact h
  · intro S hS
    by_contra hlt
    push Not at hlt
    have hsub : N ⊆ (S ∩ N).biUnion (fun u => insert u (G.neighborFinset u)) := by
      intro x hx
      have hxc : G.connectedComponentMk x = c := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_biUnion]
      rcases hS x with h | ⟨u, hu, hux⟩
      · exact ⟨x, Finset.mem_inter.2 ⟨h, hx⟩, Finset.mem_insert_self _ _⟩
      · refine ⟨u, Finset.mem_inter.2 ⟨hu, ?_⟩, Finset.mem_insert_of_mem
          ((G.mem_neighborFinset u x).2 hux)⟩
        rw [hN, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          hux).trans hxc⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ u ∈ S ∩ N, (insert u (G.neighborFinset u)).card ≤ ∑ u ∈ S ∩ N, 3 := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' := (Finset.mem_filter.1 (Finset.mem_inter.1 hu).2).2
      have := Finset.card_insert_le u (G.neighborFinset u)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u hu'] at this
      exact this
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega

/-- A packing of the induced graph on `{x // p x}` gives a packing on the vertex set `{v | p v}`
of `G`, of any smaller positive total. -/
lemma induce_packing (G : SimpleGraph V) (p : V → Prop) [DecidablePred p]
    (T : ℝ) (hT : T ≤ fdn (G.comap (Function.Embedding.subtype p)))
    (s : ℝ) (hs : 0 < s) (hsT : s < T) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, w S ≠ 0 → S ⊆ Finset.univ.filter p ∧
        ∀ v ∈ Finset.univ.filter p, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧
      (∀ v ∈ Finset.univ.filter p, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧
      ∑ S, w S = s := by
  set G' := G.comap (Function.Embedding.subtype p)
  obtain ⟨t, ⟨w', hw'0, hw'd, hw'c, rfl⟩, hst⟩ :=
    exists_lt_of_lt_csSup (fdn_set_nonempty G') (lt_of_lt_of_le hsT hT)
  let w : Finset V → ℝ := fun S => if ∀ x ∈ S, p x then w' (S.subtype p) else 0
  apply scale_packing G _ w _ _ _ s hs _
  · intro S; dsimp only [w]; split_ifs
    · exact hw'0 _
    · exact le_rfl
  · intro S hS
    dsimp only [w] at hS
    split_ifs at hS with hp
    swap
    · exact absurd rfl hS
    have hdom : IsDominating G' (S.subtype p) := by
      by_contra hnd; exact hS (hw'd _ hnd)
    refine ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hp x hx⟩, ?_⟩
    intro v hv
    have hpv : p v := (Finset.mem_filter.1 hv).2
    rcases hdom ⟨v, hpv⟩ with h | ⟨u, hu, huv⟩
    · exact Or.inl (Finset.mem_subtype.1 h)
    · exact Or.inr ⟨u.1, Finset.mem_subtype.1 hu, huv⟩
  · intro v hv
    have hpv : p v := (Finset.mem_filter.1 hv).2
    have e : ∑ S : Finset V, (if v ∈ S then w S else 0) =
        ∑ S : Finset V, (if ∀ x ∈ S, p x then
          (if (⟨v, hpv⟩ : {x // p x}) ∈ S.subtype p then w' (S.subtype p) else 0) else 0) := by
      apply Finset.sum_congr rfl; intro S _
      dsimp only [w]
      by_cases hp : ∀ x ∈ S, p x <;> by_cases hvS : v ∈ S <;> simp [hp, hvS, Finset.mem_subtype]
    rw [e, sum_subtype_transfer p (fun S' => if (⟨v, hpv⟩ : {x // p x}) ∈ S' then w' S' else 0)]
    exact hw'c _
  · rw [show ∑ S, w S = ∑ S', w' S' from sum_subtype_transfer p w']
    exact hst.le


end

/-- Theorem 2 of Chuet–Demaret–La–Pirot (arXiv 2508.19617), in the form used here: a connected
graph of minimum degree at least 2 with fractional domatic number below 5/2 is one of the eight
graphs of their family B, all of which have at most 7 vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → fdn G < 5 / 2 → Fintype.card V ≤ 7

/-- The finite check: every connected graph of minimum degree at least 2 on at most 7 vertices,
other than the 4-cycle (the only 2-regular graph on 4 vertices), has fractional domatic number at
least 7/3. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → Fintype.card V ≤ 7 →
      ¬ (Fintype.card V = 4 ∧ ∀ v, G.degree v = 2) → 7 / 3 ≤ fdn G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2302_11668.main := by
  intro h1 h2 V _ _ G hG
  classical
  -- every vertex has degree at least 2
  have hdeg : ∀ v, 2 ≤ G.degree v := by
    intro v; by_contra h; push Not at h
    have := degree_le_one_fdn G v (by omega); linarith
  -- every component has fdn ≥ 7/3, as a packing statement on its vertex set
  have hcomp : ∀ c : G.ConnectedComponent, ∀ s : ℝ, 0 < s → s < 7 / 3 →
      ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
        (∀ S, w S ≠ 0 → S ⊆ Finset.univ.filter (fun v => G.connectedComponentMk v = c) ∧
          ∀ v ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = c),
            v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧
        (∀ v ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = c),
          ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ ∑ S, w S = s := by
    intro c s hs hs7
    set p : V → Prop := fun v => G.connectedComponentMk v = c
    set G' := G.comap (Function.Embedding.subtype p)
    have hconn : G'.Connected := (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp c).1
    have hdeg' : ∀ v : {x // p x}, G'.degree v = G.degree v.1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun u _ => u.1)
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hpu : p u := (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hu).symm.trans v.2
        refine ⟨⟨u, hpu⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hu
    have hnotC4 : ¬ (Fintype.card {x // p x} = 4 ∧ ∀ v, G'.degree v = 2) := by
      rintro ⟨h4, h2r⟩
      have := c4_component_fdn G c (by rw [← h4, Fintype.card_subtype])
        (fun v hv => by rw [← h2r ⟨v, hv⟩, hdeg'])
      linarith
    have hfdn : 7 / 3 ≤ fdn G' := by
      by_cases hlt : fdn G' < 5 / 2
      · exact h2 _ G' hconn (fun v => by rw [hdeg']; exact hdeg v.1)
          (h1 _ G' hconn (fun v => by rw [hdeg']; exact hdeg v.1) hlt) hnotC4
      · push Not at hlt; linarith
    exact induce_packing G p _ hfdn s hs hs7
  -- glue over any nonempty family of components
  have hglue : ∀ F : Finset G.ConnectedComponent, F.Nonempty → ∀ s : ℝ, 0 < s → s < 7 / 3 →
      ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
        (∀ S, w S ≠ 0 → S ⊆ F.biUnion (fun c => Finset.univ.filter
            (fun v => G.connectedComponentMk v = c)) ∧
          ∀ v ∈ F.biUnion (fun c => Finset.univ.filter (fun v => G.connectedComponentMk v = c)),
            v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧
        (∀ v ∈ F.biUnion (fun c => Finset.univ.filter (fun v => G.connectedComponentMk v = c)),
          ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ ∑ S, w S = s := by
    intro F hF
    induction hF using Finset.Nonempty.cons_induction with
    | singleton c => intro s hs hs7; simpa using hcomp c s hs hs7
    | cons c F hc hF ih =>
      intro s hs hs7
      obtain ⟨w₁, a1, b1, c1, d1⟩ := hcomp c s hs hs7
      obtain ⟨w₂, a2, b2, c2, d2⟩ := ih s hs hs7
      have hd : Disjoint (Finset.univ.filter (fun v => G.connectedComponentMk v = c))
          (F.biUnion (fun c => Finset.univ.filter (fun v => G.connectedComponentMk v = c))) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.1 hv'
        have e1 := (Finset.mem_filter.1 hv).2
        have e2 := (Finset.mem_filter.1 hvc').2
        exact hc (e1 ▸ e2 ▸ hc')
      rw [Finset.cons_eq_insert, Finset.biUnion_insert]
      exact glue_packing G _ _ hd s hs w₁ w₂ a1 b1 c1 d1 a2 b2 c2 d2
  -- the vertex set is nonempty
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have hnb : ¬ BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
        (∀ S, ¬ IsDominating G S → w S = 0) ∧
        (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
      rintro ⟨M, hM⟩
      have hmem := hM ⟨fun _ => max M 0 + 1, fun _ => by positivity,
        fun S hS => absurd (fun v => (IsEmpty.false v).elim) hS,
        fun v => (IsEmpty.false v).elim, rfl⟩
      have hcard : Fintype.card (Finset V) = 1 := by
        rw [Fintype.card_finset, Fintype.card_eq_zero]; rfl
      simp only [Finset.sum_const, Finset.card_univ, hcard, one_smul] at hmem
      linarith [le_max_left M 0]
    have h0 : fdn G = 0 := Real.sSup_of_not_bddAbove hnb
    linarith
  have huniv : (Finset.univ : Finset G.ConnectedComponent).biUnion
      (fun c => Finset.univ.filter (fun v => G.connectedComponentMk v = c)) = Finset.univ := by
    ext v; simp
  have hbdd : BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
    by_contra hnb
    have h0 : fdn G = 0 := Real.sSup_of_not_bddAbove hnb
    linarith
  have hall : ∀ s : ℝ, 0 < s → s < 7 / 3 → s ≤ fdn G := by
    intro s hs hs7
    obtain ⟨w, a, b, c, d⟩ := hglue Finset.univ Finset.univ_nonempty s hs hs7
    rw [huniv] at b c
    apply le_csSup hbdd
    refine ⟨w, a, fun S hS => ?_, fun v => c v (Finset.mem_univ v), d.symm⟩
    by_contra hw
    exact hS fun v => (b S hw).2 v (Finset.mem_univ v)
  by_contra hlt
  push Not at hlt
  have := hall ((fdn G + 7 / 3) / 2) (by linarith) (by linarith)
  linarith

end OMA.R_arxiv_2302_11668_R1
