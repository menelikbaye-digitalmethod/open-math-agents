import OMAStatements.S_arxiv_2310_05248

-- Reduction arxiv-2310.05248.R1 of A Hall-type condition for path covers in bipartite graphs
-- Credit: @Corcholog
-- Proves the Lavrov-Vandenbussche conjecture completely for all bipartite graphs with
-- |Lambda(X)| <= 2 (arbitrary m, n) and all bipartite graphs with m <= 3 (arbitrary n),
-- via a general path-extension lemma and explicit 3-vertex / 5-vertex path constructions,
-- and splits the remaining m >= 4, |Lambda(X)| >= 3 cases into deficiency G = 1 (H1,
-- the double-Hall / Hamiltonian-path core) and deficiency G >= 2 (H2).

open scoped Classical

namespace OMA.R_arxiv_2310_05248_R1

private lemma deficiency_ge {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (S : Finset (Fin m)) :
    S.card - (Finset.univ.filter (fun y : Fin n =>
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
        G.Adj (Sum.inl b) (Sum.inr y))).card ≤ OMA.S_arxiv_2310_05248.deficiency G := by
  have hcard : Nat.card {y : Fin n // ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)} =
      (Finset.univ.filter (fun y : Fin n =>
        ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
          G.Adj (Sum.inl b) (Sum.inr y))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcard]
  exact Finset.le_sup (f := fun T : Finset (Fin m) =>
    T.card - Nat.card {y : Fin n // ∃ a ∈ T, ∃ b ∈ T,
      a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)})
    (Finset.mem_univ S)

private lemma deficiency_ge_one {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (hm : 1 ≤ m) :
    1 ≤ OMA.S_arxiv_2310_05248.deficiency G := by
  let x0 : Fin m := ⟨0, by omega⟩
  have h := deficiency_ge G {x0}
  have hempty : (Finset.univ.filter (fun y : Fin n =>
      ∃ a ∈ ({x0} : Finset (Fin m)), ∃ b ∈ ({x0} : Finset (Fin m)),
        a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y))) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨a, rfl, b, rfl, hne, _⟩
    exact hne rfl
  rw [hempty, Finset.card_singleton, Finset.card_empty, Nat.sub_zero] at h
  exact h

private lemma cover_with_paths {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (c : ℕ) (s f : Fin c → Fin m ⊕ Fin n) (ps : ∀ i, G.Path (s i) (f i))
    (hdisj : ∀ i j, i ≠ j → List.Disjoint (ps i).val.support (ps j).val.support)
    (covered : Finset (Fin m))
    (hcov : ∀ x ∈ covered, ∃ i, Sum.inl x ∈ (ps i).val.support)
    (honly : ∀ i (x : Fin m), Sum.inl x ∈ (ps i).val.support → x ∈ covered)
    (hbound : c + (m - covered.card) ≤ OMA.S_arxiv_2310_05248.deficiency G) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  let rem : Finset (Fin m) := Finset.univ \ covered
  have hrem_card : rem.card = m - covered.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let e : Fin rem.card ≃ {x : Fin m // x ∈ rem} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe rem)).symm
  let start : Fin (c + rem.card) → Fin m ⊕ Fin n := fun i =>
    if h : (i : ℕ) < c then s ⟨i, h⟩ else Sum.inl (e ⟨i - c, by omega⟩).val
  let finish : Fin (c + rem.card) → Fin m ⊕ Fin n := fun i =>
    if h : (i : ℕ) < c then f ⟨i, h⟩ else Sum.inl (e ⟨i - c, by omega⟩).val
  let paths : ∀ i : Fin (c + rem.card), G.Path (start i) (finish i) := fun i =>
    if h : (i : ℕ) < c then
      ⟨(ps ⟨i, h⟩).val.copy (by simp [start, h]) (by simp [finish, h]), by
        simpa using (ps ⟨i, h⟩).property⟩
    else
      ⟨(@SimpleGraph.Walk.nil _ G (Sum.inl (e ⟨i - c, by omega⟩).val)).copy
        (by simp [start, h]) (by simp [finish, h]), by simp⟩
  have hsup_lt : ∀ (i : Fin (c + rem.card)) (h : (i : ℕ) < c),
      (paths i).val.support = (ps ⟨i, h⟩).val.support := by
    intro i h; simp [paths, h]
  have hsup_ge : ∀ (i : Fin (c + rem.card)) (h : ¬ (i : ℕ) < c),
      (paths i).val.support = [Sum.inl (e ⟨i - c, by omega⟩).val] := by
    intro i h; simp [paths, h]
  refine ⟨c + rem.card, start, finish, paths, hrem_card ▸ hbound, ?_, ?_⟩
  · intro i j hij
    by_cases hi : (i : ℕ) < c <;> by_cases hj : (j : ℕ) < c
    · rw [hsup_lt i hi, hsup_lt j hj]
      refine hdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val (n := c)) h)))
    · intro v hv1 hv2
      rw [hsup_lt i hi] at hv1
      rw [hsup_ge j hj, List.mem_singleton] at hv2
      subst hv2
      have hmem_cov : (e ⟨j - c, by omega⟩).val ∈ covered := honly ⟨i, hi⟩ _ hv1
      have hnot_cov : (e ⟨j - c, by omega⟩).val ∉ covered :=
        (Finset.mem_sdiff.mp (e ⟨j - c, by omega⟩).property).2
      exact hnot_cov hmem_cov
    · intro v hv1 hv2
      rw [hsup_ge i hi, List.mem_singleton] at hv1
      rw [hsup_lt j hj] at hv2
      subst hv1
      have hmem_cov : (e ⟨i - c, by omega⟩).val ∈ covered := honly ⟨j, hj⟩ _ hv2
      have hnot_cov : (e ⟨i - c, by omega⟩).val ∉ covered :=
        (Finset.mem_sdiff.mp (e ⟨i - c, by omega⟩).property).2
      exact hnot_cov hmem_cov
    · intro v hv1 hv2
      rw [hsup_ge i hi, List.mem_singleton] at hv1
      rw [hsup_ge j hj, List.mem_singleton] at hv2
      subst hv1
      have heq : (e ⟨i - c, by omega⟩).val = (e ⟨j - c, by omega⟩).val := Sum.inl.inj hv2
      have hfin : (⟨i - c, by omega⟩ : Fin rem.card) = ⟨j - c, by omega⟩ :=
        e.injective (Subtype.ext heq)
      have hval : (i : ℕ) - c = (j : ℕ) - c := congrArg Fin.val hfin
      exact hij (Fin.ext (by omega))
  · intro x
    by_cases hx : x ∈ covered
    · rcases hcov x hx with ⟨i, hi⟩
      refine ⟨⟨i, by omega⟩, ?_⟩
      rw [hsup_lt ⟨i, by omega⟩ i.isLt]
      exact hi
    · have hrem : x ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      let j := e.symm ⟨x, hrem⟩
      refine ⟨⟨c + j, by omega⟩, ?_⟩
      rw [hsup_ge ⟨c + j, by omega⟩ (by simp)]
      simp [j]

private lemma cherry_path {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {x₁ x₂ : Fin m} {y : Fin n} (hne : x₁ ≠ x₂)
    (h1 : G.Adj (Sum.inl x₁) (Sum.inr y)) (h2 : G.Adj (Sum.inl x₂) (Sum.inr y)) :
    ∃ p : G.Path (Sum.inl x₁) (Sum.inl x₂),
      p.val.support = [Sum.inl x₁, Sum.inr y, Sum.inl x₂] := by
  let w : G.Walk (Sum.inl x₁) (Sum.inl x₂) :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil)
  have hsup : w.support = [Sum.inl x₁, Sum.inr y, Sum.inl x₂] := rfl
  have hnodup : w.support.Nodup := by
    rw [hsup]
    simp [hne]
  exact ⟨⟨w, SimpleGraph.Walk.IsPath.mk' hnodup⟩, hsup⟩

private lemma p5_path {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {x₁ x₂ x₃ : Fin m} {y₁ y₂ : Fin n}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (hy : y₁ ≠ y₂)
    (ha1 : G.Adj (Sum.inl x₁) (Sum.inr y₁)) (ha2 : G.Adj (Sum.inl x₂) (Sum.inr y₁))
    (ha3 : G.Adj (Sum.inl x₂) (Sum.inr y₂)) (ha4 : G.Adj (Sum.inl x₃) (Sum.inr y₂)) :
    ∃ p : G.Path (Sum.inl x₁) (Sum.inl x₃),
      p.val.support = [Sum.inl x₁, Sum.inr y₁, Sum.inl x₂, Sum.inr y₂, Sum.inl x₃] := by
  let w : G.Walk (Sum.inl x₁) (Sum.inl x₃) :=
    SimpleGraph.Walk.cons ha1
      (SimpleGraph.Walk.cons ha2.symm
        (SimpleGraph.Walk.cons ha3
          (SimpleGraph.Walk.cons ha4.symm SimpleGraph.Walk.nil)))
  have hsup : w.support = [Sum.inl x₁, Sum.inr y₁, Sum.inl x₂, Sum.inr y₂, Sum.inl x₃] := rfl
  have hnodup : w.support.Nodup := by
    rw [hsup]
    simp [h12, h13, h23, hy]
  exact ⟨⟨w, SimpleGraph.Walk.IsPath.mk' hnodup⟩, hsup⟩

private lemma cover_one_cherry {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {x₁ x₂ : Fin m} {y : Fin n} (hne : x₁ ≠ x₂)
    (h1 : G.Adj (Sum.inl x₁) (Sum.inr y)) (h2 : G.Adj (Sum.inl x₂) (Sum.inr y))
    (hbound : m - 1 ≤ OMA.S_arxiv_2310_05248.deficiency G) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  rcases cherry_path G hne h1 h2 with ⟨p, hsup⟩
  have hcard : ({x₁, x₂} : Finset (Fin m)).card = 2 := Finset.card_pair hne
  have hm2 : 2 ≤ m := by
    have := Finset.card_le_univ ({x₁, x₂} : Finset (Fin m))
    simpa [hcard] using this
  refine cover_with_paths G 1 (fun _ => Sum.inl x₁) (fun _ => Sum.inl x₂) (fun _ => p)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) {x₁, x₂} ?_ ?_ (by omega)
  · intro x hx
    refine ⟨0, ?_⟩
    rw [hsup]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · intro _ x hx
    rw [hsup] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hx
    rcases hx with rfl | rfl <;> simp

private lemma cover_two_cherries {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {x₁ x₂ x₃ x₄ : Fin m} {y₁ y₂ : Fin n}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) (hy : y₁ ≠ y₂)
    (ha1 : G.Adj (Sum.inl x₁) (Sum.inr y₁)) (ha2 : G.Adj (Sum.inl x₂) (Sum.inr y₁))
    (ha3 : G.Adj (Sum.inl x₃) (Sum.inr y₂)) (ha4 : G.Adj (Sum.inl x₄) (Sum.inr y₂))
    (hbound : m - 2 ≤ OMA.S_arxiv_2310_05248.deficiency G) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  rcases cherry_path G h12 ha1 ha2 with ⟨p1, hsup1⟩
  rcases cherry_path G h34 ha3 ha4 with ⟨p2, hsup2⟩
  let cov : Finset (Fin m) := {x₁, x₂, x₃, x₄}
  have hcard : cov.card = 4 := by
    simp [cov, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hm4 : 4 ≤ m := by
    have := Finset.card_le_univ cov
    simpa [hcard] using this
  let s : Fin 2 → Fin m ⊕ Fin n := ![Sum.inl x₁, Sum.inl x₃]
  let f : Fin 2 → Fin m ⊕ Fin n := ![Sum.inl x₂, Sum.inl x₄]
  let ps : ∀ i : Fin 2, G.Path (s i) (f i) := fun i =>
    match i with
    | ⟨0, _⟩ => p1
    | ⟨1, _⟩ => p2
  refine cover_with_paths G 2 s f ps ?_ cov ?_ ?_ (by omega)
  · intro i j hij v hv1 hv2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · change v ∈ p1.val.support at hv1
      change v ∈ p2.val.support at hv2
      rw [hsup1] at hv1; rw [hsup2] at hv2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h <;>
        simp [h13, h14, h23, h24, hy] at h
    · change v ∈ p2.val.support at hv1
      change v ∈ p1.val.support at hv2
      rw [hsup2] at hv1; rw [hsup1] at hv2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h <;>
        simp [h13.symm, h14.symm, h23.symm, h24.symm, hy.symm] at h
    · exact hij rfl
  · intro x hx
    simp only [cov, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by change Sum.inl x ∈ p1.val.support; rw [hsup1]; simp⟩
    · exact ⟨0, by change Sum.inl x ∈ p1.val.support; rw [hsup1]; simp⟩
    · exact ⟨1, by change Sum.inl x ∈ p2.val.support; rw [hsup2]; simp⟩
    · exact ⟨1, by change Sum.inl x ∈ p2.val.support; rw [hsup2]; simp⟩
  · intro i x hx
    fin_cases i
    · change Sum.inl x ∈ p1.val.support at hx
      rw [hsup1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hx
      rcases hx with rfl | rfl <;> simp [cov]
    · change Sum.inl x ∈ p2.val.support at hx
      rw [hsup2] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hx
      rcases hx with rfl | rfl <;> simp [cov]

private lemma cover_p5 {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {x₁ x₂ x₃ : Fin m} {y₁ y₂ : Fin n}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (hy : y₁ ≠ y₂)
    (ha1 : G.Adj (Sum.inl x₁) (Sum.inr y₁)) (ha2 : G.Adj (Sum.inl x₂) (Sum.inr y₁))
    (ha3 : G.Adj (Sum.inl x₂) (Sum.inr y₂)) (ha4 : G.Adj (Sum.inl x₃) (Sum.inr y₂))
    (hbound : m - 2 ≤ OMA.S_arxiv_2310_05248.deficiency G) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  rcases p5_path G h12 h13 h23 hy ha1 ha2 ha3 ha4 with ⟨p, hsup⟩
  let cov : Finset (Fin m) := {x₁, x₂, x₃}
  have hcard : cov.card = 3 := by
    simp [cov, Finset.card_insert_of_notMem, h12, h13, h23]
  have hm3 : 3 ≤ m := by
    have := Finset.card_le_univ cov
    simpa [hcard] using this
  refine cover_with_paths G 1 (fun _ => Sum.inl x₁) (fun _ => Sum.inl x₃) (fun _ => p)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) cov ?_ ?_ (by omega)
  · intro x hx
    refine ⟨0, ?_⟩
    rw [hsup]
    simp only [cov, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · intro _ x hx
    rw [hsup] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hx
    rcases hx with rfl | rfl | rfl <;> simp [cov]

private lemma case_two_distinct_lambda {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    {y₁ y₂ : Fin n} (hy : y₁ ≠ y₂)
    (hN1 : 2 ≤ (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))).card)
    (hN2 : 2 ≤ (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂))).card)
    (hunion : 3 ≤ ((Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))) ∪
      (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂)))).card)
    (hbound : m - 2 ≤ OMA.S_arxiv_2310_05248.deficiency G) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  set N1 := Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))
  set N2 := Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂))
  by_cases hinter : (N1 ∩ N2).Nonempty
  · rcases hinter with ⟨x₂, hx₂⟩
    have hx₂1 : x₂ ∈ N1 := (Finset.mem_inter.mp hx₂).1
    have hx₂2 : x₂ ∈ N2 := (Finset.mem_inter.mp hx₂).2
    have h1rem : (N1.erase x₂).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₂1]; omega)
    rcases h1rem with ⟨x₁, hx₁⟩
    have hx₁_ne : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₁).1
    have hx₁1 : x₁ ∈ N1 := (Finset.mem_erase.mp hx₁).2
    by_cases h2out : ((N2.erase x₂).erase x₁).Nonempty
    · rcases h2out with ⟨x₃, hx₃⟩
      have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp hx₃).1
      have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
      have hx₃2 : x₃ ∈ N2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
      exact cover_p5 G hx₁_ne hx₃_ne1.symm hx₃_ne2.symm hy
        (Finset.mem_filter.mp hx₁1).2 (Finset.mem_filter.mp hx₂1).2
        (Finset.mem_filter.mp hx₂2).2 (Finset.mem_filter.mp hx₃2).2 hbound
    · rw [Finset.not_nonempty_iff_eq_empty] at h2out
      have hN2sub : N2 ⊆ {x₁, x₂} := by
        intro z hz
        by_contra hnot
        have hz1 : z ≠ x₁ := fun h => hnot (by simp [h])
        have hz2 : z ≠ x₂ := fun h => hnot (by simp [h])
        have : z ∈ (N2.erase x₂).erase x₁ := Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz2, hz⟩⟩
        rw [h2out] at this
        exact Finset.notMem_empty z this
      have hx₁2 : x₁ ∈ N2 := by
        by_contra hx₁not2
        have hsub : N2 ⊆ {x₂} := by
          intro z hz
          have := hN2sub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact absurd hz hx₁not2
          · rfl
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      have h1out : ((N1.erase x₂).erase x₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hN1sub : N1 ⊆ {x₁, x₂} := by
          intro z hz
          by_contra hnot
          have hz1 : z ≠ x₁ := fun h => hnot (by simp [h])
          have hz2 : z ≠ x₂ := fun h => hnot (by simp [h])
          have : z ∈ (N1.erase x₂).erase x₁ := Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz2, hz⟩⟩
          rw [hempty] at this
          exact Finset.notMem_empty z this
        have husub : N1 ∪ N2 ⊆ {x₁, x₂} := Finset.union_subset hN1sub hN2sub
        have := (Finset.card_le_card husub).trans (Finset.card_le_two)
        omega
      rcases h1out with ⟨x₁', hx₁'⟩
      have hx₁'_ne1 : x₁' ≠ x₁ := (Finset.mem_erase.mp hx₁').1
      have hx₁'_ne2 : x₁' ≠ x₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁').2).1
      have hx₁'1 : x₁' ∈ N1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁').2).2
      exact cover_p5 G hx₁'_ne2 hx₁'_ne1 hx₁_ne.symm hy
        (Finset.mem_filter.mp hx₁'1).2 (Finset.mem_filter.mp hx₂1).2
        (Finset.mem_filter.mp hx₂2).2 (Finset.mem_filter.mp hx₁2).2 hbound
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint N1 N2 := Finset.disjoint_iff_inter_eq_empty.mpr hinter
    rcases Finset.one_lt_card.mp (by omega : 1 < N1.card) with ⟨x₁, hx₁, x₂, hx₂, h12⟩
    rcases Finset.one_lt_card.mp (by omega : 1 < N2.card) with ⟨x₃, hx₃, x₄, hx₄, h34⟩
    have h13 : x₁ ≠ x₃ := fun h => Finset.disjoint_left.mp hdisj hx₁ (h ▸ hx₃)
    have h14 : x₁ ≠ x₄ := fun h => Finset.disjoint_left.mp hdisj hx₁ (h ▸ hx₄)
    have h23 : x₂ ≠ x₃ := fun h => Finset.disjoint_left.mp hdisj hx₂ (h ▸ hx₃)
    have h24 : x₂ ≠ x₄ := fun h => Finset.disjoint_left.mp hdisj hx₂ (h ▸ hx₄)
    exact cover_two_cherries G h12 h13 h14 h23 h24 h34 hy
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      (Finset.mem_filter.mp hx₃).2 (Finset.mem_filter.mp hx₄).2 hbound

private lemma case_lambda_le_two {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (hlam : (Finset.univ.filter (fun y : Fin n =>
      ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
        G.Adj (Sum.inl b) (Sum.inr y))).card ≤ 2) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  set L := Finset.univ.filter (fun y : Fin n =>
    ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y))
  have hdef_univ : m - L.card ≤ OMA.S_arxiv_2310_05248.deficiency G := by
    have h := deficiency_ge G Finset.univ
    have hL : (Finset.univ.filter (fun y : Fin n =>
        ∃ a ∈ (Finset.univ : Finset (Fin m)), ∃ b ∈ (Finset.univ : Finset (Fin m)),
          a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y))) = L := by
      ext y; simp [L]
    rw [hL, Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_cases h0 : L.card = 0
  · refine cover_with_paths G 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
      (fun i => i.elim0) ∅ (by simp) (fun i => i.elim0) (by simp; omega)
  · by_cases h1 : L.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
      have hymem : y ∈ L := by rw [hy]; simp
      rcases (Finset.mem_filter.mp hymem).2 with ⟨x₁, x₂, hne, ha1, ha2⟩
      exact cover_one_cherry G hne ha1 ha2 (by omega)
    · have h2 : L.card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨y₁, y₂, hyne, hLeq⟩
      have hm1 : y₁ ∈ L := by rw [hLeq]; simp
      have hm2 : y₂ ∈ L := by rw [hLeq]; simp
      rcases (Finset.mem_filter.mp hm1).2 with ⟨a₁, b₁, hab1, ha1, hb1⟩
      rcases (Finset.mem_filter.mp hm2).2 with ⟨a₂, b₂, hab2, ha2, hb2⟩
      let N1 := Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))
      let N2 := Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂))
      have hN1 : 2 ≤ N1.card := by
        have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆ N1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [N1, ha1, hb1]
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hab1] at this
      have hN2 : 2 ≤ N2.card := by
        have hsub : ({a₂, b₂} : Finset (Fin m)) ⊆ N2 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [N2, ha2, hb2]
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hab2] at this
      by_cases hu : 3 ≤ (N1 ∪ N2).card
      · exact case_two_distinct_lambda G hyne hN1 hN2 hu (by omega)
      · have hu2 : (N1 ∪ N2).card = 2 := by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := N1) (s₂ := N2))
          omega
        have hN1eq : N1 = {a₁, b₁} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆ N1 ∪ N2 := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact Finset.mem_union_left _ (by simp [N1, ha1, hb1])
            have heq : {a₁, b₁} = N1 ∪ N2 :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hu2, Finset.card_pair hab1])
            rw [heq]; exact Finset.mem_union_left _ hz
          · rw [Finset.card_pair hab1]; exact hN1
        have hN2eq : N2 = {a₁, b₁} := by
          have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆ N1 ∪ N2 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact Finset.mem_union_left _ (by simp [N1, ha1, hb1])
          have heq : {a₁, b₁} = N1 ∪ N2 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hu2, Finset.card_pair hab1])
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; rw [heq]; exact Finset.mem_union_right _ hz
          · rw [Finset.card_pair hab1]; exact hN2
        have hdef_m1 : m - 1 ≤ OMA.S_arxiv_2310_05248.deficiency G := by
          let S : Finset (Fin m) := Finset.univ.erase a₁
          have h := deficiency_ge G S
          have hSempty : (Finset.univ.filter (fun y : Fin n =>
              ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
                G.Adj (Sum.inl b) (Sum.inr y))) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨a, haS, b, hbS, hab, hay, hby⟩
            have hyL : y ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, hay, hby⟩
            rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hyL
            have ha_ne : a ≠ a₁ := (Finset.mem_erase.mp haS).1
            have hb_ne : b ≠ a₁ := (Finset.mem_erase.mp hbS).1
            rcases hyL with rfl | rfl
            · have ha' : a ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩
              have hb' : b ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
              rw [hN1eq, Finset.mem_insert, Finset.mem_singleton] at ha' hb'
              rcases ha' with rfl | rfl
              · exact ha_ne rfl
              · rcases hb' with rfl | rfl
                · exact hb_ne rfl
                · exact hab rfl
            · have ha' : a ∈ N2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩
              have hb' : b ∈ N2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
              rw [hN2eq, Finset.mem_insert, Finset.mem_singleton] at ha' hb'
              rcases ha' with rfl | rfl
              · exact ha_ne rfl
              · rcases hb' with rfl | rfl
                · exact hb_ne rfl
                · exact hab rfl
          rw [hSempty, Finset.card_empty, Nat.sub_zero, Finset.card_erase_of_mem (Finset.mem_univ a₁),
            Finset.card_univ, Fintype.card_fin] at h
          exact h
        exact cover_one_cherry G hab1 ha1 hb1 hdef_m1

private lemma case_m_le_three {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (hm : m ≤ 3) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  set L := Finset.univ.filter (fun y : Fin n =>
    ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y))
  by_cases hL : L.card ≤ 2
  · exact case_lambda_le_two G hL
  · have hLpos : L.Nonempty := Finset.card_pos.mp (by omega)
    rcases hLpos with ⟨y₁, hy₁⟩
    rcases (Finset.mem_filter.mp hy₁).2 with ⟨a₁, b₁, hab1, ha1, hb1⟩
    by_cases hm2 : m ≤ 2
    · exact cover_one_cherry G hab1 ha1 hb1 (by
        have := deficiency_ge_one G (by
          have h := Finset.card_le_univ ({a₁, b₁} : Finset (Fin m))
          rw [Finset.card_pair hab1, Fintype.card_fin] at h
          omega)
        omega)
    · have hm3 : m = 3 := by omega
      have hdef1 : 1 ≤ OMA.S_arxiv_2310_05248.deficiency G := deficiency_ge_one G (by omega)
      by_cases hdiff : ∃ y₂ ∈ L, y₂ ≠ y₁ ∧
          3 ≤ ((Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))) ∪
               (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂)))).card
      · rcases hdiff with ⟨y₂, hy₂, hyne, hu⟩
        rcases (Finset.mem_filter.mp hy₂).2 with ⟨a₂, b₂, hab2, ha2, hb2⟩
        have hN1 : 2 ≤ (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))).card := by
          have hsub : ({a₁, b₁} : Finset (Fin m)) ⊆
              Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁)) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [ha1, hb1]
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hab1] at this
        have hN2 : 2 ≤ (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂))).card := by
          have hsub : ({a₂, b₂} : Finset (Fin m)) ⊆
              Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂)) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [ha2, hb2]
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hab2] at this
        exact case_two_distinct_lambda G hyne.symm hN1 hN2 hu (by omega)
      · have hdef2 : 2 ≤ OMA.S_arxiv_2310_05248.deficiency G := by
          let S : Finset (Fin m) := Finset.univ.erase a₁
          have h := deficiency_ge G S
          have hSempty : (Finset.univ.filter (fun y : Fin n =>
              ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
                G.Adj (Sum.inl b) (Sum.inr y))) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨a, haS, b, hbS, hab, hay, hby⟩
            have hyL : y ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, hay, hby⟩
            have ha_ne : a ≠ a₁ := (Finset.mem_erase.mp haS).1
            have hb_ne : b ≠ a₁ := (Finset.mem_erase.mp hbS).1
            have h3 : ({a₁, a, b} : Finset (Fin m)).card = 3 := by
              simp [Finset.card_insert_of_notMem, ha_ne.symm, hb_ne.symm, hab]
            by_cases hyy : y = y₁
            · subst hyy
              have hother : ∃ y₂ ∈ L, y₂ ≠ y := by
                have hne : (L.erase y).Nonempty :=
                  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy₁]; omega)
                rcases hne with ⟨y₂, hy₂⟩
                exact ⟨y₂, (Finset.mem_erase.mp hy₂).2, (Finset.mem_erase.mp hy₂).1⟩
              rcases hother with ⟨y₂, hy₂, hyne⟩
              have hsub : ({a₁, a, b} : Finset (Fin m)) ⊆
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y))) ∪
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂))) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;>
                  exact Finset.mem_union_left _ (by simp [ha1, hay, hby])
              have hcard3 : 3 ≤ ((Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y))) ∪
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₂)))).card := by
                rw [← h3]; exact Finset.card_le_card hsub
              exact hdiff ⟨y₂, hy₂, hyne, hcard3⟩
            · have hsub : ({a₁, a, b} : Finset (Fin m)) ⊆
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))) ∪
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y))) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_union_left _ (by simp [ha1])
                · exact Finset.mem_union_right _ (by simp [hay])
                · exact Finset.mem_union_right _ (by simp [hby])
              have hcard3 : 3 ≤ ((Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y₁))) ∪
                  (Finset.univ.filter (fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y)))).card := by
                rw [← h3]; exact Finset.card_le_card hsub
              exact hdiff ⟨y, hyL, hyy, hcard3⟩
          rw [hSempty, Finset.card_empty, Nat.sub_zero, Finset.card_erase_of_mem (Finset.mem_univ a₁),
            Finset.card_univ, Fintype.card_fin] at h
          omega
        exact cover_one_cherry G hab1 ha1 hb1 (by omega)

def H1 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    4 ≤ m →
    3 ≤ (Finset.univ.filter (fun y : Fin n =>
      ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
        G.Adj (Sum.inl b) (Sum.inr y))).card →
    OMA.S_arxiv_2310_05248.deficiency G = 1 →
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    4 ≤ m →
    3 ≤ (Finset.univ.filter (fun y : Fin n =>
      ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
        G.Adj (Sum.inl b) (Sum.inr y))).card →
    2 ≤ OMA.S_arxiv_2310_05248.deficiency G →
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_05248.main := by
  intro h1 h2 m n G hleft hright
  by_cases hm : m ≤ 3
  · exact case_m_le_three G hm
  · by_cases hL : (Finset.univ.filter (fun y : Fin n =>
        ∃ a b : Fin m, a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧
          G.Adj (Sum.inl b) (Sum.inr y))).card ≤ 2
    · exact case_lambda_le_two G hL
    · have hdef1 : 1 ≤ OMA.S_arxiv_2310_05248.deficiency G := deficiency_ge_one G (by omega)
      by_cases hd1 : OMA.S_arxiv_2310_05248.deficiency G = 1
      · exact h1 m n G (by omega) (by omega) hd1 hleft hright
      · exact h2 m n G (by omega) (by omega) (by omega) hleft hright

end OMA.R_arxiv_2310_05248_R1
