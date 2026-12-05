import OMAStatements.S_mo_292165

namespace OMA.S_mo_292165

open Finset Relation

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

lemma path_mem (p : List V) (h : Path A p) : p ∈ pathTable A := by
  obtain ⟨hne, hnd, hc⟩ := h
  simp only [pathTable, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨⟨p.length, ⟨?_, hnd.length_le_card⟩, p.get, List.ofFn_get p⟩, hne, hnd, hc⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

lemma table_path {p : List V} (h : p ∈ pathTable A) : Path A p :=
  (Finset.mem_filter.1 h).2

lemma pairwise_of_chain {p : List V} (h : p.IsChain A) : p.Pairwise (TransGen A) :=
  (h.imp fun _ _ hab => TransGen.single hab).pairwise

lemma rel_of_pairwise {R : V → V → Prop} :
    ∀ {p : List V}, p.Pairwise R → ∀ {x y}, x ∈ p → y ∈ p → x ≠ y → R x y ∨ R y x
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, hxy => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hxy
    · exact Or.inl (h.1 _ hy')
    · exact Or.inr (h.1 _ hx')
    · exact rel_of_pairwise h.2 hx' hy' hxy

lemma path_of_transGen (hac : ∀ x, ¬ TransGen A x x) {x y : V} (hxy : TransGen A x y) :
    ∃ p, Path A p ∧ x ∈ p ∧ y ∈ p := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hxy.to_reflTransGen
  refine ⟨x :: l, ⟨List.cons_ne_nil _ _, ?_, hl⟩, List.mem_cons_self, hlast ▸ List.getLast_mem _⟩
  exact (pairwise_of_chain hl).imp fun {a b} hab => by
    rintro rfl
    exact hac _ hab

lemma mem_pathPairs {p : List V} {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hxy : x ≠ y) :
    ({x, y} : Finset V) ∈ pathPairs p := by
  rw [pathPairs, Finset.mem_powersetCard]
  refine ⟨fun z hz => ?_, Finset.card_pair hxy⟩
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact List.mem_toFinset.2 hx
  · rw [Finset.mem_singleton.1 hz]
    exact List.mem_toFinset.2 hy

lemma dep_iff (hac : ∀ x, ¬ TransGen A x x) (e : Finset V) :
    e ∈ dependentPairs A ↔ Dependent A e := by
  constructor
  · intro h
    obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.1 h
    rw [pathPairs, Finset.mem_powersetCard] at hep
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hep.2
    have hx : x ∈ p := List.mem_toFinset.1 (hep.1 (by simp))
    have hy : y ∈ p := List.mem_toFinset.1 (hep.1 (by simp))
    exact ⟨x, y, hxy, rfl, rel_of_pairwise (pairwise_of_chain (table_path hp).2.2) hx hy hxy⟩
  · rintro ⟨x, y, hxy, rfl, h | h⟩
    · obtain ⟨p, hp, hx, hy⟩ := path_of_transGen hac h
      exact Finset.mem_biUnion.2 ⟨p, path_mem p hp, mem_pathPairs hx hy hxy⟩
    · obtain ⟨p, hp, hy, hx⟩ := path_of_transGen hac h
      exact Finset.mem_biUnion.2 ⟨p, path_mem p hp, mem_pathPairs hx hy hxy⟩

lemma exists_maximal {p : List V} (hp : Path A p) : ∃ q ∈ maximalPaths A, p <:+: q := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image ((pathTable A).filter (p <:+: ·)) List.length
    ⟨p, Finset.mem_filter.2 ⟨path_mem p hp, List.infix_refl p⟩⟩
  rw [Finset.mem_filter] at hq
  exact ⟨q, Finset.mem_filter.2 ⟨hq.1, fun r hr hqr =>
    hmax r (Finset.mem_filter.2 ⟨hr, hq.2.trans hqr⟩)⟩, hq.2⟩

lemma maximal_prop {q : List V} (hq : q ∈ maximalPaths A) : MaximalPath A q := by
  rw [maximalPaths, Finset.mem_filter] at hq
  exact ⟨table_path hq.1, fun r hr hqr => hq.2 r (path_mem r hr) hqr⟩

lemma infix_sub {p q : List V} (h : p <:+: q) : p.toFinset ⊆ q.toFinset :=
  fun _ hz => List.mem_toFinset.2 (h.subset (List.mem_toFinset.1 hz))

theorem solution : type_of% @main := by
  intro V _ _ A _ hac
  refine ⟨dep_iff hac, ?_, ?_⟩
  · have hcov : hyperedges A ∈ edgeCovers A := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, fun e he => ?_⟩
      obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.1 he
      obtain ⟨q, hq, hpq⟩ := exists_maximal (table_path hp)
      rw [pathPairs, Finset.mem_powersetCard] at hep
      exact Finset.mem_biUnion.2 ⟨pathPairs q, Finset.mem_image.2 ⟨q, hq, rfl⟩,
        Finset.mem_powersetCard.2 ⟨hep.1.trans (infix_sub hpq), hep.2⟩⟩
    obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (edgeCovers A) Finset.card ⟨_, hcov⟩
    exact ⟨C, Finset.mem_filter.2 ⟨hC, hmin⟩⟩
  · intro C hC
    rw [minimumEdgeCovers, Finset.mem_filter] at hC
    obtain ⟨hCe, hCmin⟩ := hC
    have hCsub : C ⊆ hyperedges A := Finset.mem_powerset.1 (Finset.mem_filter.1 hCe).1
    have hcovC : dependentPairs A ⊆ C.biUnion id := (Finset.mem_filter.1 hCe).2
    have pick : ∀ i : (↑C : Type _), ∃ q, q ∈ maximalPaths A ∧ pathPairs q = i.1 := fun i => by
      obtain ⟨q, hq, h⟩ := Finset.mem_image.1 (hCsub i.2)
      exact ⟨q, hq, h⟩
    choose P hPm hPe using pick
    refine ⟨P, fun i => ⟨maximal_prop (hPm i), hPe i⟩,
      ⟨fun i => (maximal_prop (hPm i)).1, fun e he => ?_⟩, ?_⟩
    · obtain ⟨h, hhC, heh⟩ := Finset.mem_biUnion.1 (hcovC ((dep_iff hac e).2 he))
      refine ⟨⟨h, hhC⟩, ?_⟩
      have : e ∈ pathPairs (P ⟨h, hhC⟩) := by
        rw [hPe]
        exact heh
      exact (Finset.mem_powersetCard.1 this).1
    · intro m Q hQ
      have ext : ∀ j, ∃ q ∈ maximalPaths A, Q j <:+: q := fun j => exists_maximal (hQ.1 j)
      choose M hM hQM using ext
      have hD : ((Finset.univ : Finset (Fin m)).image fun j => pathPairs (M j)) ∈ edgeCovers A := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, fun e he => ?_⟩
        · intro h hh
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
          exact Finset.mem_image.2 ⟨M j, hM j, rfl⟩
        · have hd := (dep_iff hac e).1 he
          obtain ⟨j, hj⟩ := hQ.2 e hd
          have hcard : e.card = 2 := by
            obtain ⟨x, y, hxy, rfl, -⟩ := hd
            exact Finset.card_pair hxy
          exact Finset.mem_biUnion.2 ⟨pathPairs (M j), Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩,
            Finset.mem_powersetCard.2 ⟨hj.trans (infix_sub (hQM j)), hcard⟩⟩
      calc C.card ≤ _ := hCmin _ hD
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Finset.card_fin m

end OMA.S_mo_292165

theorem OMA.solution : type_of% @OMA.S_mo_292165.main := OMA.S_mo_292165.solution
