import OMAStatements.S_opg_list_total_colouring_conjecture

-- Problem: List Total Colouring Conjecture
-- Upstream: formal-conjectures statements/opg-list-total-colouring-conjecture.lean:0 (declaration OMA.S_opg_list_total_colouring_conjecture.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Refutation. The counterexample and the argument follow J. A. Noel,
-- The List Total Colouring Conjecture is False, arXiv:2609.38417 (2026):
-- the simple cubic graph on 20 vertices made of four copies B_1, ..., B_4 of K_{2,3}
-- joined by one cross edge between every two copies (House of Graphs 27005) has a total
-- colouring with 4 colours, but no total colouring from the following lists of size 4:
-- every vertex and edge of B_i gets {1,...,5} minus i, the cross edges B_1B_3 and B_2B_4
-- get {1,...,4}, and the cross edge B_iB_(i+1) gets {1,...,5} minus i+2 (indices mod 4).
-- In each K_{2,3} block the two degree-3 vertices get one colour s_i (Noel, Lemma 2.1),
-- so every cross edge at B_i is coloured i or s_i; no choice of s_1, ..., s_4 is then
-- compatible with the cross-edge lists. Both finite facts are checked by decide below.
-- The Lean formalization is our own.

namespace OMA.LTCCDisproof

open OMA.S_opg_list_total_colouring_conjecture

/-- Vertices `5(i-1)`, `5(i-1)+1` are the two private vertices of block `B_i`, the next three
are its terminals; edges `0..23` are the block edges and `24..29` the cross edges. -/
def ends : Fin 30 → Sym2 (Fin 20) :=
  ![s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(5, 7), s(5, 8), s(5, 9), s(6, 7), s(6, 8), s(6, 9), s(10, 12), s(10, 13), s(10, 14), s(11, 12), s(11, 13), s(11, 14), s(15, 17), s(15, 18), s(15, 19), s(16, 17), s(16, 18), s(16, 19), s(2, 7), s(3, 12), s(4, 17), s(8, 13), s(9, 18), s(14, 19)]

abbrev T := totalGraph ends

theorem adj_vv {u v : Fin 20} (e : Fin 30) (h : ends e = s(u, v)) (hne : u ≠ v) :
    T.Adj (Sum.inl u) (Sum.inl v) := by
  rw [T, totalGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h' => hne (Sum.inl_injective h'), Or.inl ⟨e, h⟩⟩

theorem adj_ve (v : Fin 20) (e : Fin 30) (h : v ∈ ends e) : T.Adj (Sum.inl v) (Sum.inr e) := by
  rw [T, totalGraph, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl h⟩

theorem adj_ee {e f : Fin 30} (hne : e ≠ f) (v : Fin 20) (h1 : v ∈ ends e) (h2 : v ∈ ends f) :
    T.Adj (Sum.inr e) (Sum.inr f) := by
  rw [T, totalGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h' => hne (Sum.inr_injective h'), Or.inl ⟨hne, v, h1, h2⟩⟩

def colV : Fin 20 → Fin 4 := ![3, 3, 1, 2, 0, 3, 3, 0, 2, 1, 3, 3, 0, 1, 2, 3, 3, 1, 2, 0]
def colE : Fin 30 → Fin 4 := ![2, 0, 1, 0, 1, 2, 1, 0, 2, 2, 1, 0, 1, 2, 0, 2, 0, 1, 2, 0, 1, 0, 1, 2, 3, 3, 3, 3, 3, 3]

set_option maxRecDepth 100000 in
theorem colV_ok : ∀ e : Fin 30, ∀ u : Fin 20, u ∈ ends e → ∀ v : Fin 20, v ∈ ends e → u ≠ v →
    colV u ≠ colV v := by decide

set_option maxRecDepth 100000 in
theorem colVE_ok : ∀ v : Fin 20, ∀ e : Fin 30, v ∈ ends e → colV v ≠ colE e := by decide

set_option maxRecDepth 100000 in
theorem colE_ok : ∀ e f : Fin 30, e ≠ f → ∀ v : Fin 20, v ∈ ends e → v ∈ ends f →
    colE e ≠ colE f := by decide

theorem colorable : T.Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim colV colE) ?_⟩
  intro x y h
  rw [T, totalGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h⟩ := h
  rcases x with u | e <;> rcases y with v | f
  · rcases h with ⟨e, he⟩ | ⟨e, he⟩
    · exact colV_ok e u (he ▸ Sym2.mem_mk_left u v) v (he ▸ Sym2.mem_mk_right u v)
        (fun h' => hne (congrArg Sum.inl h'))
    · exact colV_ok e u (he ▸ Sym2.mem_mk_right v u) v (he ▸ Sym2.mem_mk_left v u)
        (fun h' => hne (congrArg Sum.inl h'))
  · rcases h with h | h <;> exact colVE_ok u f h
  · rcases h with h | h <;> exact (colVE_ok v e h).symm
  · rcases h with ⟨hef, w, h1, h2⟩ | ⟨hfe, w, h1, h2⟩
    · exact colE_ok e f hef w h1 h2
    · exact colE_ok e f (fun h' => hfe h'.symm) w h2 h1

def omV : Fin 20 → ℕ := ![1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4]
def omE : Fin 30 → ℕ := ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 3, 5, 2, 4, 5, 1]

def om : Fin 20 ⊕ Fin 30 → ℕ := Sum.elim omV omE

def L (w : Fin 20 ⊕ Fin 30) : Finset ℕ := (Finset.Icc 1 5).erase (om w)

theorem om_range : ∀ w, 1 ≤ om w ∧ om w ≤ 5 := by decide

theorem L_card (w : Fin 20 ⊕ Fin 30) : 4 ≤ (L w).card := by
  rw [L, Finset.card_erase_of_mem (Finset.mem_Icc.mpr (om_range w))]
  simp

theorem memL {w : Fin 20 ⊕ Fin 30} {x : ℕ} (k : ℕ) (hk : om w = k) (h : x ∈ L w) :
    x < 6 ∧ 1 ≤ x ∧ x ≠ k := by
  subst hk
  simp only [L, Finset.mem_erase, Finset.mem_Icc] at h
  omega

-- Noel's Lemma 2.1 with the cross-edge consequence, for one block with omitted colour `i`.
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem blockCore : ∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 →
    ∀ a : Fin 6, 1 ≤ a.val → a.val ≠ i.val →
    ∀ b : Fin 6, 1 ≤ b.val → b.val ≠ i.val →
    ∀ v1 : Fin 6, 1 ≤ v1.val → v1.val ≠ i.val → v1.val ≠ a.val → v1.val ≠ b.val →
    ∀ v2 : Fin 6, 1 ≤ v2.val → v2.val ≠ i.val → v2.val ≠ a.val → v2.val ≠ b.val →
    ∀ v3 : Fin 6, 1 ≤ v3.val → v3.val ≠ i.val → v3.val ≠ a.val → v3.val ≠ b.val →
    ∀ ea1 : Fin 6, 1 ≤ ea1.val → ea1.val ≠ i.val → ea1.val ≠ a.val → ea1.val ≠ v1.val →
    ∀ eb1 : Fin 6, 1 ≤ eb1.val → eb1.val ≠ i.val → eb1.val ≠ b.val → eb1.val ≠ v1.val →
      eb1.val ≠ ea1.val →
    ∀ ea2 : Fin 6, 1 ≤ ea2.val → ea2.val ≠ i.val → ea2.val ≠ a.val → ea2.val ≠ v2.val →
      ea2.val ≠ ea1.val →
    ∀ eb2 : Fin 6, 1 ≤ eb2.val → eb2.val ≠ i.val → eb2.val ≠ b.val → eb2.val ≠ v2.val →
      eb2.val ≠ ea2.val → eb2.val ≠ eb1.val →
    ∀ ea3 : Fin 6, 1 ≤ ea3.val → ea3.val ≠ i.val → ea3.val ≠ a.val → ea3.val ≠ v3.val →
      ea3.val ≠ ea1.val → ea3.val ≠ ea2.val →
    ∀ eb3 : Fin 6, 1 ≤ eb3.val → eb3.val ≠ i.val → eb3.val ≠ b.val → eb3.val ≠ v3.val →
      eb3.val ≠ ea3.val → eb3.val ≠ eb1.val → eb3.val ≠ eb2.val →
    a.val = b.val ∧ ∀ x : Fin 6, 1 ≤ x.val →
      (x.val ≠ v1.val → x.val ≠ ea1.val → x.val ≠ eb1.val → x.val = i.val ∨ x.val = a.val) ∧
      (x.val ≠ v2.val → x.val ≠ ea2.val → x.val ≠ eb2.val → x.val = i.val ∨ x.val = a.val) ∧
      (x.val ≠ v3.val → x.val ≠ ea3.val → x.val ≠ eb3.val → x.val = i.val ∨ x.val = a.val) := by
  decide

-- The cross edges cannot be coloured once every cross edge at `B_i` is coloured `i` or `s_i`.
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem crossCore : ∀ s1 : Fin 6, 1 ≤ s1.val → s1.val ≠ 1 → ∀ s2 : Fin 6, 1 ≤ s2.val → s2.val ≠ 2 →
    ∀ s3 : Fin 6, 1 ≤ s3.val → s3.val ≠ 3 → ∀ s4 : Fin 6, 1 ≤ s4.val → s4.val ≠ 4 →
    ∀ x12 : Fin 6, 1 ≤ x12.val → x12.val ≠ 3 → (x12.val = 1 ∨ x12.val = s1.val) →
      (x12.val = 2 ∨ x12.val = s2.val) →
    ∀ x13 : Fin 6, 1 ≤ x13.val → x13.val ≠ 5 → (x13.val = 1 ∨ x13.val = s1.val) →
      (x13.val = 3 ∨ x13.val = s3.val) →
    ∀ x14 : Fin 6, 1 ≤ x14.val → x14.val ≠ 2 → (x14.val = 1 ∨ x14.val = s1.val) →
      (x14.val = 4 ∨ x14.val = s4.val) →
    ∀ x23 : Fin 6, 1 ≤ x23.val → x23.val ≠ 4 → (x23.val = 2 ∨ x23.val = s2.val) →
      (x23.val = 3 ∨ x23.val = s3.val) →
    ∀ x24 : Fin 6, 1 ≤ x24.val → x24.val ≠ 5 → (x24.val = 2 ∨ x24.val = s2.val) →
      (x24.val = 4 ∨ x24.val = s4.val) →
    ∀ x34 : Fin 6, 1 ≤ x34.val → x34.val ≠ 1 → (x34.val = 3 ∨ x34.val = s3.val) →
      (x34.val = 4 ∨ x34.val = s4.val) → False := by
  decide

theorem not_choosable : ¬ Choosable T 4 := by
  intro hch
  obtain ⟨c, hcL, hcp⟩ := hch L L_card
  have BV0 := memL (w := Sum.inl 0) 1 (by decide) (hcL _)
  have BV1 := memL (w := Sum.inl 1) 1 (by decide) (hcL _)
  have BV2 := memL (w := Sum.inl 2) 1 (by decide) (hcL _)
  have BV3 := memL (w := Sum.inl 3) 1 (by decide) (hcL _)
  have BV4 := memL (w := Sum.inl 4) 1 (by decide) (hcL _)
  have BV5 := memL (w := Sum.inl 5) 2 (by decide) (hcL _)
  have BV6 := memL (w := Sum.inl 6) 2 (by decide) (hcL _)
  have BV7 := memL (w := Sum.inl 7) 2 (by decide) (hcL _)
  have BV8 := memL (w := Sum.inl 8) 2 (by decide) (hcL _)
  have BV9 := memL (w := Sum.inl 9) 2 (by decide) (hcL _)
  have BV10 := memL (w := Sum.inl 10) 3 (by decide) (hcL _)
  have BV11 := memL (w := Sum.inl 11) 3 (by decide) (hcL _)
  have BV12 := memL (w := Sum.inl 12) 3 (by decide) (hcL _)
  have BV13 := memL (w := Sum.inl 13) 3 (by decide) (hcL _)
  have BV14 := memL (w := Sum.inl 14) 3 (by decide) (hcL _)
  have BV15 := memL (w := Sum.inl 15) 4 (by decide) (hcL _)
  have BV16 := memL (w := Sum.inl 16) 4 (by decide) (hcL _)
  have BV17 := memL (w := Sum.inl 17) 4 (by decide) (hcL _)
  have BV18 := memL (w := Sum.inl 18) 4 (by decide) (hcL _)
  have BV19 := memL (w := Sum.inl 19) 4 (by decide) (hcL _)
  have BE0 := memL (w := Sum.inr 0) 1 (by decide) (hcL _)
  have BE1 := memL (w := Sum.inr 1) 1 (by decide) (hcL _)
  have BE2 := memL (w := Sum.inr 2) 1 (by decide) (hcL _)
  have BE3 := memL (w := Sum.inr 3) 1 (by decide) (hcL _)
  have BE4 := memL (w := Sum.inr 4) 1 (by decide) (hcL _)
  have BE5 := memL (w := Sum.inr 5) 1 (by decide) (hcL _)
  have BE6 := memL (w := Sum.inr 6) 2 (by decide) (hcL _)
  have BE7 := memL (w := Sum.inr 7) 2 (by decide) (hcL _)
  have BE8 := memL (w := Sum.inr 8) 2 (by decide) (hcL _)
  have BE9 := memL (w := Sum.inr 9) 2 (by decide) (hcL _)
  have BE10 := memL (w := Sum.inr 10) 2 (by decide) (hcL _)
  have BE11 := memL (w := Sum.inr 11) 2 (by decide) (hcL _)
  have BE12 := memL (w := Sum.inr 12) 3 (by decide) (hcL _)
  have BE13 := memL (w := Sum.inr 13) 3 (by decide) (hcL _)
  have BE14 := memL (w := Sum.inr 14) 3 (by decide) (hcL _)
  have BE15 := memL (w := Sum.inr 15) 3 (by decide) (hcL _)
  have BE16 := memL (w := Sum.inr 16) 3 (by decide) (hcL _)
  have BE17 := memL (w := Sum.inr 17) 3 (by decide) (hcL _)
  have BE18 := memL (w := Sum.inr 18) 4 (by decide) (hcL _)
  have BE19 := memL (w := Sum.inr 19) 4 (by decide) (hcL _)
  have BE20 := memL (w := Sum.inr 20) 4 (by decide) (hcL _)
  have BE21 := memL (w := Sum.inr 21) 4 (by decide) (hcL _)
  have BE22 := memL (w := Sum.inr 22) 4 (by decide) (hcL _)
  have BE23 := memL (w := Sum.inr 23) 4 (by decide) (hcL _)
  have BE24 := memL (w := Sum.inr 24) 3 (by decide) (hcL _)
  have BE25 := memL (w := Sum.inr 25) 5 (by decide) (hcL _)
  have BE26 := memL (w := Sum.inr 26) 2 (by decide) (hcL _)
  have BE27 := memL (w := Sum.inr 27) 4 (by decide) (hcL _)
  have BE28 := memL (w := Sum.inr 28) 5 (by decide) (hcL _)
  have BE29 := memL (w := Sum.inr 29) 1 (by decide) (hcL _)
  have R1 := blockCore (1 : Fin 6)
    (by decide)
    (by decide)
    ⟨c (Sum.inl 0), BV0.1⟩
    BV0.2.1
    BV0.2.2
    ⟨c (Sum.inl 1), BV1.1⟩
    BV1.2.1
    BV1.2.2
    ⟨c (Sum.inl 2), BV2.1⟩
    BV2.2.1
    BV2.2.2
    (hcp _ _ (adj_vv (u := 0) (v := 2) 0 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 1) (v := 2) 3 (by decide) (by decide))).symm
    ⟨c (Sum.inl 3), BV3.1⟩
    BV3.2.1
    BV3.2.2
    (hcp _ _ (adj_vv (u := 0) (v := 3) 1 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 1) (v := 3) 4 (by decide) (by decide))).symm
    ⟨c (Sum.inl 4), BV4.1⟩
    BV4.2.1
    BV4.2.2
    (hcp _ _ (adj_vv (u := 0) (v := 4) 2 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 1) (v := 4) 5 (by decide) (by decide))).symm
    ⟨c (Sum.inr 0), BE0.1⟩
    BE0.2.1
    BE0.2.2
    (hcp _ _ (adj_ve 0 0 (by decide))).symm
    (hcp _ _ (adj_ve 2 0 (by decide))).symm
    ⟨c (Sum.inr 3), BE3.1⟩
    BE3.2.1
    BE3.2.2
    (hcp _ _ (adj_ve 1 3 (by decide))).symm
    (hcp _ _ (adj_ve 2 3 (by decide))).symm
    (hcp _ _ (adj_ee (e := 3) (f := 0) (by decide) 2 (by decide) (by decide)))
    ⟨c (Sum.inr 1), BE1.1⟩
    BE1.2.1
    BE1.2.2
    (hcp _ _ (adj_ve 0 1 (by decide))).symm
    (hcp _ _ (adj_ve 3 1 (by decide))).symm
    (hcp _ _ (adj_ee (e := 1) (f := 0) (by decide) 0 (by decide) (by decide)))
    ⟨c (Sum.inr 4), BE4.1⟩
    BE4.2.1
    BE4.2.2
    (hcp _ _ (adj_ve 1 4 (by decide))).symm
    (hcp _ _ (adj_ve 3 4 (by decide))).symm
    (hcp _ _ (adj_ee (e := 4) (f := 1) (by decide) 3 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 4) (f := 3) (by decide) 1 (by decide) (by decide)))
    ⟨c (Sum.inr 2), BE2.1⟩
    BE2.2.1
    BE2.2.2
    (hcp _ _ (adj_ve 0 2 (by decide))).symm
    (hcp _ _ (adj_ve 4 2 (by decide))).symm
    (hcp _ _ (adj_ee (e := 2) (f := 0) (by decide) 0 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 2) (f := 1) (by decide) 0 (by decide) (by decide)))
    ⟨c (Sum.inr 5), BE5.1⟩
    BE5.2.1
    BE5.2.2
    (hcp _ _ (adj_ve 1 5 (by decide))).symm
    (hcp _ _ (adj_ve 4 5 (by decide))).symm
    (hcp _ _ (adj_ee (e := 5) (f := 2) (by decide) 4 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 5) (f := 3) (by decide) 1 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 5) (f := 4) (by decide) 1 (by decide) (by decide)))
  have C12 := ((R1.2 ⟨c (Sum.inr 24), BE24.1⟩ BE24.2.1).1
    (hcp _ _ (adj_ve 2 24 (by decide))).symm
    (hcp _ _ (adj_ee (e := 24) (f := 0) (by decide) 2 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 24) (f := 3) (by decide) 2 (by decide) (by decide))))
  have C13 := ((R1.2 ⟨c (Sum.inr 25), BE25.1⟩ BE25.2.1).2.1
    (hcp _ _ (adj_ve 3 25 (by decide))).symm
    (hcp _ _ (adj_ee (e := 25) (f := 1) (by decide) 3 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 25) (f := 4) (by decide) 3 (by decide) (by decide))))
  have C14 := ((R1.2 ⟨c (Sum.inr 26), BE26.1⟩ BE26.2.1).2.2
    (hcp _ _ (adj_ve 4 26 (by decide))).symm
    (hcp _ _ (adj_ee (e := 26) (f := 2) (by decide) 4 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 26) (f := 5) (by decide) 4 (by decide) (by decide))))
  have R2 := blockCore (2 : Fin 6)
    (by decide)
    (by decide)
    ⟨c (Sum.inl 5), BV5.1⟩
    BV5.2.1
    BV5.2.2
    ⟨c (Sum.inl 6), BV6.1⟩
    BV6.2.1
    BV6.2.2
    ⟨c (Sum.inl 7), BV7.1⟩
    BV7.2.1
    BV7.2.2
    (hcp _ _ (adj_vv (u := 5) (v := 7) 6 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 6) (v := 7) 9 (by decide) (by decide))).symm
    ⟨c (Sum.inl 8), BV8.1⟩
    BV8.2.1
    BV8.2.2
    (hcp _ _ (adj_vv (u := 5) (v := 8) 7 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 6) (v := 8) 10 (by decide) (by decide))).symm
    ⟨c (Sum.inl 9), BV9.1⟩
    BV9.2.1
    BV9.2.2
    (hcp _ _ (adj_vv (u := 5) (v := 9) 8 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 6) (v := 9) 11 (by decide) (by decide))).symm
    ⟨c (Sum.inr 6), BE6.1⟩
    BE6.2.1
    BE6.2.2
    (hcp _ _ (adj_ve 5 6 (by decide))).symm
    (hcp _ _ (adj_ve 7 6 (by decide))).symm
    ⟨c (Sum.inr 9), BE9.1⟩
    BE9.2.1
    BE9.2.2
    (hcp _ _ (adj_ve 6 9 (by decide))).symm
    (hcp _ _ (adj_ve 7 9 (by decide))).symm
    (hcp _ _ (adj_ee (e := 9) (f := 6) (by decide) 7 (by decide) (by decide)))
    ⟨c (Sum.inr 7), BE7.1⟩
    BE7.2.1
    BE7.2.2
    (hcp _ _ (adj_ve 5 7 (by decide))).symm
    (hcp _ _ (adj_ve 8 7 (by decide))).symm
    (hcp _ _ (adj_ee (e := 7) (f := 6) (by decide) 5 (by decide) (by decide)))
    ⟨c (Sum.inr 10), BE10.1⟩
    BE10.2.1
    BE10.2.2
    (hcp _ _ (adj_ve 6 10 (by decide))).symm
    (hcp _ _ (adj_ve 8 10 (by decide))).symm
    (hcp _ _ (adj_ee (e := 10) (f := 7) (by decide) 8 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 10) (f := 9) (by decide) 6 (by decide) (by decide)))
    ⟨c (Sum.inr 8), BE8.1⟩
    BE8.2.1
    BE8.2.2
    (hcp _ _ (adj_ve 5 8 (by decide))).symm
    (hcp _ _ (adj_ve 9 8 (by decide))).symm
    (hcp _ _ (adj_ee (e := 8) (f := 6) (by decide) 5 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 8) (f := 7) (by decide) 5 (by decide) (by decide)))
    ⟨c (Sum.inr 11), BE11.1⟩
    BE11.2.1
    BE11.2.2
    (hcp _ _ (adj_ve 6 11 (by decide))).symm
    (hcp _ _ (adj_ve 9 11 (by decide))).symm
    (hcp _ _ (adj_ee (e := 11) (f := 8) (by decide) 9 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 11) (f := 9) (by decide) 6 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 11) (f := 10) (by decide) 6 (by decide) (by decide)))
  have C21 := ((R2.2 ⟨c (Sum.inr 24), BE24.1⟩ BE24.2.1).1
    (hcp _ _ (adj_ve 7 24 (by decide))).symm
    (hcp _ _ (adj_ee (e := 24) (f := 6) (by decide) 7 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 24) (f := 9) (by decide) 7 (by decide) (by decide))))
  have C23 := ((R2.2 ⟨c (Sum.inr 27), BE27.1⟩ BE27.2.1).2.1
    (hcp _ _ (adj_ve 8 27 (by decide))).symm
    (hcp _ _ (adj_ee (e := 27) (f := 7) (by decide) 8 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 27) (f := 10) (by decide) 8 (by decide) (by decide))))
  have C24 := ((R2.2 ⟨c (Sum.inr 28), BE28.1⟩ BE28.2.1).2.2
    (hcp _ _ (adj_ve 9 28 (by decide))).symm
    (hcp _ _ (adj_ee (e := 28) (f := 8) (by decide) 9 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 28) (f := 11) (by decide) 9 (by decide) (by decide))))
  have R3 := blockCore (3 : Fin 6)
    (by decide)
    (by decide)
    ⟨c (Sum.inl 10), BV10.1⟩
    BV10.2.1
    BV10.2.2
    ⟨c (Sum.inl 11), BV11.1⟩
    BV11.2.1
    BV11.2.2
    ⟨c (Sum.inl 12), BV12.1⟩
    BV12.2.1
    BV12.2.2
    (hcp _ _ (adj_vv (u := 10) (v := 12) 12 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 11) (v := 12) 15 (by decide) (by decide))).symm
    ⟨c (Sum.inl 13), BV13.1⟩
    BV13.2.1
    BV13.2.2
    (hcp _ _ (adj_vv (u := 10) (v := 13) 13 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 11) (v := 13) 16 (by decide) (by decide))).symm
    ⟨c (Sum.inl 14), BV14.1⟩
    BV14.2.1
    BV14.2.2
    (hcp _ _ (adj_vv (u := 10) (v := 14) 14 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 11) (v := 14) 17 (by decide) (by decide))).symm
    ⟨c (Sum.inr 12), BE12.1⟩
    BE12.2.1
    BE12.2.2
    (hcp _ _ (adj_ve 10 12 (by decide))).symm
    (hcp _ _ (adj_ve 12 12 (by decide))).symm
    ⟨c (Sum.inr 15), BE15.1⟩
    BE15.2.1
    BE15.2.2
    (hcp _ _ (adj_ve 11 15 (by decide))).symm
    (hcp _ _ (adj_ve 12 15 (by decide))).symm
    (hcp _ _ (adj_ee (e := 15) (f := 12) (by decide) 12 (by decide) (by decide)))
    ⟨c (Sum.inr 13), BE13.1⟩
    BE13.2.1
    BE13.2.2
    (hcp _ _ (adj_ve 10 13 (by decide))).symm
    (hcp _ _ (adj_ve 13 13 (by decide))).symm
    (hcp _ _ (adj_ee (e := 13) (f := 12) (by decide) 10 (by decide) (by decide)))
    ⟨c (Sum.inr 16), BE16.1⟩
    BE16.2.1
    BE16.2.2
    (hcp _ _ (adj_ve 11 16 (by decide))).symm
    (hcp _ _ (adj_ve 13 16 (by decide))).symm
    (hcp _ _ (adj_ee (e := 16) (f := 13) (by decide) 13 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 16) (f := 15) (by decide) 11 (by decide) (by decide)))
    ⟨c (Sum.inr 14), BE14.1⟩
    BE14.2.1
    BE14.2.2
    (hcp _ _ (adj_ve 10 14 (by decide))).symm
    (hcp _ _ (adj_ve 14 14 (by decide))).symm
    (hcp _ _ (adj_ee (e := 14) (f := 12) (by decide) 10 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 14) (f := 13) (by decide) 10 (by decide) (by decide)))
    ⟨c (Sum.inr 17), BE17.1⟩
    BE17.2.1
    BE17.2.2
    (hcp _ _ (adj_ve 11 17 (by decide))).symm
    (hcp _ _ (adj_ve 14 17 (by decide))).symm
    (hcp _ _ (adj_ee (e := 17) (f := 14) (by decide) 14 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 17) (f := 15) (by decide) 11 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 17) (f := 16) (by decide) 11 (by decide) (by decide)))
  have C31 := ((R3.2 ⟨c (Sum.inr 25), BE25.1⟩ BE25.2.1).1
    (hcp _ _ (adj_ve 12 25 (by decide))).symm
    (hcp _ _ (adj_ee (e := 25) (f := 12) (by decide) 12 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 25) (f := 15) (by decide) 12 (by decide) (by decide))))
  have C32 := ((R3.2 ⟨c (Sum.inr 27), BE27.1⟩ BE27.2.1).2.1
    (hcp _ _ (adj_ve 13 27 (by decide))).symm
    (hcp _ _ (adj_ee (e := 27) (f := 13) (by decide) 13 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 27) (f := 16) (by decide) 13 (by decide) (by decide))))
  have C34 := ((R3.2 ⟨c (Sum.inr 29), BE29.1⟩ BE29.2.1).2.2
    (hcp _ _ (adj_ve 14 29 (by decide))).symm
    (hcp _ _ (adj_ee (e := 29) (f := 14) (by decide) 14 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 29) (f := 17) (by decide) 14 (by decide) (by decide))))
  have R4 := blockCore (4 : Fin 6)
    (by decide)
    (by decide)
    ⟨c (Sum.inl 15), BV15.1⟩
    BV15.2.1
    BV15.2.2
    ⟨c (Sum.inl 16), BV16.1⟩
    BV16.2.1
    BV16.2.2
    ⟨c (Sum.inl 17), BV17.1⟩
    BV17.2.1
    BV17.2.2
    (hcp _ _ (adj_vv (u := 15) (v := 17) 18 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 16) (v := 17) 21 (by decide) (by decide))).symm
    ⟨c (Sum.inl 18), BV18.1⟩
    BV18.2.1
    BV18.2.2
    (hcp _ _ (adj_vv (u := 15) (v := 18) 19 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 16) (v := 18) 22 (by decide) (by decide))).symm
    ⟨c (Sum.inl 19), BV19.1⟩
    BV19.2.1
    BV19.2.2
    (hcp _ _ (adj_vv (u := 15) (v := 19) 20 (by decide) (by decide))).symm
    (hcp _ _ (adj_vv (u := 16) (v := 19) 23 (by decide) (by decide))).symm
    ⟨c (Sum.inr 18), BE18.1⟩
    BE18.2.1
    BE18.2.2
    (hcp _ _ (adj_ve 15 18 (by decide))).symm
    (hcp _ _ (adj_ve 17 18 (by decide))).symm
    ⟨c (Sum.inr 21), BE21.1⟩
    BE21.2.1
    BE21.2.2
    (hcp _ _ (adj_ve 16 21 (by decide))).symm
    (hcp _ _ (adj_ve 17 21 (by decide))).symm
    (hcp _ _ (adj_ee (e := 21) (f := 18) (by decide) 17 (by decide) (by decide)))
    ⟨c (Sum.inr 19), BE19.1⟩
    BE19.2.1
    BE19.2.2
    (hcp _ _ (adj_ve 15 19 (by decide))).symm
    (hcp _ _ (adj_ve 18 19 (by decide))).symm
    (hcp _ _ (adj_ee (e := 19) (f := 18) (by decide) 15 (by decide) (by decide)))
    ⟨c (Sum.inr 22), BE22.1⟩
    BE22.2.1
    BE22.2.2
    (hcp _ _ (adj_ve 16 22 (by decide))).symm
    (hcp _ _ (adj_ve 18 22 (by decide))).symm
    (hcp _ _ (adj_ee (e := 22) (f := 19) (by decide) 18 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 22) (f := 21) (by decide) 16 (by decide) (by decide)))
    ⟨c (Sum.inr 20), BE20.1⟩
    BE20.2.1
    BE20.2.2
    (hcp _ _ (adj_ve 15 20 (by decide))).symm
    (hcp _ _ (adj_ve 19 20 (by decide))).symm
    (hcp _ _ (adj_ee (e := 20) (f := 18) (by decide) 15 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 20) (f := 19) (by decide) 15 (by decide) (by decide)))
    ⟨c (Sum.inr 23), BE23.1⟩
    BE23.2.1
    BE23.2.2
    (hcp _ _ (adj_ve 16 23 (by decide))).symm
    (hcp _ _ (adj_ve 19 23 (by decide))).symm
    (hcp _ _ (adj_ee (e := 23) (f := 20) (by decide) 19 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 23) (f := 21) (by decide) 16 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 23) (f := 22) (by decide) 16 (by decide) (by decide)))
  have C41 := ((R4.2 ⟨c (Sum.inr 26), BE26.1⟩ BE26.2.1).1
    (hcp _ _ (adj_ve 17 26 (by decide))).symm
    (hcp _ _ (adj_ee (e := 26) (f := 18) (by decide) 17 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 26) (f := 21) (by decide) 17 (by decide) (by decide))))
  have C42 := ((R4.2 ⟨c (Sum.inr 28), BE28.1⟩ BE28.2.1).2.1
    (hcp _ _ (adj_ve 18 28 (by decide))).symm
    (hcp _ _ (adj_ee (e := 28) (f := 19) (by decide) 18 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 28) (f := 22) (by decide) 18 (by decide) (by decide))))
  have C43 := ((R4.2 ⟨c (Sum.inr 29), BE29.1⟩ BE29.2.1).2.2
    (hcp _ _ (adj_ve 19 29 (by decide))).symm
    (hcp _ _ (adj_ee (e := 29) (f := 20) (by decide) 19 (by decide) (by decide)))
    (hcp _ _ (adj_ee (e := 29) (f := 23) (by decide) 19 (by decide) (by decide))))
  exact crossCore ⟨c (Sum.inl 0), BV0.1⟩
    BV0.2.1
    BV0.2.2
    ⟨c (Sum.inl 5), BV5.1⟩
    BV5.2.1
    BV5.2.2
    ⟨c (Sum.inl 10), BV10.1⟩
    BV10.2.1
    BV10.2.2
    ⟨c (Sum.inl 15), BV15.1⟩
    BV15.2.1
    BV15.2.2
    ⟨c (Sum.inr 24), BE24.1⟩
    BE24.2.1
    BE24.2.2
    C12
    C21
    ⟨c (Sum.inr 25), BE25.1⟩
    BE25.2.1
    BE25.2.2
    C13
    C31
    ⟨c (Sum.inr 26), BE26.1⟩
    BE26.2.1
    BE26.2.2
    C14
    C41
    ⟨c (Sum.inr 27), BE27.1⟩
    BE27.2.1
    BE27.2.2
    C23
    C32
    ⟨c (Sum.inr 28), BE28.1⟩
    BE28.2.1
    BE28.2.2
    C24
    C42
    ⟨c (Sum.inr 29), BE29.1⟩
    BE29.2.1
    BE29.2.2
    C34
    C43

end OMA.LTCCDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_list_total_colouring_conjecture.main) := by
  intro h
  exact OMA.LTCCDisproof.not_choosable
    (h (Fin 20) (Fin 30) OMA.LTCCDisproof.ends (by decide) 4 OMA.LTCCDisproof.colorable)
