import OMAStatements.S_mo_335721

/-!
Proof for MathOverflow 335721 (Left to Solve mo-335721). Credit: @sobrien032.

Triangles form a graph of maximum degree two, and each triangle has `degree + (boundary sides) = 2`.
A component with `v` triangles and `e` edges has `v ≤ e + 1` (it is connected), so its triangles
have at most two boundary sides in total, an even number. The `4 N` boundary sides give `2 N ≤ K`.
A component with no boundary side has at least four triangles, a component of one triangle sits
in a corner (at most four of them), so `4 K ≤ 2 N ^ 2 + 4 N + 4`. All-rising diagonals give
`K = 2 N`; the diagonals avoiding the lattice points of even coordinate sum give a 4-cycle
component around every interior even point, hence `K = ((N + 1) ^ 2 + 1) / 2`.
-/


namespace OMA.P_mo_335721

open Classical

open SimpleGraph Finset

section general

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The vertices of a connected component, as a finset. -/
noncomputable def cset (C : G.ConnectedComponent) : Finset W :=
  univ.filter (fun x => G.connectedComponentMk x = C)

lemma mem_cset {C : G.ConnectedComponent} {x : W} :
    x ∈ cset G C ↔ G.connectedComponentMk x = C := by
  simp [cset]

lemma cset_handshake (C : G.ConnectedComponent) :
    ∃ e : ℕ, ∑ x ∈ cset G C, G.degree x = 2 * e ∧ #(cset G C) ≤ e + 1 := by
  refine ⟨#C.toSimpleGraph.edgeFinset, ?_, ?_⟩
  · rw [← C.toSimpleGraph.sum_degrees_eq_twice_card_edges]
    have hdeg : ∀ v : C, C.toSimpleGraph.degree v = G.degree v.1 := by
      intro v
      have hsub : G.neighborSet v.1 ⊆ C.supp := by
        intro w hw
        have hvw : G.Adj v.1 w := hw
        have hv : G.connectedComponentMk v.1 = C := v.2
        show G.connectedComponentMk w = C
        rw [← hv]
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hvw).symm
      have h := degree_induce_of_neighborSet_subset (G := G) (s := C.supp) (v := v) hsub
      convert h using 2 <;> rfl
    simp_rw [hdeg]
    exact Finset.sum_subtype (cset G C) (fun x => by rw [mem_cset]; rfl) (fun x => G.degree x)
  · have h := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
    convert h using 1
    rw [Fintype.card_subtype]
    rfl

lemma deg_lt_card {C : G.ConnectedComponent} {x : W} (hx : x ∈ cset G C) :
    G.degree x + 1 ≤ #(cset G C) := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : insert x (G.neighborFinset x) ⊆ cset G C := by
    intro y hy
    rw [mem_insert] at hy
    rcases hy with rfl | hy
    · exact hx
    · rw [mem_neighborFinset] at hy
      rw [mem_cset] at hx ⊢
      rw [← hx]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj hy).symm
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp)] at this
  exact this

lemma cset_nonempty (C : G.ConnectedComponent) : (cset G C).Nonempty := by
  refine ⟨C.out, ?_⟩
  rw [mem_cset]
  exact C.out_eq

lemma sum_cset (f : W → ℕ) : ∑ C, ∑ x ∈ cset G C, f x = ∑ x, f x :=
  Finset.sum_fiberwise univ G.connectedComponentMk f

lemma reach_mem (Q : Set W) (hQ : ∀ a b, a ∈ Q → G.Adj a b → b ∈ Q) {x y : W}
    (h : G.Reachable x y) (hx : x ∈ Q) : y ∈ Q := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hab p ih => exact ih (hQ _ _ hx hab)

lemma cset_subset (Q : Set W) (hQ : ∀ a b, a ∈ Q → G.Adj a b → b ∈ Q) {x : W} (hx : x ∈ Q) :
    ∀ y ∈ cset G (G.connectedComponentMk x), y ∈ Q := by
  intro y hy
  rw [mem_cset] at hy
  exact reach_mem G Q hQ (ConnectedComponent.exact hy.symm) hx

end general

section board

open OMA.S_mo_335721

variable {N : ℕ}

lemma hSide_eq (i j : Fin N) (b : Bool) : hSide (i, j, b) = ((i : ℕ), (j : ℕ) + b.toNat) := by
  cases b <;> rfl

lemma vSide_eq (d : Fin N × Fin N → Bool) (i j : Fin N) (b : Bool) :
    vSide d (i, j, b) = ((i : ℕ) + (xor (d (i, j)) b).toNat, (j : ℕ)) := by
  cases b <;> cases h : d (i, j) <;> simp [vSide, h]

lemma adj_iff (d : Fin N × Fin N → Bool) (s t : Fin N × Fin N × Bool) :
    (regionGraph N d).Adj s t ↔ s ≠ t ∧ (hSide s = hSide t ∨ vSide d s = vSide d t) := by
  simp only [regionGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, (h | h) | (h | h)⟩
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr h⟩
    · exact ⟨h1, Or.inl h.symm⟩
    · exact ⟨h1, Or.inr h.symm⟩
  · rintro ⟨h1, h⟩
    exact ⟨h1, Or.inl h⟩

/-- Triangles sharing the horizontal side of `t`. -/
noncomputable def hN (t : Fin N × Fin N × Bool) : Finset (Fin N × Fin N × Bool) :=
  univ.filter (fun s => s ≠ t ∧ hSide s = hSide t)

/-- Triangles sharing the vertical side of `t`. -/
noncomputable def vN (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) :
    Finset (Fin N × Fin N × Bool) :=
  univ.filter (fun s => s ≠ t ∧ vSide d s = vSide d t)

lemma same_sides (d : Fin N × Fin N → Bool) {s t : Fin N × Fin N × Bool}
    (h1 : hSide s = hSide t) (h2 : vSide d s = vSide d t) : s = t := by
  obtain ⟨i, j, b⟩ := s
  obtain ⟨i', j', b'⟩ := t
  rw [hSide_eq, hSide_eq] at h1
  rw [vSide_eq, vSide_eq] at h2
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨hi, hj⟩ := h1
  have hi' : i = i' := Fin.ext hi
  have hj' : j = j' := Fin.ext h2.2
  subst hi' hj'
  have : b = b' := by cases b <;> cases b' <;> simp_all
  subst this
  rfl

lemma nbr_eq (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) :
    (regionGraph N d).neighborFinset t = hN t ∪ vN d t := by
  ext s
  simp only [mem_neighborFinset, adj_iff, hN, vN, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h | h⟩
    · exact Or.inl ⟨Ne.symm h1, h.symm⟩
    · exact Or.inr ⟨Ne.symm h1, h.symm⟩
  · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
    · exact ⟨Ne.symm h1, Or.inl h.symm⟩
    · exact ⟨Ne.symm h1, Or.inr h.symm⟩

lemma hN_vN_disj (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) :
    Disjoint (hN t) (vN d t) := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  simp only [hN, vN, mem_filter, mem_univ, true_and] at hs hs'
  exact hs.1 (same_sides d hs.2 hs'.2)

lemma hN_sub {t s s' : Fin N × Fin N × Bool} (hs : s ∈ hN t) (hs' : s' ∈ hN t) : s = s' := by
  obtain ⟨i, j, b⟩ := t
  obtain ⟨i1, j1, b1⟩ := s
  obtain ⟨i2, j2, b2⟩ := s'
  simp only [hN, mem_filter, mem_univ, true_and, hSide_eq, Prod.mk.injEq, ne_eq] at hs hs'
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨hs1', hs2', hs3'⟩ := hs'
  simp only [Prod.mk.injEq, Fin.ext_iff] at hs1 hs1' ⊢
  cases b <;> cases b1 <;> cases b2 <;> simp at hs3 hs3' hs1 hs1' ⊢ <;> omega

lemma vN_sub (d : Fin N × Fin N → Bool) {t s s' : Fin N × Fin N × Bool} (hs : s ∈ vN d t)
    (hs' : s' ∈ vN d t) : s = s' := by
  obtain ⟨i, j, b⟩ := t
  obtain ⟨i1, j1, b1⟩ := s
  obtain ⟨i2, j2, b2⟩ := s'
  simp only [vN, mem_filter, mem_univ, true_and, vSide_eq, Prod.mk.injEq, ne_eq] at hs hs'
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨hs1', hs2', hs3'⟩ := hs'
  have e1 : j1 = j := Fin.ext hs3
  have e2 : j2 = j := Fin.ext hs3'
  subst j1 j2
  have key : ∀ (b' : Bool), (i : ℕ) + (xor (d (i, j)) b').toNat =
      (i : ℕ) + (xor (d (i, j)) b).toNat → b' = b := by
    intro b' h
    cases hd : d (i, j) <;> cases b' <;> cases b <;> simp_all
  have n1 : (i1 : ℕ) ≠ i := by
    intro h
    have h' : i1 = i := Fin.ext h
    subst i1
    exact hs1 ⟨rfl, rfl, key b1 hs2⟩
  have n2 : (i2 : ℕ) ≠ i := by
    intro h
    have h' : i2 = i := Fin.ext h
    subst i2
    exact hs1' ⟨rfl, rfl, key b2 hs2'⟩
  have t1 := Bool.toNat_le (xor (d (i1, j)) b1)
  have t2 := Bool.toNat_le (xor (d (i2, j)) b2)
  have t0 := Bool.toNat_le (xor (d (i, j)) b)
  have hx : (xor (d (i1, j)) b1).toNat = (xor (d (i2, j)) b2).toNat := by omega
  have hi : i2 = i1 := Fin.ext (by omega)
  subst i2
  have hb : b1 = b2 := by
    cases hd : d (i1, j) <;> cases b1 <;> cases b2 <;> simp_all
  subst hb
  rfl

/-- The horizontal side of `t` lies on the boundary of the board. -/
def hBnd (t : Fin N × Fin N × Bool) : Prop := (hSide t).2 = 0 ∨ (hSide t).2 = N

/-- The vertical side of `t` lies on the boundary of the board. -/
def vBnd (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) : Prop :=
  (vSide d t).1 = 0 ∨ (vSide d t).1 = N

lemma hN_card (t : Fin N × Fin N × Bool) : #(hN t) = if hBnd t then 0 else 1 := by
  obtain ⟨i, j, b⟩ := t
  have hj := j.isLt
  by_cases hb : hBnd (i, j, b)
  · rw [if_pos hb, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨i1, j1, b1⟩ := s
    have hj1 := j1.isLt
    simp only [hN, mem_filter, mem_univ, true_and, hSide_eq, Prod.mk.injEq, ne_eq,
      Fin.ext_iff] at hs
    simp only [hBnd, hSide_eq] at hb
    cases b <;> cases b1 <;> simp at hs hb <;> omega
  · rw [if_neg hb]
    simp only [hBnd, hSide_eq, not_or] at hb
    have hex : ∃ s, s ∈ hN (i, j, b) := by
      cases b
      · refine ⟨(i, ⟨(j : ℕ) - 1, by omega⟩, true), ?_⟩
        simp only [hN, mem_filter, mem_univ, true_and, hSide_eq, ne_eq, Prod.mk.injEq]
        simp at hb
        refine ⟨by simp, ?_⟩
        simp
        omega
      · refine ⟨(i, ⟨(j : ℕ) + 1, by simp at hb; omega⟩, false), ?_⟩
        simp only [hN, mem_filter, mem_univ, true_and, hSide_eq, ne_eq, Prod.mk.injEq]
        refine ⟨by simp, ?_⟩
        simp
    obtain ⟨s, hs⟩ := hex
    rw [Finset.card_eq_one]
    exact ⟨s, Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun s' hs' => hN_sub hs' hs⟩⟩

lemma vN_card (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) :
    #(vN d t) = if vBnd d t then 0 else 1 := by
  obtain ⟨i, j, b⟩ := t
  have hi := i.isLt
  by_cases hb : vBnd d (i, j, b)
  · rw [if_pos hb, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨i1, j1, b1⟩ := s
    have hi1 := i1.isLt
    simp only [vN, mem_filter, mem_univ, true_and, vSide_eq, Prod.mk.injEq, ne_eq] at hs
    simp only [vBnd, vSide_eq] at hb
    obtain ⟨hs1, hs2, hs3⟩ := hs
    have e1 : j1 = j := Fin.ext hs3
    subst j1
    have t1 := Bool.toNat_le (xor (d (i1, j)) b1)
    have t0 := Bool.toNat_le (xor (d (i, j)) b)
    have hi' : i1 = i := Fin.ext (by omega)
    subst i1
    apply hs1
    refine ⟨rfl, rfl, ?_⟩
    cases hd : d (i, j) <;> cases b1 <;> cases b <;> simp_all
  · rw [if_neg hb]
    simp only [vBnd, vSide_eq, not_or] at hb
    have hex : ∃ s, s ∈ vN d (i, j, b) := by
      cases hx : xor (d (i, j)) b
      · -- the vertical side is the left side `x = i`, shared with the square to the left
        rw [hx] at hb
        simp only [Bool.toNat_false, add_zero] at hb
        refine ⟨(⟨(i : ℕ) - 1, by omega⟩, j, !d (⟨(i : ℕ) - 1, by omega⟩, j)), ?_⟩
        simp only [vN, mem_filter, mem_univ, true_and, vSide_eq, hx]
        constructor
        · intro h
          have := congrArg (fun p => (p.1 : ℕ)) h
          simp at this <;> omega
        · simp <;> omega
      · -- the vertical side is the right side `x = i + 1`, shared with the square to the right
        rw [hx] at hb
        simp only [Bool.toNat_true] at hb
        refine ⟨(⟨(i : ℕ) + 1, by omega⟩, j, d (⟨(i : ℕ) + 1, by omega⟩, j)), ?_⟩
        simp only [vN, mem_filter, mem_univ, true_and, vSide_eq, hx]
        constructor
        · intro h
          have := congrArg (fun p => (p.1 : ℕ)) h
          simp at this <;> omega
        · simp
    obtain ⟨s, hs⟩ := hex
    rw [Finset.card_eq_one]
    exact ⟨s, Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun s' hs' => vN_sub d hs' hs⟩⟩

/-- The number of sides of `t` on the boundary of the board. -/
noncomputable def bnd (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) : ℕ :=
  (if hBnd t then 1 else 0) + (if vBnd d t then 1 else 0)

lemma deg_add_bnd (d : Fin N × Fin N → Bool) (t : Fin N × Fin N × Bool) :
    (regionGraph N d).degree t + bnd d t = 2 := by
  rw [← card_neighborFinset_eq_degree, nbr_eq, card_union_of_disjoint (hN_vN_disj d t),
    hN_card, vN_card, bnd]
  split_ifs <;> rfl

end board

end OMA.P_mo_335721

namespace OMA.P_mo_335721

open Classical

open SimpleGraph Finset OMA.S_mo_335721

variable {N : ℕ}

lemma mem_cset_of_adj {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {C : G.ConnectedComponent}
    {x y : W} (hx : x ∈ cset G C) (h : G.Adj x y) : y ∈ cset G C := by
  rw [mem_cset] at hx ⊢
  rw [← hx]
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm

lemma adj_of_hN (d : Fin N × Fin N → Bool) {s t : Fin N × Fin N × Bool} (hs : s ∈ hN t) :
    (regionGraph N d).Adj t s := by
  rw [← mem_neighborFinset, nbr_eq]
  exact mem_union_left _ hs

lemma adj_of_vN (d : Fin N × Fin N → Bool) {s t : Fin N × Fin N × Bool} (hs : s ∈ vN d t) :
    (regionGraph N d).Adj t s := by
  rw [← mem_neighborFinset, nbr_eq]
  exact mem_union_right _ hs

lemma hN_geom {s t : Fin N × Fin N × Bool} (hs : s ∈ hN t) : s.1 = t.1 ∧ s.2.1 ≠ t.2.1 := by
  obtain ⟨i, j, b⟩ := t
  obtain ⟨i1, j1, b1⟩ := s
  simp only [hN, mem_filter, mem_univ, true_and, hSide_eq, Prod.mk.injEq, ne_eq] at hs
  obtain ⟨hs1, hs2, hs3⟩ := hs
  refine ⟨Fin.ext hs2, ?_⟩
  intro h
  apply hs1
  refine ⟨Fin.ext hs2, h, ?_⟩
  have : (j1 : ℕ) = j := congrArg Fin.val h
  cases b <;> cases b1 <;> simp_all

lemma vN_geom (d : Fin N × Fin N → Bool) {s t : Fin N × Fin N × Bool} (hs : s ∈ vN d t) :
    s.2.1 = t.2.1 ∧ s.1 ≠ t.1 := by
  obtain ⟨i, j, b⟩ := t
  obtain ⟨i1, j1, b1⟩ := s
  simp only [vN, mem_filter, mem_univ, true_and, vSide_eq, Prod.mk.injEq, ne_eq] at hs
  obtain ⟨hs1, hs2, hs3⟩ := hs
  have e1 : j1 = j := Fin.ext hs3
  subst j1
  refine ⟨rfl, ?_⟩
  intro h
  have h' : i1 = i := h
  subst i1
  apply hs1
  refine ⟨rfl, rfl, ?_⟩
  cases hd : d (i, j) <;> cases b1 <;> cases b <;> simp_all

lemma exists_hN {t : Fin N × Fin N × Bool} (h : ¬ hBnd t) : ∃ s, s ∈ hN t := by
  have hc := hN_card t
  rw [if_neg h] at hc
  obtain ⟨s, hs⟩ := (Finset.card_pos (s := hN t)).mp (by omega)
  exact ⟨s, hs⟩

lemma exists_vN (d : Fin N × Fin N → Bool) {t : Fin N × Fin N × Bool} (h : ¬ vBnd d t) :
    ∃ s, s ∈ vN d t := by
  have hc := vN_card d t
  rw [if_neg h] at hc
  obtain ⟨s, hs⟩ := (Finset.card_pos (s := vN d t)).mp (by omega)
  exact ⟨s, hs⟩

lemma not_bnd_of_zero (d : Fin N × Fin N → Bool) {t : Fin N × Fin N × Bool} (h : bnd d t = 0) :
    ¬ hBnd t ∧ ¬ vBnd d t := by
  unfold bnd at h
  constructor
  · intro h1
    rw [if_pos h1] at h
    omega
  · intro h1
    rw [if_pos h1] at h
    omega

lemma card_V : Fintype.card (Fin N × Fin N × Bool) = 2 * N ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- `1` for the first and for the last index of `Fin N`. -/
def ends (N k : ℕ) : ℕ := (if k = 0 then 1 else 0) + (if k + 1 = N then 1 else 0)

lemma sum_ends (hN : 0 < N) : ∑ k : Fin N, ends N k = 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ends N k) N]
  unfold ends
  rw [sum_add_distrib]
  have h2 : ∀ k ∈ range N, (if k + 1 = N then 1 else 0) = (if k = N - 1 then 1 else 0) := by
    intro k hk
    rw [mem_range] at hk
    apply if_congr _ rfl rfl
    omega
  rw [sum_congr rfl h2]
  rw [sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  rw [if_pos hN, if_pos (by omega)]

lemma pair_bnd (d : Fin N × Fin N → Bool) (i j : Fin N) :
    bnd d (i, j, true) + bnd d (i, j, false) = ends N j + ends N i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold bnd hBnd vBnd ends
  simp only [hSide_eq, vSide_eq, Bool.toNat_true, Bool.toNat_false]
  cases d (i, j) <;> simp <;> split_ifs <;> omega

lemma sum_bnd (hN : 0 < N) (d : Fin N × Fin N → Bool) : ∑ t, bnd d t = 4 * N := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, pair_bnd, sum_add_distrib, sum_ends hN,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, sum_ends hN]
  ring

lemma comp_B (d : Fin N × Fin N → Bool) (C : (regionGraph N d).ConnectedComponent) :
    ∑ x ∈ cset (regionGraph N d) C, bnd d x ≤ 2 ∧
      ∃ r, ∑ x ∈ cset (regionGraph N d) C, bnd d x = 2 * r := by
  obtain ⟨e, he, hle⟩ := cset_handshake (regionGraph N d) C
  have hsum : ∑ x ∈ cset (regionGraph N d) C, (regionGraph N d).degree x +
      ∑ x ∈ cset (regionGraph N d) C, bnd d x = 2 * #(cset (regionGraph N d) C) := by
    rw [← sum_add_distrib]
    simp_rw [deg_add_bnd]
    rw [sum_const, smul_eq_mul, mul_comm]
  constructor
  · omega
  · exact ⟨#(cset (regionGraph N d) C) - e, by omega⟩

lemma numRegions_eq (d : Fin N × Fin N → Bool) :
    numRegions N d = Fintype.card (regionGraph N d).ConnectedComponent :=
  Nat.card_eq_fintype_card

lemma sum_B (hN : 0 < N) (d : Fin N × Fin N → Bool) :
    ∑ C, ∑ x ∈ cset (regionGraph N d) C, bnd d x = 4 * N := by
  rw [sum_cset, sum_bnd hN]

/-- The lower bound `2 N ≤ K` (the argument of Andreas Blass). -/
theorem lower (hN : 0 < N) (d : Fin N × Fin N → Bool) : 2 * N ≤ numRegions N d := by
  rw [numRegions_eq]
  have h1 := sum_B hN d
  have h2 : ∑ C, ∑ x ∈ cset (regionGraph N d) C, bnd d x ≤
      ∑ _C : (regionGraph N d).ConnectedComponent, 2 :=
    sum_le_sum (fun C _ => (comp_B d C).1)
  rw [sum_const, card_univ, smul_eq_mul] at h2
  omega

lemma four_of_all_zero (d : Fin N × Fin N → Bool) (C : (regionGraph N d).ConnectedComponent)
    (hall : ∀ x ∈ cset (regionGraph N d) C, bnd d x = 0) : 4 ≤ #(cset (regionGraph N d) C) := by
  obtain ⟨x, hx⟩ := cset_nonempty (regionGraph N d) C
  obtain ⟨hxh, hxv⟩ := not_bnd_of_zero d (hall x hx)
  obtain ⟨h, hh⟩ := exists_hN hxh
  obtain ⟨v, hv⟩ := exists_vN d hxv
  have hvC : v ∈ cset (regionGraph N d) C := mem_cset_of_adj _ hx (adj_of_vN d hv)
  have hhC : h ∈ cset (regionGraph N d) C := mem_cset_of_adj _ hx (adj_of_hN d hh)
  obtain ⟨hvh, _⟩ := not_bnd_of_zero d (hall v hvC)
  obtain ⟨w, hw⟩ := exists_hN hvh
  have hwC : w ∈ cset (regionGraph N d) C := mem_cset_of_adj _ hvC (adj_of_hN d hw)
  obtain ⟨gh1, gh2⟩ := hN_geom hh
  obtain ⟨gv1, gv2⟩ := vN_geom d hv
  obtain ⟨gw1, gw2⟩ := hN_geom hw
  have hsub : ({x, h, v, w} : Finset _) ⊆ cset (regionGraph N d) C := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hcard : #({x, h, v, w} : Finset (Fin N × Fin N × Bool)) = 4 := by
    have n1 : x ≠ h := fun e => gh2 (by rw [e])
    have n2 : x ≠ v := fun e => gv2 (by rw [e])
    have n3 : x ≠ w := fun e => gv2 (by rw [← gw1, e])
    have n4 : h ≠ v := fun e => gv2 (by rw [← e, gh1])
    have n5 : h ≠ w := fun e => gv2 (by rw [← gw1, ← e, gh1])
    have n6 : v ≠ w := fun e => gw2 (by rw [e])
    rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [n4, n5]),
      card_pair n6]
  have := card_le_card hsub
  omega

lemma comp_four (d : Fin N × Fin N → Bool) (C : (regionGraph N d).ConnectedComponent) :
    4 ≤ #(cset (regionGraph N d) C) + ∑ x ∈ cset (regionGraph N d) C, bnd d x +
      (if #(cset (regionGraph N d) C) = 1 then 1 else 0) := by
  by_cases hall : ∀ x ∈ cset (regionGraph N d) C, bnd d x = 0
  · have := four_of_all_zero d C hall
    omega
  · push_neg at hall
    obtain ⟨x, hx, hbx⟩ := hall
    have hB1 : 1 ≤ ∑ y ∈ cset (regionGraph N d) C, bnd d y :=
      le_trans (Nat.one_le_iff_ne_zero.mpr hbx) (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    have hc := deg_lt_card (regionGraph N d) hx
    have hlow : #(cset (regionGraph N d) C) * (3 - #(cset (regionGraph N d) C)) ≤
        ∑ y ∈ cset (regionGraph N d) C, bnd d y := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro y hy
      have h1 := deg_lt_card (regionGraph N d) hy
      have h2 := deg_add_bnd d y
      omega
    rcases (show #(cset (regionGraph N d) C) = 1 ∨ #(cset (regionGraph N d) C) = 2 ∨
        3 ≤ #(cset (regionGraph N d) C) by omega) with h | h | h
    · rw [h] at hlow ⊢
      norm_num at hlow ⊢
      omega
    · rw [h] at hlow ⊢
      norm_num at hlow ⊢
      omega
    · rw [if_neg (by omega)]
      omega

lemma corners_card (d : Fin N × Fin N → Bool) :
    #(univ.filter (fun t : Fin N × Fin N × Bool => hBnd t ∧ vBnd d t)) ≤ 4 := by
  have h := card_le_card_of_injOn (s := univ.filter (fun t : Fin N × Fin N × Bool =>
      hBnd t ∧ vBnd d t)) (t := (univ : Finset (Bool × Bool)))
    (fun t => (decide ((t.1 : ℕ) = 0), t.2.2)) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  · simpa using h
  · intro s hs t ht hst
    obtain ⟨i, j, b⟩ := s
    obtain ⟨i', j', b'⟩ := t
    rw [mem_coe, mem_filter] at hs ht
    obtain ⟨-, hs⟩ := hs
    obtain ⟨-, ht⟩ := ht
    simp only [hBnd, vBnd, hSide_eq, vSide_eq] at hs ht
    simp only [Prod.mk.injEq] at hst
    obtain ⟨h1, h2⟩ := hst
    subst h2
    have hi := i.isLt
    have hi' := i'.isLt
    have hj := j.isLt
    have hj' := j'.isLt
    have x1 := Bool.toNat_le (xor (d (i, j)) b)
    have x2 := Bool.toNat_le (xor (d (i', j')) b)
    have hii : (i : ℕ) = i' := by
      by_cases hz : (i : ℕ) = 0
      · have : (i' : ℕ) = 0 := by simpa [hz] using h1.symm
        omega
      · have : (i' : ℕ) ≠ 0 := by simpa [hz] using h1.symm
        omega
    have hjj : (j : ℕ) = j' := by cases b <;> simp at hs ht <;> omega
    have e1 : i' = i := (Fin.ext hii).symm
    have e2 : j' = j := (Fin.ext hjj).symm
    subst i' j'
    rfl

lemma singletons_le (d : Fin N × Fin N → Bool) :
    #(univ.filter (fun C : (regionGraph N d).ConnectedComponent =>
      #(cset (regionGraph N d) C) = 1)) ≤ 4 := by
  refine le_trans (card_le_card (t := (univ.filter (fun t : Fin N × Fin N × Bool =>
    hBnd t ∧ vBnd d t)).image (regionGraph N d).connectedComponentMk) ?_)
    (le_trans card_image_le (corners_card d))
  intro C hC
  simp only [mem_filter, mem_univ, true_and] at hC
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC
  have hxC : x ∈ cset (regionGraph N d) C := by rw [hx]; exact mem_singleton_self x
  have h1 := deg_lt_card (regionGraph N d) hxC
  have h2 := deg_add_bnd d x
  rw [hC] at h1
  simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨x, ?_, (mem_cset _).mp hxC⟩
  unfold bnd at h2
  constructor
  · by_contra hn
    rw [if_neg hn] at h2
    split_ifs at h2 <;> omega
  · by_contra hn
    rw [if_neg hn] at h2
    split_ifs at h2 <;> omega

/-- The upper bound `K ≤ ((N + 1) ^ 2 + 1) / 2`. -/
theorem upper (hN : 0 < N) (d : Fin N × Fin N → Bool) :
    numRegions N d ≤ ((N + 1) ^ 2 + 1) / 2 := by
  rw [numRegions_eq]
  have h4 : ∑ _C : (regionGraph N d).ConnectedComponent, 4 ≤
      ∑ C, (#(cset (regionGraph N d) C) + ∑ x ∈ cset (regionGraph N d) C, bnd d x +
        (if #(cset (regionGraph N d) C) = 1 then 1 else 0)) :=
    sum_le_sum (fun C _ => comp_four d C)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_B hN d,
    sum_boole] at h4
  have hA : ∑ C, #(cset (regionGraph N d) C) = 2 * N ^ 2 := by
    have := sum_cset (regionGraph N d) (fun _ => 1)
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at this
    rw [this, card_V]
  rw [hA] at h4
  have hS := singletons_le d
  simp only [Nat.cast_id] at h4
  have e : (N + 1) ^ 2 + 1 = N ^ 2 + 2 * N + 2 := by ring
  rw [e]
  generalize N ^ 2 = M at *
  omega

end OMA.P_mo_335721

namespace OMA.P_mo_335721

open Classical

open SimpleGraph Finset OMA.S_mo_335721

variable {N : ℕ}

/-! ### The minimum: all diagonals rising -/

/-- All diagonals parallel (rising). -/
def par (N : ℕ) : Fin N × Fin N → Bool := fun _ => true

lemma par_has_bnd (C : (regionGraph N (par N)).ConnectedComponent) :
    ∃ x ∈ cset (regionGraph N (par N)) C, bnd (par N) x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  set L := (cset (regionGraph N (par N)) C).filter (fun x => x.2.2 = false) with hL
  have hLne : L.Nonempty := by
    obtain ⟨x, hx⟩ := cset_nonempty (regionGraph N (par N)) C
    obtain ⟨i, j, b⟩ := x
    cases b
    · exact ⟨(i, j, false), mem_filter.mpr ⟨hx, rfl⟩⟩
    · obtain ⟨hh, _⟩ := not_bnd_of_zero (par N) (hcon _ hx)
      simp only [hBnd, hSide_eq, Bool.toNat_true, not_or] at hh
      have hj : (j : ℕ) + 1 < N := by have := j.isLt; omega
      have hadj : (regionGraph N (par N)).Adj (i, j, true) (i, ⟨(j : ℕ) + 1, hj⟩, false) := by
        rw [adj_iff]
        refine ⟨by simp, Or.inl ?_⟩
        simp [hSide_eq]
      exact ⟨_, mem_filter.mpr ⟨mem_cset_of_adj (regionGraph N (par N)) hx hadj, rfl⟩⟩
  obtain ⟨x, hxL, hmax⟩ := L.exists_max_image (fun x => (x.1 : ℕ)) hLne
  obtain ⟨i, j, b⟩ := x
  have hxC : (i, j, b) ∈ cset (regionGraph N (par N)) C := (mem_filter.mp hxL).1
  have hb : b = false := (mem_filter.mp hxL).2
  subst hb
  obtain ⟨_, hv⟩ := not_bnd_of_zero (par N) (hcon _ hxC)
  simp only [vBnd, vSide_eq, par, Bool.true_xor, Bool.not_false, Bool.toNat_true, not_or] at hv
  have hi : (i : ℕ) + 1 < N := by have := i.isLt; omega
  have hadj1 : (regionGraph N (par N)).Adj (i, j, false) (⟨(i : ℕ) + 1, hi⟩, j, true) := by
    rw [adj_iff]
    refine ⟨by simp [Fin.ext_iff], Or.inr ?_⟩
    simp [vSide_eq, par]
  have hyC := mem_cset_of_adj (regionGraph N (par N)) hxC hadj1
  obtain ⟨hh, _⟩ := not_bnd_of_zero (par N) (hcon _ hyC)
  simp only [hBnd, hSide_eq, Bool.toNat_true, not_or] at hh
  have hj : (j : ℕ) + 1 < N := by have := j.isLt; omega
  have hadj2 : (regionGraph N (par N)).Adj (⟨(i : ℕ) + 1, hi⟩, j, true) (⟨(i : ℕ) + 1, hi⟩, ⟨(j : ℕ) + 1, hj⟩, false) := by
    rw [adj_iff]
    refine ⟨by simp, Or.inl ?_⟩
    simp [hSide_eq]
  have hzC := mem_cset_of_adj (regionGraph N (par N)) hyC hadj2
  have hzL : (⟨(i : ℕ) + 1, hi⟩, ⟨(j : ℕ) + 1, hj⟩, false) ∈ L := mem_filter.mpr ⟨hzC, rfl⟩
  have := hmax _ hzL
  simp at this

theorem par_le (hN : 0 < N) : numRegions N (par N) ≤ 2 * N := by
  rw [numRegions_eq]
  have hB2 : ∀ C : (regionGraph N (par N)).ConnectedComponent,
      ∑ x ∈ cset (regionGraph N (par N)) C, bnd (par N) x = 2 := by
    intro C
    obtain ⟨hle, r, hr⟩ := comp_B (par N) C
    obtain ⟨x, hx, hbx⟩ := par_has_bnd C
    have : 1 ≤ ∑ y ∈ cset (regionGraph N (par N)) C, bnd (par N) y :=
      le_trans (Nat.one_le_iff_ne_zero.mpr hbx) (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    omega
  have h1 := sum_B hN (par N)
  rw [sum_congr rfl (fun C _ => hB2 C), sum_const, card_univ, smul_eq_mul] at h1
  omega

/-! ### The maximum: diagonals avoiding the lattice points with even coordinate sum -/

/-- The diagonal of square `(i, j)` joins the two corners with odd coordinate sum. -/
def chk (N : ℕ) : Fin N × Fin N → Bool := fun c => decide (((c.1 : ℕ) + (c.2 : ℕ)) % 2 = 1)

lemma vSide_chk (i j : Fin N) (c : Bool) :
    vSide (chk N) (i, j, c) =
      ((i : ℕ) + (if c then 1 - ((i : ℕ) + (j : ℕ)) % 2 else ((i : ℕ) + (j : ℕ)) % 2), (j : ℕ)) := by
  rw [vSide_eq]
  simp only [chk]
  rcases Nat.mod_two_eq_zero_or_one ((i : ℕ) + (j : ℕ)) with h | h <;> cases c <;> simp [h]

/-- The four triangles with right-angle corner at the lattice point `(a, b)`. -/
def Q (a b : ℕ) : Set (Fin N × Fin N × Bool) := {y |
  ((y.1 : ℕ) = a ∧ (y.2.1 : ℕ) = b ∧ y.2.2 = false) ∨
  ((y.1 : ℕ) + 1 = a ∧ (y.2.1 : ℕ) = b ∧ y.2.2 = false) ∨
  ((y.1 : ℕ) + 1 = a ∧ (y.2.1 : ℕ) + 1 = b ∧ y.2.2 = true) ∨
  ((y.1 : ℕ) = a ∧ (y.2.1 : ℕ) + 1 = b ∧ y.2.2 = true)}

lemma Q_closed {a b : ℕ} (hab : (a + b) % 2 = 0) :
    ∀ y z, y ∈ (Q a b : Set (Fin N × Fin N × Bool)) → (regionGraph N (chk N)).Adj y z →
      z ∈ (Q a b : Set (Fin N × Fin N × Bool)) := by
  intro y z hy hadj
  obtain ⟨i, j, c⟩ := y
  obtain ⟨i', j', c'⟩ := z
  rw [adj_iff] at hadj
  obtain ⟨hne, hs⟩ := hadj
  have hne' : ¬((i : ℕ) = i' ∧ (j : ℕ) = j' ∧ c = c') := by
    rintro ⟨h1, h2, h3⟩
    apply hne
    rw [Fin.ext h1, Fin.ext h2, h3]
  simp only [hSide_eq, vSide_chk, Prod.mk.injEq] at hs
  simp only [Q, Set.mem_setOf_eq] at hy ⊢
  cases c <;> cases c' <;> simp at hs hy hne' ⊢ <;> omega

lemma Q_bnd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haN : a < N) (hbN : b < N)
    (hab : (a + b) % 2 = 0) :
    ∀ y ∈ (Q a b : Set (Fin N × Fin N × Bool)), bnd (chk N) y = 0 := by
  intro y hy
  obtain ⟨i, j, c⟩ := y
  simp only [Q, Set.mem_setOf_eq] at hy
  unfold bnd hBnd vBnd
  rw [hSide_eq, vSide_chk]
  cases c <;> simp at hy ⊢ <;> omega

/-- Index set for the lattice points `(a, b)` with `1 ≤ a, b ≤ N - 1` and `a + b` even: odd-odd
points `(2u + 1, 2v + 1)` and even-even points `(2u + 2, 2v + 2)`. -/
abbrev Idx (N : ℕ) := (Fin (N / 2) × Fin (N / 2)) ⊕ (Fin ((N - 1) / 2) × Fin ((N - 1) / 2))

/-- The lattice point of an index. -/
def pt : Idx N → ℕ × ℕ
  | Sum.inl (u, v) => (2 * u + 1, 2 * v + 1)
  | Sum.inr (u, v) => (2 * u + 2, 2 * v + 2)

lemma pt_props (ι : Idx N) : 1 ≤ (pt ι).1 ∧ 1 ≤ (pt ι).2 ∧ (pt ι).1 < N ∧ (pt ι).2 < N ∧
    ((pt ι).1 + (pt ι).2) % 2 = 0 := by
  rcases ι with ⟨u, v⟩ | ⟨u, v⟩
  · have hu := u.isLt
    have hv := v.isLt
    simp only [pt]
    omega
  · have hu := u.isLt
    have hv := v.isLt
    simp only [pt]
    omega

lemma pt_inj : Function.Injective (pt : Idx N → ℕ × ℕ) := by
  intro ι ι' h
  rcases ι with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases ι' with ⟨u', v'⟩ | ⟨u', v'⟩ <;>
    simp only [pt, Prod.mk.injEq] at h
  · rw [Fin.ext (by omega : (u : ℕ) = u'), Fin.ext (by omega : (v : ℕ) = v')]
  · omega
  · omega
  · rw [Fin.ext (by omega : (u : ℕ) = u'), Fin.ext (by omega : (v : ℕ) = v')]

/-- The lower triangle of the square whose lower-left corner is the point of an index. -/
def tri (ι : Idx N) : Fin N × Fin N × Bool :=
  (⟨(pt ι).1, (pt_props ι).2.2.1⟩, ⟨(pt ι).2, (pt_props ι).2.2.2.1⟩, false)

lemma tri_Q (ι : Idx N) : tri ι ∈ (Q (pt ι).1 (pt ι).2 : Set (Fin N × Fin N × Bool)) := by
  simp [Q, tri]

lemma cset_tri_Q (ι : Idx N) :
    ∀ y ∈ cset (regionGraph N (chk N)) ((regionGraph N (chk N)).connectedComponentMk (tri ι)),
      y ∈ (Q (pt ι).1 (pt ι).2 : Set (Fin N × Fin N × Bool)) :=
  cset_subset (regionGraph N (chk N)) _ (Q_closed (pt_props ι).2.2.2.2) (tri_Q ι)

lemma B_tri (ι : Idx N) :
    ∑ y ∈ cset (regionGraph N (chk N)) ((regionGraph N (chk N)).connectedComponentMk (tri ι)),
      bnd (chk N) y = 0 := by
  apply sum_eq_zero
  intro y hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := pt_props ι
  exact Q_bnd h1 h2 h3 h4 h5 y (cset_tri_Q ι y hy)

lemma tri_inj {ι ι' : Idx N}
    (h : (regionGraph N (chk N)).connectedComponentMk (tri ι) =
      (regionGraph N (chk N)).connectedComponentMk (tri ι')) : ι = ι' := by
  have hmem : tri ι' ∈ cset (regionGraph N (chk N))
      ((regionGraph N (chk N)).connectedComponentMk (tri ι)) := by
    rw [mem_cset, h]
  have hq := cset_tri_Q ι _ hmem
  have p1 := pt_props ι
  have p2 := pt_props ι'
  simp only [Q, Set.mem_setOf_eq, tri] at hq
  apply pt_inj
  simp at hq
  ext <;> omega

lemma card_Idx : Fintype.card (Idx N) = (N / 2) ^ 2 + ((N - 1) / 2) ^ 2 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, sq]

lemma count_arith (hN : 0 < N) : ((N + 1) ^ 2 + 1) / 2 ≤ 2 * N + ((N / 2) ^ 2 + ((N - 1) / 2) ^ 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (m + 1) / 2 = m + 1 := by omega
    have e2 : (2 * (m + 1) - 1) / 2 = m := by omega
    rw [e1, e2]
    have e3 : (2 * (m + 1) + 1) ^ 2 + 1 = 2 * (2 * (m * m) + 6 * m + 5) := by ring
    rw [e3, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : (2 * k + 1 - 1) / 2 = k := by omega
    rw [e1, e2]
    have e3 : (2 * k + 1 + 1) ^ 2 + 1 = 2 * (2 * (k * k) + 4 * k + 2) + 1 := by ring
    rw [e3]
    have e4 : (2 * (2 * (k * k) + 4 * k + 2) + 1) / 2 = 2 * (k * k) + 4 * k + 2 := by omega
    rw [e4]
    nlinarith

theorem chk_ge (hN : 0 < N) : ((N + 1) ^ 2 + 1) / 2 ≤ numRegions N (chk N) := by
  rw [numRegions_eq]
  set G := regionGraph N (chk N) with hG
  set B : G.ConnectedComponent → ℕ := fun C => ∑ x ∈ cset G C, bnd (chk N) x with hB
  -- components touching the boundary: at least `2 N`
  have hpos : 4 * N ≤ 2 * #(univ.filter (fun C : G.ConnectedComponent => ¬ B C = 0)) := by
    have h1 := sum_B hN (chk N)
    have h2 : ∑ C : G.ConnectedComponent, B C ≤
        ∑ C : G.ConnectedComponent, (if B C = 0 then 0 else 2) := by
      apply sum_le_sum
      intro C _
      split_ifs with hc
      · rw [hc]
      · exact (comp_B (chk N) C).1
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at h2
    have h3 : ∑ C : G.ConnectedComponent, B C = 4 * N := h1
    omega
  -- components inside the board: at least one per index
  have hzero : Fintype.card (Idx N) ≤ #(univ.filter (fun C : G.ConnectedComponent => B C = 0)) := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun ι => G.connectedComponentMk (tri ι))
    · intro ι _
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact B_tri ι
    · intro ι _ ι' _ h
      exact tri_inj h
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset G.ConnectedComponent)) (fun C => B C = 0)
  rw [card_univ] at hsplit
  have := count_arith hN
  rw [card_Idx] at hzero
  omega

end OMA.P_mo_335721

theorem OMA.solution : type_of% @OMA.S_mo_335721.main := by
  intro N hN
  refine ⟨⟨⟨OMA.P_mo_335721.par N, ?_⟩, ?_⟩, ⟨⟨OMA.P_mo_335721.chk N, ?_⟩, ?_⟩⟩
  · exact le_antisymm (OMA.P_mo_335721.par_le hN) (OMA.P_mo_335721.lower hN _)
  · rintro _ ⟨d, rfl⟩
    exact OMA.P_mo_335721.lower hN d
  · exact le_antisymm (OMA.P_mo_335721.upper hN _) (OMA.P_mo_335721.chk_ge hN)
  · rintro _ ⟨d, rfl⟩
    exact OMA.P_mo_335721.upper hN d
