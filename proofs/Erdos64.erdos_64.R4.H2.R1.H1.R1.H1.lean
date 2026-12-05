import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1

/-!
# Proof of Erdos64.erdos_64.R4.H2.R1.H1.R1.H1 (Vertex-transitive bipartite girth-6 cubic branch)

Every connected cubic vertex-transitive bipartite {C4, C8}-free graph containing a 6-cycle
contains a simple cycle of length 2^k for some k >= 2.

Proof outline:
1. Collar independence and 2-path uniqueness: Using vertex-transitivity together with the
   6-spoke collar property (at most one antipodal chord, external spoke degree <= 1), no
   6-cycle can have an antipodal spoke chord; hence every collar is an independent set, and
   any two 6-cycles sharing a 2-path coincide.
2. Constant local hexagon multiplicity t in {1, 2, 3}: Since every vertex lies on a 6-cycle
   and has degree 3, each vertex lies in t in {1, 2, 3} distinct 6-cycles (one per participating
   pair of incident edges), with t constant across all vertices by vertex-transitivity.
3. Case t = 3: Every 2-path extends uniquely to a 6-cycle. Four adjacent 6-cycles forming a
   17-vertex honeycomb patch embed injectively (any same-color collision at distance 2, 4, or 6
   contradicts local injectivity, C4-freeness, or 2-path uniqueness), giving an explicit C16.
4. Case t = 2: Every vertex has a unique heavy edge belonging to two 6-cycles; these heavy
   edges form a perfect matching M, and every 6-cycle alternates 3 heavy and 3 light edges.
   Contracting each 6-cycle yields a simple cubic graph K. Any chordless cycle U of length L >= 3
   in K lifts via choices y : Fin L -> Bool to simple cycles in G of length
   2*L + 2*d_H(c, y) - S(y), which hits a power of 2 for every L >= 3 and every c : Fin L -> Bool
   (proved by an explicit run-flipping step sequence with step sizes in {0, 2}).
5. Case t = 1: The 6-cycles partition V into vertex-disjoint hexagons. Contracting hexagons and
   orienting external edges from color false to color true gives a simple 3-in, 3-out directed
   graph Q. Taking any maximal d=1-tree T rooted at a hexagon X, any non-tree d=1 edge not going
   to an ancestor, any leaf back-edging to non-consecutive ancestors, or the deepest branching
   vertex W yields two internally disjoint directed paths forming a simple ring of hexagons with
   two d=2 turns, at most one d=3 turn, and at least one d=1 turn, whose attainable cycle lengths
   contain every even integer in [2a + 6 + 4c, 6a + 10 + 4c] and hence a power of 2.
-/

namespace Erdos64HexagonVT

open SimpleGraph Finset Function
open scoped Classical

/- ### Section 0: Decidable Fin/Bool helpers and arithmetic interval lemmas -/

private lemma fin6_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma fin6_prev : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 5) := by decide
private lemma fin6_adj_cases : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
private lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
private lemma fin6_add1_add5 : ∀ i : Fin 6, i + 1 + 5 = i := by decide
private lemma fin6_add3_add3 : ∀ i : Fin 6, i + 3 + 3 = i := by decide
private lemma fin6_ne_step : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
private lemma fin6_ne_self_add1 : ∀ i : Fin 6, i ≠ i + 1 := by decide
private lemma fin6_ne_self_add5 : ∀ i : Fin 6, i ≠ i + 5 := by decide
private lemma fin6_ne_self_add3 : ∀ i : Fin 6, i ≠ i + 3 := by decide
private lemma fin6_cases :
    ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  decide

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin2_bool_ne : ∀ x y : Fin 2, x ≠ y → decide (x = 1) ≠ decide (y = 1) := by decide

private lemma bool_ne_iff_not : ∀ a b : Bool, a ≠ b ↔ a = !b := by decide

private lemma exists_bool_coloring {V : Type} {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ col : V → Bool, ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b := by
  obtain ⟨c⟩ := hbip
  exact ⟨fun v => decide (c v = 1), fun a b hab => fin2_bool_ne (c a) (c b) (c.valid hab)⟩

private lemma col_ne_of_adj {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b : V} (hab : G.Adj a b) :
    col a = !(col b) :=
  (bool_ne_iff_not (col a) (col b)).mp (hcol hab)

private lemma col_eq_of_adj2 {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : col a = col c := by
  rw [col_ne_of_adj hcol hab, col_ne_of_adj hcol hbc, Bool.not_not]

private lemma exists_pow_two_in_interval {a b : ℕ} (ha : 4 ≤ a) (h2 : 2 * a ≤ b) :
    ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2 ^ k ∧ 2 ^ k ≤ b := by
  let k := Nat.log 2 a
  have hk2 : 2 ≤ k := by
    have : Nat.log 2 4 ≤ Nat.log 2 a := Nat.log_mono_right ha
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  have hle : 2 ^ k ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hlt : a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  by_cases heq : a = 2 ^ k
  · exact ⟨k, hk2, by omega, by omega⟩
  · refine ⟨k + 1, by omega, by omega, ?_⟩
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma exists_pow_two_in_even_interval_sub4 {a b : ℕ} (ha : 6 ≤ a) (heven : Even a)
    (hb : 2 * a - 4 ≤ b) : ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2 ^ k ∧ 2 ^ k ≤ b := by
  let k := Nat.log 2 a
  have hk2 : 2 ≤ k := by
    have : Nat.log 2 4 ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  have hle : 2 ^ k ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hlt : a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  by_cases heq : a = 2 ^ k
  · exact ⟨k, hk2, by omega, by omega⟩
  · have h2k_even : Even (2 ^ k) := by
      have hk1 : 1 ≤ k := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk1
      refine ⟨2 ^ m, ?_⟩
      rw [hm]; ring
    obtain ⟨r, hr⟩ := heven
    obtain ⟨s, hs⟩ := h2k_even
    have hstep : 2 ^ k + 2 ≤ a := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    exact ⟨k + 1, by omega, by omega, by omega⟩

/- ### Section 0B: Cubic neighborhood helpers, collar independence, 2-path uniqueness -/

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b d : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hd : G.Adj v d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∀ x, G.Adj v x → x = a ∨ x = b ∨ x = d := by
  have hsub : ({a, b, d} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbd]
    · simp [hab, had]
  have heq : ({a, b, d} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hmem : x ∈ ({a, b, d} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma exists_third_nbr {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ d : V, G.Adj v d ∧ d ≠ a ∧ d ≠ b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset v).card := by
    rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hdeg v]
    decide
  obtain ⟨d, hd_mem, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
  exact ⟨d, (G.mem_neighborFinset v d).mp hd_mem, hd_not.1, hd_not.2⟩

private lemma exists_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (v : V) :
    ∃ a b d : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, d, hab, had, hbd, heq⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ x ∈ ({a, b, d} : Finset V), G.Adj v x := by
    intro x hx
    rw [← heq] at hx
    exact (G.mem_neighborFinset v x).mp hx
  exact ⟨a, b, d, hmem a (by simp), hmem b (by simp), hmem d (by simp), hab, had, hbd⟩

private def copy6Shift {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (s : Fin 6) :
    (cycleGraph 6).Copy G :=
  ⟨⟨fun i => c (s + i), by
    intro i j hij
    have hshift : (cycleGraph 6).Adj (s + i) (s + j) := by
      revert s i j hij
      decide
    exact c.toHom.map_rel' hshift⟩,
   fun i j hij => add_left_cancel (c.injective hij)⟩

private def copy6Rev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) :
    (cycleGraph 6).Copy G :=
  ⟨⟨fun i => c (2 - i), by
    intro i j hij
    have hrev : (cycleGraph 6).Adj (2 - i) (2 - j) := by
      revert i j hij
      decide
    exact c.toHom.map_rel' hrev⟩,
   fun i j hij => by
    have h2 : (2 : Fin 6) - i = 2 - j := c.injective hij
    clear hij
    revert i j h2
    decide⟩

private lemma copy6Shift_apply {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (s i : Fin 6) :
    copy6Shift c s i = c (s + i) := rfl

private lemma copy6Rev_apply {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    copy6Rev c i = c (2 - i) := rfl

private lemma copy6_adj_next {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (fin6_step i)

private lemma copy6_adj_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 5)) :=
  c.toHom.map_rel' (fin6_prev i)

private lemma hex_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hadj : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i :=
  cubic_three_nbrs hdeg (copy6_adj_next c i) (copy6_adj_prev c i) (hadj i)
    (fun h => fin6_ne_step i (c.injective h))
    (hdisj (i + 1) i)
    (hdisj (i + 5) i)

private lemma hex_collar_only_adj {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hadj : ∀ i, G.Adj (c i) (w i))
    {i j : Fin 6} (h : G.Adj (c i) (w j)) : i = j := by
  rcases hex_nbrs hdeg c w hdisj hadj i (w j) h with h1 | h2 | h3
  · exact absurd h1.symm (hdisj (i + 1) j)
  · exact absurd h2.symm (hdisj (i + 5) j)
  · exact (w.injective h3).symm

/-- Collar independence: in a vertex-transitive cubic bipartite {C4, C8}-free graph satisfying
the collar hypothesis, no 6-cycle has an antipodal spoke chord; hence every collar is independent. -/
private lemma collar_indep {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hadj : ∀ i, G.Adj (c i) (w i))
    (hantip : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3)
    (huniq : ∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3)
    (hext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j) :
    ∀ i j : Fin 6, ¬ G.Adj (w i) (w j) := by
  intro i0 j0 hww
  have hj0 : j0 = i0 + 3 := hantip i0 j0 hww
  subst hj0
  -- Shift c and w so that w 0 ~ w 3
  let c' : (cycleGraph 6).Copy G := copy6Shift c i0
  let w' : Fin 6 ↪ V := ⟨fun k => w (i0 + k), fun a b hab => add_left_cancel (w.injective hab)⟩
  have hw'_apply : ∀ k : Fin 6, w' k = w (i0 + k) := fun _ => rfl
  have hc'_apply : ∀ k : Fin 6, c' k = c (i0 + k) := fun _ => rfl
  have hdisj' : ∀ i j, c' i ≠ w' j := fun i j => hdisj (i0 + i) (i0 + j)
  have hadj' : ∀ i, G.Adj (c' i) (w' i) := fun i => hadj (i0 + i)
  have hantip' : ∀ i j : Fin 6, G.Adj (w' i) (w' j) → j = i + 3 := by
    intro i j h
    have := hantip (i0 + i) (i0 + j) h
    have heq : i0 + j = i0 + (i + 3) := by simpa [add_assoc] using this
    exact add_left_cancel heq
  have huniq' : ∀ i j : Fin 6, G.Adj (w' i) (w' (i + 3)) → G.Adj (w' j) (w' (j + 3)) →
      j = i ∨ j = i + 3 := by
    intro i j hi hj
    rw [hw'_apply, hw'_apply] at hi hj
    have hi' : G.Adj (w (i0 + i)) (w (i0 + i + 3)) := by rwa [add_assoc]
    have hj' : G.Adj (w (i0 + j)) (w (i0 + j + 3)) := by rwa [add_assoc]
    rcases huniq (i0 + i) (i0 + j) hi' hj' with h1 | h2
    · exact Or.inl (add_left_cancel h1)
    · exact Or.inr (add_left_cancel (a := i0) (by simpa [add_assoc] using h2))
  have hext' : ∀ u : V, (∀ i, u ≠ c' i) → (∀ i, u ≠ w' i) →
      ∀ i j : Fin 6, G.Adj u (w' i) → G.Adj u (w' j) → i = j := by
    intro u huc huw i j hi hj
    have huc0 : ∀ k, u ≠ c k := fun k => by
      have := huc (k - i0)
      rw [hc'_apply, add_sub_cancel] at this; exact this
    have huw0 : ∀ k, u ≠ w k := fun k => by
      have := huw (k - i0)
      rw [hw'_apply, add_sub_cancel] at this; exact this
    exact add_left_cancel (hext u huc0 huw0 (i0 + i) (i0 + j) hi hj)
  have hw03 : G.Adj (w' 0) (w' 3) := by
    rw [hw'_apply, hw'_apply, add_zero]; exact hww
  -- Transport theta(3,3,3) property from c' 0 to c' 1
  obtain ⟨g, hg⟩ := hvt (c' 0) (c' 1)
  let z : V := g (c' 3)
  have htheta0 : ∀ u, G.Adj (c' 0) u → ∃ m, m ≠ c' 0 ∧ G.Adj u m ∧ G.Adj m (c' 3) := by
    intro u hu
    rcases hex_nbrs hdeg c' w' hdisj' hadj' 0 u hu with rfl | rfl | rfl
    · exact ⟨c' 2, fun h => absurd (c'.injective h) (by decide),
        by simpa using copy6_adj_next c' 1, by simpa using copy6_adj_next c' 2⟩
    · exact ⟨c' 4, fun h => absurd (c'.injective h) (by decide),
        by simpa using copy6_adj_prev c' 5, by simpa using copy6_adj_prev c' 4⟩
    · exact ⟨w' 3, (hdisj' 0 3).symm, hw03, (hadj' 3).symm⟩
  have htheta1 : ∀ u, G.Adj (c' 1) u → ∃ m, m ≠ c' 1 ∧ G.Adj u m ∧ G.Adj m z := by
    intro u hu
    have hu0 : G.Adj (c' 0) (g.symm u) := by
      have := g.symm.map_rel_iff.mpr hu
      rwa [show g.symm (c' 1) = c' 0 by rw [← hg]; exact g.symm_apply_apply (c' 0)] at this
    obtain ⟨m, hm0, hum, hmz⟩ := htheta0 (g.symm u) hu0
    refine ⟨g m, fun h => hm0 (g.injective (h.trans hg.symm)), ?_, g.map_rel_iff.mpr hmz⟩
    simpa using g.map_rel_iff.mpr hum
  have hz_ne : ∀ u, G.Adj (c' 1) u → z ≠ u := by
    intro u hu hzu
    have hu0 : G.Adj (c' 0) (g.symm u) := by
      have := g.symm.map_rel_iff.mpr hu
      rwa [show g.symm (c' 1) = c' 0 by rw [← hg]; exact g.symm_apply_apply (c' 0)] at this
    have hc3_adj : G.Adj (c' 0) (c' 3) := by
      have hgu : g.symm u = c' 3 := by rw [← hzu]; exact g.symm_apply_apply (c' 3)
      rwa [← hgu]
    rcases hex_nbrs hdeg c' w' hdisj' hadj' 0 (c' 3) hc3_adj with h1 | h2 | h3
    · exact absurd (c'.injective h1) (by decide)
    · exact absurd (c'.injective h2) (by decide)
    · exact hdisj' 3 0 h3
  obtain ⟨a, ha_ne1, ha0, haz⟩ := htheta1 (c' 0) (copy6_adj_next c' 0).symm
  obtain ⟨b, hb_ne1, hb2, hbz⟩ := htheta1 (c' 2) (copy6_adj_next c' 1)
  obtain ⟨d, hd_ne1, hd1, hdz⟩ := htheta1 (w' 1) (hadj' 1)
  have hz_ne0 : z ≠ c' 0 := hz_ne (c' 0) (copy6_adj_next c' 0).symm
  have hz_ne2 : z ≠ c' 2 := hz_ne (c' 2) (copy6_adj_next c' 1)
  have hz_new1 : z ≠ w' 1 := hz_ne (w' 1) (hadj' 1)
  -- Case split on a in N(c' 0) \ {c' 1} = {c' 5, w' 0}
  rcases hex_nbrs hdeg c' w' hdisj' hadj' 0 a ha0 with h1 | ha5 | haw0
  · exact absurd (by simpa using h1) ha_ne1
  · -- a = c' 5, so z in N(c' 5) \ {c' 0} = {c' 4, w' 5}
    have ha5' : a = c' 5 := by simpa using ha5
    subst ha5'
    rcases hex_nbrs hdeg c' w' hdisj' hadj' 5 z haz with hz0 | hz4 | hzw5
    · exact absurd (by simpa using hz0) hz_ne0
    · -- z = c' 4: d is adjacent to c' 4 and w' 1
      have hz4' : z = c' 4 := by simpa using hz4
      rw [hz4'] at hdz
      rcases hex_nbrs hdeg c' w' hdisj' hadj' 4 d hdz.symm with hd5 | hd3 | hdw4
      · have hd5' : d = c' 5 := by simpa using hd5
        rw [hd5'] at hd1
        have := hex_collar_only_adj hdeg c' w' hdisj' hadj' hd1.symm
        revert this; decide
      · have hd3' : d = c' 3 := by simpa using hd3
        rw [hd3'] at hd1
        have := hex_collar_only_adj hdeg c' w' hdisj' hadj' hd1.symm
        revert this; decide
      · rw [hdw4] at hd1
        have := huniq' 0 1 hw03 (by simpa using hd1)
        revert this; decide
    · -- z = w' 5: b is adjacent to c' 2 and w' 5
      rw [hzw5] at hbz
      rcases hex_nbrs hdeg c' w' hdisj' hadj' 2 b hb2 with hb3 | hb1 | hbw2
      · have hb3' : b = c' 3 := by simpa using hb3
        rw [hb3'] at hbz
        have := hex_collar_only_adj hdeg c' w' hdisj' hadj' hbz
        revert this; decide
      · exact absurd (by simpa using hb1) hb_ne1
      · rw [hbw2] at hbz
        have := huniq' 0 2 hw03 (by simpa using hbz)
        revert this; decide
  · -- a = w' 0: z is adjacent to w' 0
    subst haw0
    by_cases hzw3 : z = w' 3
    · -- z = w' 3: d is adjacent to w' 1 and w' 3
      rw [hzw3] at hdz
      have hd_not_c : ∀ i, d ≠ c' i := by
        intro i hdi
        rw [hdi] at hd1 hdz
        have h1 := hex_collar_only_adj hdeg c' w' hdisj' hadj' hd1.symm
        have h3 := hex_collar_only_adj hdeg c' w' hdisj' hadj' hdz
        rw [h1] at h3; revert h3; decide
      have hd_not_w : ∀ i, d ≠ w' i := by
        intro i hdi
        rw [hdi] at hd1 hdz
        have h1 := hantip' 1 i hd1
        have h3 := hantip' 3 i hdz.symm
        rw [h1] at h3; revert h3; decide
      have := hext' d hd_not_c hd_not_w 1 3 hd1.symm hdz
      revert this; decide
    · -- z != w' 3: z is external and adjacent to w' 0; b forces z ~ w' 2
      have hz_not_c : ∀ i, z ≠ c' i := by
        intro i hzi
        rw [hzi] at haz
        have h0 := hex_collar_only_adj hdeg c' w' hdisj' hadj' haz.symm
        exact hz_ne0 (hzi.trans (congrArg c' h0))
      have hz_not_w : ∀ i, z ≠ w' i := by
        intro i hzi
        rw [hzi] at haz
        have h3 := hantip' 0 i haz
        exact hzw3 (hzi.trans (congrArg w' (by simpa using h3)))
      rcases hex_nbrs hdeg c' w' hdisj' hadj' 2 b hb2 with hb3 | hb1 | hbw2
      · have hb3' : b = c' 3 := by simpa using hb3
        rw [hb3'] at hbz
        rcases hex_nbrs hdeg c' w' hdisj' hadj' 3 z hbz with h1 | h2 | h3
        · exact hz_not_c _ h1
        · exact hz_not_c _ h2
        · exact hz_not_w _ h3
      · exact absurd (by simpa using hb1) hb_ne1
      · rw [hbw2] at hbz
        have := hext' z hz_not_c hz_not_w 0 2 haz.symm hbz.symm
        revert this; decide

/-- Uniqueness of a 6-cycle through any 2-path (c1 0, c1 1, c1 2). -/
private lemma hex_unique_of_two_path {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c1 c2 : (cycleGraph 6).Copy G)
    (h0 : c2 0 = c1 0) (h1 : c2 1 = c1 1) (h2 : c2 2 = c1 2) :
    ∀ i : Fin 6, c2 i = c1 i := by
  obtain ⟨w, hdisj, hadj, hantip, huniq, hext⟩ := hcollar c1
  have hind := collar_indep hdeg hvt hcollar c1 w hdisj hadj hantip huniq hext
  have hc23 : G.Adj (c1 2) (c2 3) := by rw [← h2]; exact copy6_adj_next c2 2
  have hc25 : G.Adj (c1 0) (c2 5) := by rw [← h0]; exact copy6_adj_prev c2 0
  have hc23_ne : c2 3 ≠ c1 1 := fun h => by
    have := c2.injective (h.trans h1.symm); revert this; decide
  have hc25_ne : c2 5 ≠ c1 1 := fun h => by
    have := c2.injective (h.trans h1.symm); revert this; decide
  have h3_cases : c2 3 = c1 3 ∨ c2 3 = w 2 := by
    rcases hex_nbrs hdeg c1 w hdisj hadj 2 (c2 3) hc23 with ha | hb | hc
    · exact Or.inl (by simpa using ha)
    · exact absurd (by simpa using hb) hc23_ne
    · exact Or.inr hc
  have h5_cases : c2 5 = c1 5 ∨ c2 5 = w 0 := by
    rcases hex_nbrs hdeg c1 w hdisj hadj 0 (c2 5) hc25 with ha | hb | hc
    · exact absurd (by simpa using ha) hc25_ne
    · exact Or.inl (by simpa using hb)
    · exact Or.inr hc
  have h34 : G.Adj (c2 3) (c2 4) := copy6_adj_next c2 3
  have h45 : G.Adj (c2 4) (c2 5) := copy6_adj_next c2 4
  have h3 : c2 3 = c1 3 ∧ c2 5 = c1 5 := by
    rcases h3_cases with h3e | h3w <;> rcases h5_cases with h5e | h5w
    · exact ⟨h3e, h5e⟩
    · rw [h3e] at h34; rw [h5w] at h45
      rcases hex_nbrs hdeg c1 w hdisj hadj 3 (c2 4) h34 with ha | hb | hc
      · rw [ha] at h45
        exact absurd (hex_collar_only_adj hdeg c1 w hdisj hadj h45) (by decide)
      · have h42 : c2 4 = c2 2 := (by simpa using hb : c2 4 = c1 2).trans h2.symm
        exact absurd (c2.injective h42) (by decide)
      · rw [hc] at h45; exact absurd h45 (hind 3 0)
    · rw [h3w] at h34; rw [h5e] at h45
      rcases hex_nbrs hdeg c1 w hdisj hadj 5 (c2 4) h45.symm with ha | hb | hc
      · have h40 : c2 4 = c2 0 := (by simpa using ha : c2 4 = c1 0).trans h0.symm
        exact absurd (c2.injective h40) (by decide)
      · rw [hb] at h34
        exact absurd (hex_collar_only_adj hdeg c1 w hdisj hadj h34.symm) (by decide)
      · rw [hc] at h34; exact absurd h34 (hind 2 5)
    · rw [h3w] at h34; rw [h5w] at h45
      have h4_not_c : ∀ i, c2 4 ≠ c1 i := by
        intro i hi
        rw [hi] at h34 h45
        have ha := hex_collar_only_adj hdeg c1 w hdisj hadj h34.symm
        have hb := hex_collar_only_adj hdeg c1 w hdisj hadj h45
        exact absurd (ha.symm.trans hb) (by decide)
      have h4_not_w : ∀ i, c2 4 ≠ w i := fun i hi => by
        rw [hi] at h34; exact hind 2 i h34
      exact absurd (hext (c2 4) h4_not_c h4_not_w 2 0 h34.symm h45) (by decide)
  have h4 : c2 4 = c1 4 := by
    rw [h3.1] at h34; rw [h3.2] at h45
    rcases hex_nbrs hdeg c1 w hdisj hadj 3 (c2 4) h34 with ha | hb | hc
    · exact by simpa using ha
    · have h42 : c2 4 = c2 2 := (by simpa using hb : c2 4 = c1 2).trans h2.symm
      exact absurd (c2.injective h42) (by decide)
    · rw [hc] at h45
      exact absurd (hex_collar_only_adj hdeg c1 w hdisj hadj h45.symm) (by decide)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3.1
  · exact h4
  · exact h3.2

/-- Local hexagon predicate: distinct neighbors u, w of v lie on a 6-cycle u - v - w. -/
private def InHex {V : Type} (G : SimpleGraph V) (v u w : V) : Prop :=
  u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧ ∃ c : (cycleGraph 6).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w

private lemma inHex_symm {V : Type} {G : SimpleGraph V} {v u w : V}
    (h : InHex G v u w) : InHex G v w u := by
  obtain ⟨hne, hu, hw, c, h0, h1, h2⟩ := h
  refine ⟨hne.symm, hw, hu, copy6Rev c, ?_, ?_, ?_⟩
  · simpa [copy6Rev_apply] using h2
  · simpa [copy6Rev_apply] using h1
  · simpa [copy6Rev_apply] using h0

private lemma inHex_map {V : Type} {G : SimpleGraph V} (g : G ≃g G) {v u w : V}
    (h : InHex G v u w) : InHex G (g v) (g u) (g w) := by
  obtain ⟨hne, hu, hw, c, h0, h1, h2⟩ := h
  refine ⟨fun heq => hne (g.injective heq), g.map_rel_iff.mpr hu, g.map_rel_iff.mpr hw,
    g.toCopy.comp c, ?_, ?_, ?_⟩
  · simpa using congrArg g h0
  · simpa using congrArg g h1
  · simpa using congrArg g h2

private noncomputable def hexPairs {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard 2).filter (fun p => ∃ u w, p = {u, w} ∧ InHex G v u w)

private lemma hexPairs_card_iso {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : G ≃g G) (v : V) :
    (hexPairs G (g v)).card = (hexPairs G v).card := by
  symm
  refine Finset.card_bij (fun p _ => p.image g) ?_ ?_ ?_
  · intro p hp
    simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp ⊢
    obtain ⟨⟨hsub, hcard⟩, u, w, rfl, hih⟩ := hp
    refine ⟨⟨?_, ?_⟩, g u, g w, by simp, inHex_map g hih⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact g.map_rel_iff.mpr ((G.mem_neighborFinset v y).mp (hsub hy))
    · rw [Finset.card_image_of_injective _ g.injective, hcard]
  · intro p1 _ p2 _ heq
    ext x
    constructor <;> intro hx
    · have : g x ∈ p2.image g := heq ▸ Finset.mem_image_of_mem g hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      rwa [← g.injective hyx]
    · have : g x ∈ p1.image g := heq.symm ▸ Finset.mem_image_of_mem g hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      rwa [← g.injective hyx]
  · intro q hq
    simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard] at hq
    obtain ⟨⟨hsub, hcard⟩, u, w, rfl, hih⟩ := hq
    refine ⟨{g.symm u, g.symm w}, ?_, ?_⟩
    · simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard]
      have hih' : InHex G v (g.symm u) (g.symm w) := by
        simpa using inHex_map g.symm hih
      refine ⟨⟨?_, ?_⟩, g.symm u, g.symm w, rfl, hih'⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hih'.2.1
        · exact hih'.2.2.1
      · exact Finset.card_pair hih'.1
    · simp

private lemma hexPairs_card_bounds {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcov : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) (v : V) :
    1 ≤ (hexPairs G v).card ∧ (hexPairs G v).card ≤ 3 := by
  constructor
  · obtain ⟨c, hc0⟩ := hcov v
    let c' := copy6Shift c 5
    have hc1 : c' 1 = v := by
      have : (5 : Fin 6) + 1 = 0 := by decide
      simpa [c', copy6Shift_apply, this] using hc0
    have hih : InHex G v (c' 0) (c' 2) := by
      refine ⟨fun h => by have := c'.injective h; revert this; decide,
        ?_, ?_, c', rfl, hc1, rfl⟩
      · rw [← hc1]; exact (copy6_adj_next c' 0).symm
      · rw [← hc1]; exact copy6_adj_next c' 1
    have hmem : ({c' 0, c' 2} : Finset V) ∈ hexPairs G v := by
      simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair hih.1⟩, c' 0, c' 2, rfl, hih⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hih.2.1
      · exact hih.2.2.1
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  · calc (hexPairs G v).card
        ≤ ((G.neighborFinset v).powersetCard 2).card := Finset.card_filter_le _ _
      _ = (G.neighborFinset v).card.choose 2 := Finset.card_powersetCard 2 _
      _ = 3 := by rw [card_neighborFinset_eq_degree, hdeg v]; decide

private lemma hexPairs_eq_three_imp {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v : V} (h3 : (hexPairs G v).card = 3)
    {u w : V} (hne : u ≠ w) (hu : G.Adj v u) (hw : G.Adj v w) :
    InHex G v u w := by
  have hall : hexPairs G v = (G.neighborFinset v).powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    change ((G.neighborFinset v).powersetCard 2).card ≤ (hexPairs G v).card
    rw [Finset.card_powersetCard, card_neighborFinset_eq_degree, hdeg v, h3]
    decide
  have hmem : ({u, w} : Finset V) ∈ hexPairs G v := by
    rw [hall, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  simp only [hexPairs, Finset.mem_filter] at hmem
  obtain ⟨_, u', w', heq, hih⟩ := hmem
  have hcases : (u = u' ∧ w = w') ∨ (u = w' ∧ w = u') := by
    have hu' : u ∈ ({u', w'} : Finset V) := heq ▸ Finset.mem_insert_self u {w}
    have hw' : w ∈ ({u', w'} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hw'
    rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hih
  · exact inHex_symm hih

/- ### Section 1: Case t = 3 (17-vertex honeycomb patch yields explicit C16) -/

/-- Helper: a simple 6-cycle sharing a 2-path with an existing 6-cycle c at consecutive indices
must agree with c at the next vertex. -/
private lemma six_cycle_agrees_with_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c : (cycleGraph 6).Copy G)
    (x0 x1 x2 x3 x4 x5 : V)
    (hnd : ([x0, x1, x2, x3, x4, x5] : List V).Nodup)
    (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3)
    (e34 : G.Adj x3 x4) (e45 : G.Adj x4 x5) (e50 : G.Adj x5 x0)
    (h0 : x0 = c 0) (h1 : x1 = c 1) (h2 : x2 = c 2) : x3 = c 3 := by
  let f : Fin 6 → V := ![x0, x1, x2, x3, x4, x5]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd'
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hij
    all_goals first | rfl | exact absurd hij (by tauto) | exact absurd hij.symm (by tauto)
  have hf_step : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e50
  let c2 : (cycleGraph 6).Copy G :=
    ⟨⟨f, by
      intro i j hij
      rcases fin6_adj_cases i j hij with rfl | rfl
      · exact hf_step i
      · exact (hf_step j).symm⟩, hf_inj⟩
  exact hex_unique_of_two_path hdeg hvt hcollar c c2 h0 h1 h2 3

private lemma case_t3 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (hnc4 : ¬ cycleGraph 4 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (hneV : Nonempty V)
    (ht3 : ∀ v : V, (hexPairs G v).card = 3) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
  obtain ⟨v0⟩ := hneV
  obtain ⟨b0, b1, b2, hvb0, hvb1, hvb2, hb01, hb02, hb12⟩ := exists_three_nbrs hdeg v0
  -- Construct the 4 hexagons H1, H2, H3, H4
  obtain ⟨_, _, _, H1, hH1_0, hH1_1, hH1_2⟩ :=
    hexPairs_eq_three_imp hdeg (ht3 v0) hb02 hvb0 hvb2
  obtain ⟨_, _, _, H2, hH2_0, hH2_1, hH2_2⟩ :=
    hexPairs_eq_three_imp hdeg (ht3 v0) hb01 hvb0 hvb1
  obtain ⟨_, _, _, H3, hH3_0, hH3_1, hH3_2⟩ :=
    hexPairs_eq_three_imp hdeg (ht3 v0) hb12 hvb1 hvb2
  let a1m1 := H1 3; let b1m1 := H1 4; let a10 := H1 5
  let am11 := H2 3; let bm11 := H2 4; let a01 := H2 5
  let a0m1 := H3 3; let bm1m1 := H3 4; let am10 := H3 5
  have ha10_b0 : G.Adj a10 b0 := by rw [← hH1_0]; exact copy6_adj_next H1 5
  have ha10_b1m1 : G.Adj a10 b1m1 := copy6_adj_prev H1 5
  have hb0_ne_b1m1 : b0 ≠ b1m1 := fun h => by
    have := H1.injective (hH1_0.trans h); revert this; decide
  obtain ⟨b10, ha10_b10, hb10_ne_b0, hb10_ne_b1m1⟩ :=
    exists_third_nbr hdeg ha10_b0 ha10_b1m1 hb0_ne_b1m1
  obtain ⟨_, _, _, H4, hH4_0, hH4_1, hH4_2⟩ :=
    hexPairs_eq_three_imp hdeg (ht3 a10) hb10_ne_b1m1 ha10_b10 ha10_b1m1
  let a2m1 := H4 3; let b2m1 := H4 4; let a20 := H4 5
  -- All edges of the 4 hexagons
  have e_b2_a1m1 : G.Adj b2 a1m1 := by rw [← hH1_2]; exact copy6_adj_next H1 2
  have e_a1m1_b1m1 : G.Adj a1m1 b1m1 := copy6_adj_next H1 3
  have e_b1m1_a10 : G.Adj b1m1 a10 := copy6_adj_next H1 4
  have e_a10_b0 : G.Adj a10 b0 := ha10_b0
  have e_b1_am11 : G.Adj b1 am11 := by rw [← hH2_2]; exact copy6_adj_next H2 2
  have e_am11_bm11 : G.Adj am11 bm11 := copy6_adj_next H2 3
  have e_bm11_a01 : G.Adj bm11 a01 := copy6_adj_next H2 4
  have e_a01_b0 : G.Adj a01 b0 := by rw [← hH2_0]; exact copy6_adj_next H2 5
  have e_b2_a0m1 : G.Adj b2 a0m1 := by rw [← hH3_2]; exact copy6_adj_next H3 2
  have e_a0m1_bm1m1 : G.Adj a0m1 bm1m1 := copy6_adj_next H3 3
  have e_bm1m1_am10 : G.Adj bm1m1 am10 := copy6_adj_next H3 4
  have e_am10_b1 : G.Adj am10 b1 := by rw [← hH3_0]; exact copy6_adj_next H3 5
  have e_b10_a10 : G.Adj b10 a10 := ha10_b10.symm
  have e_b1m1_a2m1 : G.Adj b1m1 a2m1 := by rw [← hH4_2]; exact copy6_adj_next H4 2
  have e_a2m1_b2m1 : G.Adj a2m1 b2m1 := copy6_adj_next H4 3
  have e_b2m1_a20 : G.Adj b2m1 a20 := copy6_adj_next H4 4
  have e_a20_b10 : G.Adj a20 b10 := by rw [← hH4_0]; exact copy6_adj_next H4 5
  -- Colors of all 17 vertices relative to col v0
  have c_b0 : col b0 = !(col v0) := col_ne_of_adj hcol hvb0.symm
  have c_b1 : col b1 = !(col v0) := col_ne_of_adj hcol hvb1.symm
  have c_b2 : col b2 = !(col v0) := col_ne_of_adj hcol hvb2.symm
  have c_a1m1 : col a1m1 = col v0 := col_eq_of_adj2 hcol e_b2_a1m1.symm hvb2.symm
  have c_b1m1 : col b1m1 = !(col v0) := by
    rw [col_ne_of_adj hcol e_a1m1_b1m1.symm, c_a1m1]
  have c_a10 : col a10 = col v0 := col_eq_of_adj2 hcol e_a10_b0 hvb0.symm
  have c_am11 : col am11 = col v0 := col_eq_of_adj2 hcol e_b1_am11.symm hvb1.symm
  have c_bm11 : col bm11 = !(col v0) := by
    rw [col_ne_of_adj hcol e_am11_bm11.symm, c_am11]
  have c_a01 : col a01 = col v0 := col_eq_of_adj2 hcol e_a01_b0 hvb0.symm
  have c_a0m1 : col a0m1 = col v0 := col_eq_of_adj2 hcol e_b2_a0m1.symm hvb2.symm
  have c_bm1m1 : col bm1m1 = !(col v0) := by
    rw [col_ne_of_adj hcol e_a0m1_bm1m1.symm, c_a0m1]
  have c_am10 : col am10 = col v0 := col_eq_of_adj2 hcol e_am10_b1 hvb1.symm
  have c_b10 : col b10 = !(col v0) := by
    rw [col_ne_of_adj hcol e_b10_a10, c_a10]
  have c_a2m1 : col a2m1 = col v0 := by
    rw [col_ne_of_adj hcol e_b1m1_a2m1.symm, c_b1m1, Bool.not_not]
  have c_b2m1 : col b2m1 = !(col v0) := by
    rw [col_ne_of_adj hcol e_a2m1_b2m1.symm, c_a2m1]
  have c_a20 : col a20 = col v0 := by
    rw [col_ne_of_adj hcol e_a20_b10, c_b10, Bool.not_not]
  -- Helper: opposite colors imply neq
  have ne_of_col {x y : V} (hx : col x = col v0) (hy : col y = !(col v0)) : x ≠ y := by
    intro h; rw [h, hy] at hx; exact (Bool.not_eq_self (col v0)).mp hx
  -- Tier 1: same-hexagon distinctness (from H1..H4 injectivity)
  have h1_inj : ∀ i j : Fin 6, i ≠ j → H1 i ≠ H1 j := fun i j hij h => hij (H1.injective h)
  have h2_inj : ∀ i j : Fin 6, i ≠ j → H2 i ≠ H2 j := fun i j hij h => hij (H2.injective h)
  have h3_inj : ∀ i j : Fin 6, i ≠ j → H3 i ≠ H3 j := fun i j hij h => hij (H3.injective h)
  have h4_inj : ∀ i j : Fin 6, i ≠ j → H4 i ≠ H4 j := fun i j hij h => hij (H4.injective h)
  -- Specific same-hex pairs
  have n_b0_b1m1 : b0 ≠ b1m1 := hb0_ne_b1m1
  have n_b2_b1m1 : b2 ≠ b1m1 := by rw [← hH1_2]; exact h1_inj 2 4 (by decide)
  have n_v0_a1m1 : v0 ≠ a1m1 := by rw [← hH1_1]; exact h1_inj 1 3 (by decide)
  have n_v0_a10 : v0 ≠ a10 := by rw [← hH1_1]; exact h1_inj 1 5 (by decide)
  have n_a1m1_a10 : a1m1 ≠ a10 := h1_inj 3 5 (by decide)
  have n_b0_bm11 : b0 ≠ bm11 := by rw [← hH2_0]; exact h2_inj 0 4 (by decide)
  have n_b1_bm11 : b1 ≠ bm11 := by rw [← hH2_2]; exact h2_inj 2 4 (by decide)
  have n_v0_am11 : v0 ≠ am11 := by rw [← hH2_1]; exact h2_inj 1 3 (by decide)
  have n_v0_a01 : v0 ≠ a01 := by rw [← hH2_1]; exact h2_inj 1 5 (by decide)
  have n_am11_a01 : am11 ≠ a01 := h2_inj 3 5 (by decide)
  have n_b1_bm1m1 : b1 ≠ bm1m1 := by rw [← hH3_0]; exact h3_inj 0 4 (by decide)
  have n_b2_bm1m1 : b2 ≠ bm1m1 := by rw [← hH3_2]; exact h3_inj 2 4 (by decide)
  have n_v0_a0m1 : v0 ≠ a0m1 := by rw [← hH3_1]; exact h3_inj 1 3 (by decide)
  have n_v0_am10 : v0 ≠ am10 := by rw [← hH3_1]; exact h3_inj 1 5 (by decide)
  have n_a0m1_am10 : a0m1 ≠ am10 := h3_inj 3 5 (by decide)
  have n_b10_b2m1 : b10 ≠ b2m1 := by rw [← hH4_0]; exact h4_inj 0 4 (by decide)
  have n_b1m1_b2m1 : b1m1 ≠ b2m1 := by rw [← hH4_2]; exact h4_inj 2 4 (by decide)
  have n_a10_a2m1 : a10 ≠ a2m1 := by rw [← hH4_1]; exact h4_inj 1 3 (by decide)
  have n_a10_a20 : a10 ≠ a20 := by rw [← hH4_1]; exact h4_inj 1 5 (by decide)
  have n_a2m1_a20 : a2m1 ≠ a20 := h4_inj 3 5 (by decide)
  -- Tier 2: dist-2 (not same hex), using 2-path uniqueness
  have n_a01_a10 : a01 ≠ a10 := by
    intro heq
    have heq3 := hex_unique_of_two_path hdeg hvt hcollar (copy6Shift H1 5) (copy6Shift H2 5)
      (by simpa [copy6Shift_apply] using heq)
      (by simpa [copy6Shift_apply] using hH2_0.trans hH1_0.symm)
      (by simpa [copy6Shift_apply] using hH2_1.trans hH1_1.symm) 3
    have h12 : b1 = b2 := by
      have h53 : (5 : Fin 6) + 3 = 2 := by decide
      simpa [copy6Shift_apply, h53, hH1_2, hH2_2] using heq3
    exact hb12 h12
  -- Clean 3-line helper for local injectivity at a shared edge!
  have local_inj_edge {cA cB : (cycleGraph 6).Copy G}
      (hA0 : cA 0 = cB 0) (hA1 : cA 1 = cB 1) (h2ne : cA 2 ≠ cB 2) : cA 5 ≠ cB 5 := by
    intro h5
    have heq := hex_unique_of_two_path hdeg hvt hcollar (copy6Shift cA 5) (copy6Shift cB 5)
      (by simpa [copy6Shift_apply] using h5.symm)
      (by simpa [copy6Shift_apply] using hA0.symm)
      (by simpa [copy6Shift_apply] using hA1.symm) 3
    have h53 : (5 : Fin 6) + 3 = 2 := by decide
    simp only [copy6Shift_apply, h53] at heq
    exact h2ne heq.symm
  have n_am11_am10' : am11 ≠ am10 := by
    -- Shared edge b1 - v0: cA = copy6Rev H2 (cA 0 = b1, cA 1 = v0, cA 2 = b0, cA 5 = am11)
    -- cB = H3 (cB 0 = b1, cB 1 = v0, cB 2 = b2, cB 5 = am10)
    have h := local_inj_edge (cA := copy6Rev H2) (cB := H3)
      (by simpa [copy6Rev_apply] using hH2_2.trans hH3_0.symm)
      (by simpa [copy6Rev_apply] using hH2_1.trans hH3_1.symm)
      (by simpa [copy6Rev_apply, hH2_0, hH3_2] using hb02)
    simpa [copy6Rev_apply] using h
  have n_a0m1_a1m1 : a0m1 ≠ a1m1 := by
    -- Shared edge b2 - v0: cA = copy6Rev H3 (0=b2, 1=v0, 2=b1, 5=a0m1)
    -- cB = copy6Rev H1 (0=b2, 1=v0, 2=b0, 5=a1m1)
    have h := local_inj_edge (cA := copy6Rev H3) (cB := copy6Rev H1)
      (by simpa [copy6Rev_apply] using hH3_2.trans hH1_2.symm)
      (by simpa [copy6Rev_apply] using hH3_1.trans hH1_1.symm)
      (by simpa [copy6Rev_apply, hH3_0, hH1_0] using hb01.symm)
    simpa [copy6Rev_apply] using h
  have n_a1m1_a2m1 : a1m1 ≠ a2m1 := by
    -- Shared edge b1m1 - a10: cA = copy6Shift (copy6Rev H1) 3 vs copy6Shift H4 1
    intro heq
    have heq5 := hex_unique_of_two_path hdeg hvt hcollar
      (copy6Shift (copy6Rev H1) 3) (copy6Shift H4 1)
      (by simpa [copy6Shift_apply, copy6Rev_apply] using hH4_1)
      (by simpa [copy6Shift_apply, copy6Rev_apply] using hH4_2)
      (by simpa [copy6Shift_apply, copy6Rev_apply] using heq.symm) 5
    have h0 : b10 = b0 := by
      simpa [copy6Shift_apply, copy6Rev_apply, hH4_0, hH1_0] using heq5
    exact hb10_ne_b0 h0
  -- Tier 3: dist-4 pairs via square_of_four
  have no_sq {p q r s : V} (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s)
      (hsp : G.Adj s p) (hpr : p ≠ r) (hqs : q ≠ s) : False :=
    hnc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hpq hqr hrs hsp hpr hqs)
  have n_b0_bm1m1 : b0 ≠ bm1m1 := fun h =>
    no_sq hvb0.symm hvb2 e_b2_a0m1 (h ▸ e_a0m1_bm1m1) hb02 n_v0_a0m1
  have n_b0_b2m1 : b0 ≠ b2m1 := fun h =>
    no_sq e_a10_b0.symm e_b1m1_a10.symm e_b1m1_a2m1 (h ▸ e_a2m1_b2m1) n_b0_b1m1 n_a10_a2m1
  have n_a01_am10 : a01 ≠ am10 := fun h =>
    no_sq e_a01_b0 hvb0.symm hvb1 (h ▸ e_am10_b1.symm) n_v0_a01.symm hb01
  have n_a01_a0m1 : a01 ≠ a0m1 := fun h =>
    no_sq e_a01_b0 hvb0.symm hvb2 (h ▸ e_b2_a0m1) n_v0_a01.symm hb02
  have n_a01_a1m1 : a01 ≠ a1m1 := fun h =>
    no_sq e_a01_b0 e_a10_b0.symm e_b1m1_a10.symm (h ▸ e_a1m1_b1m1.symm) n_a01_a10 n_b0_b1m1
  have n_a01_a2m1 : a01 ≠ a2m1 := fun h =>
    no_sq e_a01_b0 e_a10_b0.symm e_b1m1_a10.symm (h ▸ e_b1m1_a2m1) n_a01_a10 n_b0_b1m1
  have n_a01_a20 : a01 ≠ a20 := fun h =>
    no_sq e_a01_b0 e_a10_b0.symm e_b10_a10.symm (h ▸ e_a20_b10.symm) n_a01_a10 hb10_ne_b0.symm
  have n_bm11_bm1m1 : bm11 ≠ bm1m1 := fun h =>
    no_sq e_am11_bm11.symm e_b1_am11.symm e_am10_b1.symm (h ▸ e_bm1m1_am10.symm) n_b1_bm11.symm n_am11_am10'
  have n_bm11_b2 : bm11 ≠ b2 := fun h =>
    no_sq e_bm11_a01 e_a01_b0 hvb0.symm (h ▸ hvb2) n_b0_bm11.symm n_v0_a01.symm
  have n_bm11_b1m1 : bm11 ≠ b1m1 := fun h =>
    no_sq e_bm11_a01 e_a01_b0 e_a10_b0.symm (h ▸ e_b1m1_a10.symm) n_b0_bm11.symm n_a01_a10
  have n_bm11_b10 : bm11 ≠ b10 := fun h =>
    no_sq e_bm11_a01 e_a01_b0 e_a10_b0.symm (h ▸ e_b10_a10.symm) n_b0_bm11.symm n_a01_a10
  have n_am11_a0m1 : am11 ≠ a0m1 := fun h =>
    no_sq e_b1_am11.symm hvb1.symm hvb2 (h ▸ e_b2_a0m1) n_v0_am11.symm hb12
  have n_am11_a1m1 : am11 ≠ a1m1 := fun h =>
    no_sq e_b1_am11.symm hvb1.symm hvb2 (h ▸ e_b2_a1m1) n_v0_am11.symm hb12
  have n_am11_a10 : am11 ≠ a10 := fun h =>
    no_sq e_b1_am11.symm hvb1.symm hvb0 (h ▸ e_a10_b0.symm) n_v0_am11.symm hb01.symm
  have n_b1_b1m1 : b1 ≠ b1m1 := fun h =>
    no_sq hvb1.symm hvb0 e_a10_b0.symm (h ▸ e_b1m1_a10.symm) hb01.symm n_v0_a10
  have n_b1_b10 : b1 ≠ b10 := fun h =>
    no_sq hvb1.symm hvb0 e_a10_b0.symm (h ▸ e_b10_a10.symm) hb01.symm n_v0_a10
  have n_am10_a1m1 : am10 ≠ a1m1 := fun h =>
    no_sq e_am10_b1 hvb1.symm hvb2 (h ▸ e_b2_a1m1) n_v0_am10.symm hb12
  have n_am10_a10 : am10 ≠ a10 := fun h =>
    no_sq e_am10_b1 hvb1.symm hvb0 (h ▸ e_a10_b0.symm) n_v0_am10.symm hb01.symm
  have n_bm1m1_b1m1 : bm1m1 ≠ b1m1 := fun h =>
    no_sq e_a0m1_bm1m1.symm e_b2_a0m1.symm e_b2_a1m1 (h ▸ e_a1m1_b1m1) n_b2_bm1m1.symm n_a0m1_a1m1
  have n_a0m1_a2m1 : a0m1 ≠ a2m1 := fun h =>
    no_sq e_b2_a0m1.symm e_b2_a1m1 e_a1m1_b1m1 (h ▸ e_b1m1_a2m1) n_a0m1_a1m1 n_b2_b1m1
  have n_a0m1_a10 : a0m1 ≠ a10 := fun h =>
    no_sq e_b2_a0m1.symm e_b2_a1m1 e_a1m1_b1m1 (h ▸ e_b1m1_a10) n_a0m1_a1m1 n_b2_b1m1
  have n_b2_b2m1 : b2 ≠ b2m1 := fun h =>
    no_sq e_b2_a1m1 e_a1m1_b1m1 e_b1m1_a2m1 (h ▸ e_a2m1_b2m1) n_b2_b1m1 n_a1m1_a2m1
  have n_b2_b10 : b2 ≠ b10 := fun h =>
    no_sq e_b2_a1m1 e_a1m1_b1m1 e_b1m1_a10 (h ▸ e_b10_a10.symm) n_b2_b1m1 n_a1m1_a10
  have n_a1m1_a20 : a1m1 ≠ a20 := fun h =>
    no_sq e_a1m1_b1m1 e_b1m1_a10 e_b10_a10.symm (h ▸ e_a20_b10.symm) n_a1m1_a10 hb10_ne_b1m1.symm
  -- Extra v0 dist-4 inequalities used in Tier 4
  have n_v0_a2m1 : v0 ≠ a2m1 := fun h =>
    no_sq hvb0 e_a10_b0.symm e_b1m1_a10.symm (h ▸ e_b1m1_a2m1) n_v0_a10 n_b0_b1m1
  have n_v0_a20 : v0 ≠ a20 := fun h =>
    no_sq hvb0 e_a10_b0.symm e_b10_a10.symm (h ▸ e_a20_b10.symm) n_v0_a10 hb10_ne_b0.symm
  -- Helper for 6-cycle nodup of 3 color-A and 3 color-B vertices
  have nodup6_alt {u0 u1 u2 u3 u4 u5 : V}
      (c0 : col u0 = col v0) (c1 : col u1 = !(col v0)) (c2 : col u2 = col v0)
      (c3 : col u3 = !(col v0)) (c4 : col u4 = col v0) (c5 : col u5 = !(col v0))
      (h02 : u0 ≠ u2) (h04 : u0 ≠ u4) (h24 : u2 ≠ u4)
      (h13 : u1 ≠ u3) (h15 : u1 ≠ u5) (h35 : u3 ≠ u5) :
      ([u0, u1, u2, u3, u4, u5] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne_of_col c0 c1, h02, ne_of_col c0 c3, h04, ne_of_col c0 c5⟩,
      ⟨(ne_of_col c2 c1).symm, h13, (ne_of_col c4 c1).symm, h15⟩,
      ⟨ne_of_col c2 c3, h24, ne_of_col c2 c5⟩,
      ⟨(ne_of_col c4 c3).symm, h35⟩,
      ne_of_col c4 c5⟩
  have nodup6_altB {u0 u1 u2 u3 u4 u5 : V}
      (c0 : col u0 = !(col v0)) (c1 : col u1 = col v0) (c2 : col u2 = !(col v0))
      (c3 : col u3 = col v0) (c4 : col u4 = !(col v0)) (c5 : col u5 = col v0)
      (h02 : u0 ≠ u2) (h04 : u0 ≠ u4) (h24 : u2 ≠ u4)
      (h13 : u1 ≠ u3) (h15 : u1 ≠ u5) (h35 : u3 ≠ u5) :
      ([u0, u1, u2, u3, u4, u5] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(ne_of_col c1 c0).symm, h02, (ne_of_col c3 c0).symm, h04, (ne_of_col c5 c0).symm⟩,
      ⟨ne_of_col c1 c2, h13, ne_of_col c1 c4, h15⟩,
      ⟨(ne_of_col c3 c2).symm, h24, (ne_of_col c5 c2).symm⟩,
      ⟨ne_of_col c3 c4, h35⟩,
      (ne_of_col c5 c4).symm⟩
  -- Tier 4: the 9 distance-6 pairs
  have n_bm11_b2m1 : bm11 ≠ b2m1 := by
    intro h
    have hnd := nodup6_altB c_bm11 c_a01 c_b0 c_a10 c_b1m1 c_a2m1
      n_b0_bm11.symm n_bm11_b1m1 n_b0_b1m1 n_a01_a10 n_a01_a2m1 n_a10_a2m1
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift H2 4)
      bm11 a01 b0 a10 b1m1 a2m1 hnd
      e_bm11_a01 e_a01_b0 e_a10_b0.symm e_b1m1_a10.symm e_b1m1_a2m1 (h ▸ e_a2m1_b2m1)
      rfl rfl (by simpa [copy6Shift_apply] using hH2_0.symm)
    have : a10 = v0 := by
      have h43 : (4 : Fin 6) + 3 = 1 := by decide
      simpa [copy6Shift_apply, h43, hH2_1] using heq
    exact n_v0_a10 this.symm
  have n_am11_a2m1 : am11 ≠ a2m1 := by
    intro h
    have hnd := nodup6_altB c_b1 rfl c_b0 c_a10 c_b1m1 c_am11
      hb01.symm n_b1_b1m1 n_b0_b1m1 n_v0_a10 n_v0_am11 n_am11_a10.symm
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Rev H2)
      b1 v0 b0 a10 b1m1 am11 hnd
      hvb1.symm hvb0 e_a10_b0.symm e_b1m1_a10.symm (h ▸ e_b1m1_a2m1) e_b1_am11.symm
      (by simpa [copy6Rev_apply] using hH2_2.symm) (by simpa [copy6Rev_apply] using hH2_1.symm)
      (by simpa [copy6Rev_apply] using hH2_0.symm)
    have : a10 = a01 := by simpa [copy6Rev_apply, a01] using heq
    exact n_a01_a10 this.symm
  have n_am11_a20 : am11 ≠ a20 := by
    intro h
    have hnd := nodup6_altB c_b1 rfl c_b0 c_a10 c_b10 c_am11
      hb01.symm n_b1_b10 hb10_ne_b0.symm n_v0_a10 n_v0_am11 n_am11_a10.symm
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Rev H2)
      b1 v0 b0 a10 b10 am11 hnd
      hvb1.symm hvb0 e_a10_b0.symm e_b10_a10.symm (h ▸ e_a20_b10.symm) e_b1_am11.symm
      (by simpa [copy6Rev_apply] using hH2_2.symm) (by simpa [copy6Rev_apply] using hH2_1.symm)
      (by simpa [copy6Rev_apply] using hH2_0.symm)
    have : a10 = a01 := by simpa [copy6Rev_apply, a01] using heq
    exact n_a01_a10 this.symm
  have n_b1_b2m1 : b1 ≠ b2m1 := by
    intro h
    have hnd := nodup6_altB c_b1 rfl c_b0 c_a10 c_b1m1 c_a2m1
      hb01.symm n_b1_b1m1 n_b0_b1m1 n_v0_a10 n_v0_a2m1 n_a10_a2m1
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Rev H2)
      b1 v0 b0 a10 b1m1 a2m1 hnd
      hvb1.symm hvb0 e_a10_b0.symm e_b1m1_a10.symm e_b1m1_a2m1 (h ▸ e_a2m1_b2m1)
      (by simpa [copy6Rev_apply] using hH2_2.symm) (by simpa [copy6Rev_apply] using hH2_1.symm)
      (by simpa [copy6Rev_apply] using hH2_0.symm)
    have : a10 = a01 := by simpa [copy6Rev_apply, a01] using heq
    exact n_a01_a10 this.symm
  have n_am10_a2m1 : am10 ≠ a2m1 := by
    intro h
    have hnd := nodup6_alt c_am10 c_b1 rfl c_b0 c_a10 c_b1m1
      n_v0_am10.symm n_am10_a10 n_v0_a10 hb01.symm n_b1_b1m1 n_b0_b1m1
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift H3 5)
      am10 b1 v0 b0 a10 b1m1 hnd
      e_am10_b1 hvb1.symm hvb0 e_a10_b0.symm e_b1m1_a10.symm (h ▸ e_b1m1_a2m1)
      rfl (by simpa [copy6Shift_apply] using hH3_0.symm)
      (by simpa [copy6Shift_apply] using hH3_1.symm)
    have : b0 = b2 := by
      have h53 : (5 : Fin 6) + 3 = 2 := by decide
      simpa [copy6Shift_apply, h53, hH3_2] using heq
    exact hb02 this
  have n_am10_a20 : am10 ≠ a20 := by
    intro h
    have hnd := nodup6_alt c_am10 c_b1 rfl c_b0 c_a10 c_b10
      n_v0_am10.symm n_am10_a10 n_v0_a10 hb01.symm n_b1_b10 hb10_ne_b0.symm
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift H3 5)
      am10 b1 v0 b0 a10 b10 hnd
      e_am10_b1 hvb1.symm hvb0 e_a10_b0.symm e_b10_a10.symm (h ▸ e_a20_b10.symm)
      rfl (by simpa [copy6Shift_apply] using hH3_0.symm)
      (by simpa [copy6Shift_apply] using hH3_1.symm)
    have : b0 = b2 := by
      have h53 : (5 : Fin 6) + 3 = 2 := by decide
      simpa [copy6Shift_apply, h53, hH3_2] using heq
    exact hb02 this
  have n_bm1m1_b2m1 : bm1m1 ≠ b2m1 := by
    intro h
    have hnd := nodup6_altB c_bm1m1 c_a0m1 c_b2 c_a1m1 c_b1m1 c_a2m1
      n_b2_bm1m1.symm n_bm1m1_b1m1 n_b2_b1m1 n_a0m1_a1m1 n_a0m1_a2m1 n_a1m1_a2m1
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift (copy6Rev H3) 4)
      bm1m1 a0m1 b2 a1m1 b1m1 a2m1 hnd
      e_a0m1_bm1m1.symm e_b2_a0m1.symm e_b2_a1m1 e_a1m1_b1m1 e_b1m1_a2m1 (h ▸ e_a2m1_b2m1)
      rfl rfl (by simpa [copy6Shift_apply, copy6Rev_apply] using hH3_2.symm)
    have : a1m1 = v0 := by
      simpa [copy6Shift_apply, copy6Rev_apply, hH3_1] using heq
    exact n_v0_a1m1 this.symm
  have n_bm1m1_b10 : bm1m1 ≠ b10 := by
    intro h
    have hnd := nodup6_alt c_am10 c_b1 rfl c_b0 c_a10 c_bm1m1
      n_v0_am10.symm n_am10_a10 n_v0_a10 hb01.symm n_b1_bm1m1 n_b0_bm1m1
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift H3 5)
      am10 b1 v0 b0 a10 bm1m1 hnd
      e_am10_b1 hvb1.symm hvb0 e_a10_b0.symm (h ▸ e_b10_a10.symm) e_bm1m1_am10
      rfl (by simpa [copy6Shift_apply] using hH3_0.symm)
      (by simpa [copy6Shift_apply] using hH3_1.symm)
    have : b0 = b2 := by
      have h53 : (5 : Fin 6) + 3 = 2 := by decide
      simpa [copy6Shift_apply, h53, hH3_2] using heq
    exact hb02 this
  have n_a0m1_a20 : a0m1 ≠ a20 := by
    intro h
    have hnd := nodup6_alt c_a1m1 c_b1m1 c_a10 c_b10 c_a0m1 c_b2
      n_a1m1_a10 n_a0m1_a1m1.symm n_a0m1_a10.symm hb10_ne_b1m1.symm n_b2_b1m1.symm n_b2_b10.symm
    have heq := six_cycle_agrees_with_hex hdeg hvt hcollar (copy6Shift H1 3)
      a1m1 b1m1 a10 b10 a0m1 b2 hnd
      e_a1m1_b1m1 e_b1m1_a10 e_b10_a10.symm (h ▸ e_a20_b10.symm) e_b2_a0m1.symm e_b2_a1m1
      rfl rfl rfl
    have : b10 = b0 := by
      have h33 : (3 : Fin 6) + 3 = 0 := by decide
      simpa [copy6Shift_apply, h33, hH1_0] using heq
    exact hb10_ne_b0 this
  -- Build the 16-cycle!
  let L16 : List V :=
    [b0, a01, bm11, am11, b1, am10, bm1m1, a0m1, b2, a1m1, b1m1, a2m1, b2m1, a20, b10, a10]
  have hL16_nodup : L16.Nodup := by
    simp only [L16, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨(ne_of_col c_a01 c_b0).symm, n_b0_bm11, (ne_of_col c_am11 c_b0).symm, hb01,
        (ne_of_col c_am10 c_b0).symm, n_b0_bm1m1, (ne_of_col c_a0m1 c_b0).symm, hb02,
        (ne_of_col c_a1m1 c_b0).symm, n_b0_b1m1, (ne_of_col c_a2m1 c_b0).symm, n_b0_b2m1,
        (ne_of_col c_a20 c_b0).symm, hb10_ne_b0.symm, (ne_of_col c_a10 c_b0).symm⟩
    · exact ⟨ne_of_col c_a01 c_bm11, n_am11_a01.symm, ne_of_col c_a01 c_b1, n_a01_am10,
        ne_of_col c_a01 c_bm1m1, n_a01_a0m1, ne_of_col c_a01 c_b2, n_a01_a1m1,
        ne_of_col c_a01 c_b1m1, n_a01_a2m1, ne_of_col c_a01 c_b2m1, n_a01_a20,
        ne_of_col c_a01 c_b10, n_a01_a10⟩
    · exact ⟨(ne_of_col c_am11 c_bm11).symm, n_b1_bm11.symm, (ne_of_col c_am10 c_bm11).symm,
        n_bm11_bm1m1, (ne_of_col c_a0m1 c_bm11).symm, n_bm11_b2, (ne_of_col c_a1m1 c_bm11).symm,
        n_bm11_b1m1, (ne_of_col c_a2m1 c_bm11).symm, n_bm11_b2m1, (ne_of_col c_a20 c_bm11).symm,
        n_bm11_b10, (ne_of_col c_a10 c_bm11).symm⟩
    · exact ⟨ne_of_col c_am11 c_b1, n_am11_am10', ne_of_col c_am11 c_bm1m1, n_am11_a0m1,
        ne_of_col c_am11 c_b2, n_am11_a1m1, ne_of_col c_am11 c_b1m1, n_am11_a2m1,
        ne_of_col c_am11 c_b2m1, n_am11_a20, ne_of_col c_am11 c_b10, n_am11_a10⟩
    · exact ⟨(ne_of_col c_am10 c_b1).symm, n_b1_bm1m1, (ne_of_col c_a0m1 c_b1).symm, hb12,
        (ne_of_col c_a1m1 c_b1).symm, n_b1_b1m1, (ne_of_col c_a2m1 c_b1).symm, n_b1_b2m1,
        (ne_of_col c_a20 c_b1).symm, n_b1_b10, (ne_of_col c_a10 c_b1).symm⟩
    · exact ⟨ne_of_col c_am10 c_bm1m1, n_a0m1_am10.symm, ne_of_col c_am10 c_b2, n_am10_a1m1,
        ne_of_col c_am10 c_b1m1, n_am10_a2m1, ne_of_col c_am10 c_b2m1, n_am10_a20,
        ne_of_col c_am10 c_b10, n_am10_a10⟩
    · exact ⟨(ne_of_col c_a0m1 c_bm1m1).symm, n_b2_bm1m1.symm, (ne_of_col c_a1m1 c_bm1m1).symm,
        n_bm1m1_b1m1, (ne_of_col c_a2m1 c_bm1m1).symm, n_bm1m1_b2m1,
        (ne_of_col c_a20 c_bm1m1).symm, n_bm1m1_b10, (ne_of_col c_a10 c_bm1m1).symm⟩
    · exact ⟨ne_of_col c_a0m1 c_b2, n_a0m1_a1m1, ne_of_col c_a0m1 c_b1m1, n_a0m1_a2m1,
        ne_of_col c_a0m1 c_b2m1, n_a0m1_a20, ne_of_col c_a0m1 c_b10, n_a0m1_a10⟩
    · exact ⟨(ne_of_col c_a1m1 c_b2).symm, n_b2_b1m1, (ne_of_col c_a2m1 c_b2).symm, n_b2_b2m1,
        (ne_of_col c_a20 c_b2).symm, n_b2_b10, (ne_of_col c_a10 c_b2).symm⟩
    · exact ⟨ne_of_col c_a1m1 c_b1m1, n_a1m1_a2m1, ne_of_col c_a1m1 c_b2m1, n_a1m1_a20,
        ne_of_col c_a1m1 c_b10, n_a1m1_a10⟩
    · exact ⟨(ne_of_col c_a2m1 c_b1m1).symm, n_b1m1_b2m1, (ne_of_col c_a20 c_b1m1).symm,
        hb10_ne_b1m1.symm, (ne_of_col c_a10 c_b1m1).symm⟩
    · exact ⟨ne_of_col c_a2m1 c_b2m1, n_a2m1_a20, ne_of_col c_a2m1 c_b10, n_a10_a2m1.symm⟩
    · exact ⟨(ne_of_col c_a20 c_b2m1).symm, n_b10_b2m1.symm, (ne_of_col c_a10 c_b2m1).symm⟩
    · exact ⟨ne_of_col c_a20 c_b10, n_a10_a20.symm⟩
    · exact (ne_of_col c_a10 c_b10).symm
  have hL16_chain : L16.IsChain G.Adj := by
    simp [L16, e_a01_b0.symm, e_bm11_a01.symm, e_am11_bm11.symm, e_b1_am11.symm,
      e_am10_b1.symm, e_bm1m1_am10.symm, e_a0m1_bm1m1.symm, e_b2_a0m1.symm,
      e_b2_a1m1, e_a1m1_b1m1, e_b1m1_a2m1, e_a2m1_b2m1, e_b2m1_a20, e_a20_b10, e_b10_a10]
  have h16 : cycleGraph 16 ⊑ G := by
    have hcyc := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G L16 (by simp [L16])
      hL16_nodup hL16_chain (by intro _; simpa [L16] using e_a10_b0)
    simpa [L16] using hcyc
  exact ⟨4, by decide, h16⟩

/- ### Section 2A: Arithmetic theorem for Case t = 2 (run-flipping step sequence) -/

private def dH {L : ℕ} (c y : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => c i ≠ y i)).card

private def eqAdj {L : ℕ} [NeZero L] (y : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => y i = y (i + 1))).card

private def evalL {L : ℕ} [NeZero L] (c y : Fin L → Bool) : ℕ :=
  L + 2 * dH c y + eqAdj y

private lemma count_ne_parity (f : ℕ → Bool) :
    ∀ n : ℕ, ((Finset.range n).filter (fun i => f i ≠ f (i + 1))).card % 2 =
      if f 0 = f n then 0 else 1 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : k ∉ (Finset.range k).filter (fun i => f i ≠ f (i + 1)) := by
      simp
    by_cases hfk : f k = f (k + 1)
    · rw [if_neg (not_not.mpr hfk), ih, hfk]
    · rw [if_pos hfk, Finset.card_insert_of_notMem hnot]
      have hne0 : (f 0 = f (k + 1)) ↔ ¬ (f 0 = f k) := by
        cases h0 : f 0 <;> cases hk : f k <;> cases hk1 : f (k + 1) <;> simp_all
      by_cases h0k : f 0 = f k
      · rw [if_pos h0k] at ih
        rw [if_neg (hne0.not.mpr (not_not.mpr h0k))]
        omega
      · rw [if_neg h0k] at ih
        rw [if_pos (hne0.mpr h0k)]
        omega

private lemma evalL_even {L : ℕ} [NeZero L] (hL : 3 ≤ L) (c y : Fin L → Bool) :
    Even (evalL c y) := by
  let f : ℕ → Bool := fun n => y ⟨n % L, Nat.mod_lt n (by omega)⟩
  have hf0L : f 0 = f L := by
    simp [f]
  have hpar := count_ne_parity f L
  rw [if_pos hf0L] at hpar
  have hsw : (Finset.univ.filter (fun i : Fin L => y i ≠ y (i + 1))).card =
      ((Finset.range L).filter (fun n => f n ≠ f (n + 1))).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      refine ⟨i.isLt, ?_⟩
      have h1 : (⟨i.val % L, Nat.mod_lt i.val (by omega)⟩ : Fin L) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have h2 : (⟨(i.val + 1) % L, Nat.mod_lt (i.val + 1) (by omega)⟩ : Fin L) = i + 1 :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)])
      simpa [f, h1, h2] using hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨⟨n, hn.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (⟨n % L, Nat.mod_lt n (by omega)⟩ : Fin L) = ⟨n, hn.1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hn.1)
      have h2 : (⟨(n + 1) % L, Nat.mod_lt (n + 1) (by omega)⟩ : Fin L) = (⟨n, hn.1⟩ : Fin L) + 1 :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)])
      simpa [f, h1, h2] using hn.2
  have hcompl : eqAdj y + (Finset.univ.filter (fun i : Fin L => y i ≠ y (i + 1))).card = L := by
    simpa [eqAdj] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun i : Fin L => y i = y (i + 1))
  rw [even_iff_two_dvd]
  simp only [evalL]
  omega

private lemma evalL_self_ge_four {L : ℕ} [NeZero L] (hL : 3 ≤ L) (c : Fin L → Bool) :
    4 ≤ evalL c c := by
  have hev := evalL_even hL c c
  obtain ⟨r, hr⟩ := hev
  have hge : 3 ≤ evalL c c := by simp [evalL]; omega
  omega

private lemma evalL_not_self_ge_double {L : ℕ} [NeZero L] (c : Fin L → Bool) :
    2 * evalL c c ≤ evalL c (fun i => !c i) := by
  have hd0 : dH c c = 0 := by simp [dH]
  have hdL : dH c (fun i => !c i) = L := by
    have : Finset.univ.filter (fun i : Fin L => c i ≠ !c i) = Finset.univ := by
      ext i; simp [Bool.not_eq_self]
    simp [dH, this]
  have heq : eqAdj (fun i => !c i) = eqAdj c := by
    simp only [eqAdj]
    congr 1
    ext i
    simp [Bool.not_inj]
  have hle : eqAdj c ≤ L := by
    calc eqAdj c ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
      _ = L := by simp
  simp only [evalL, hd0, hdL, heq]
  omega

private lemma dH_update_flip {L : ℕ} (c y : Fin L → Bool) (p : Fin L) (hp : y p = c p) :
    dH c (Function.update y p (!c p)) = dH c y + 1 := by
  have hset : Finset.univ.filter (fun i : Fin L => c i ≠ Function.update y p (!c p) i) =
      insert p (Finset.univ.filter (fun i : Fin L => c i ≠ y i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = p
    · subst hi; simp [Function.update_self, Bool.not_eq_self]
    · simp [Function.update_of_ne hi, hi]
  have hnot : p ∉ Finset.univ.filter (fun i : Fin L => c i ≠ y i) := by
    simp [hp]
  simp only [dH, hset, Finset.card_insert_of_notMem hnot]

private lemma eqAdj_update_step {L : ℕ} [NeZero L] (hL : 3 ≤ L) (y : Fin L → Bool) (p : Fin L) :
    let y' := Function.update y p (!y p)
    (y (p - 1) = y p ∨ y p = y (p + 1)) →
    eqAdj y' ≤ eqAdj y := by
  intro y' hsafe
  have hp_ne_prev : p ≠ p - 1 := by
    intro h
    have h1 : (1 : Fin L) = 0 := by
      have := congrArg (fun x => x - p) h
      have hsub : p - 1 - p = (-1 : Fin L) := by abel
      rw [sub_self, hsub] at this
      exact neg_eq_zero.mp this.symm
    have hv := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
  have hp_ne_next : p ≠ p + 1 := by
    intro h
    have h1 : (1 : Fin L) = 0 := by
      have := congrArg (fun x => x - p) h
      have hsub : p + 1 - p = (1 : Fin L) := by abel
      rw [sub_self, hsub] at this
      exact this.symm
    have hv := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
  have hprev_ne_next : p - 1 ≠ p + 1 := by
    intro h
    have h2 : (2 : Fin L) = 0 := by
      have hsub := congrArg (fun x => x - (p - 1)) h
      have h11 : (1 : Fin L) + 1 = 2 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 2 < L)]
      have htwo : p + 1 - (p - 1) = (1 : Fin L) + 1 := by abel
      rw [sub_self, htwo, h11] at hsub
      exact hsub.symm
    have hv := congrArg Fin.val h2
    have hval2 : (2 : Fin L).val = 2 % L := by rfl
    rw [hval2, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv
    simp at hv
  -- Split Finset.univ into {p - 1, p} and rest
  let S : Finset (Fin L) := {p - 1, p}
  have hcard_eq (f : Fin L → Bool) :
      eqAdj f = (S.filter (fun i => f i = f (i + 1))).card +
        ((Finset.univ \ S).filter (fun i => f i = f (i + 1))).card := by
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint (S.filter (fun i => f i = f (i + 1)))
        ((Finset.univ \ S).filter (fun i => f i = f (i + 1))) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]
    rfl
  have hrest : (Finset.univ \ S).filter (fun i => y' i = y' (i + 1)) =
      (Finset.univ \ S).filter (fun i => y i = y (i + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> rintro ⟨⟨hne1, hne2⟩, h⟩ <;> refine ⟨⟨hne1, hne2⟩, ?_⟩
    · have hi1 : i + 1 ≠ p := fun heq => hne1 (by rw [← heq]; abel)
      simpa [y', Function.update_of_ne hne2, Function.update_of_ne hi1] using h
    · have hi1 : i + 1 ≠ p := fun heq => hne1 (by rw [← heq]; abel)
      simpa [y', Function.update_of_ne hne2, Function.update_of_ne hi1] using h
  rw [hcard_eq y', hcard_eq y, hrest]
  have hS_le : (S.filter (fun i => y' i = y' (i + 1))).card ≤
      (S.filter (fun i => y i = y (i + 1))).card := by
    have hpm1_add : (p - 1) + 1 = p := sub_add_cancel p 1
    have hy'_pm1 : y' (p - 1) = y (p - 1) := Function.update_of_ne hp_ne_prev.symm _ _
    have hy'_p : y' p = !y p := Function.update_self p (!y p) y
    have hy'_p1 : y' (p + 1) = y (p + 1) := Function.update_of_ne hp_ne_next.symm _ _
    have hcardS (f : Fin L → Bool) :
        (S.filter (fun i => f i = f (i + 1))).card =
          (if f (p - 1) = f ((p - 1) + 1) then 1 else 0) + (if f p = f (p + 1) then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_pair hp_ne_prev.symm]
    rw [hcardS y', hcardS y]
    simp only [hpm1_add, hy'_pm1, hy'_p, hy'_p1]
    cases ha : y (p - 1) <;> cases hb : y p <;> cases hc : y (p + 1) <;> simp_all
  omega

private lemma evalL_flip_safe_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) (c y : Fin L → Bool) (p : Fin L)
    (hp : y p = c p) (hsafe : y (p - 1) = y p ∨ y p = y (p + 1)) :
    evalL c (Function.update y p (!c p)) ≤ evalL c y + 2 := by
  have heq : eqAdj (Function.update y p (!c p)) ≤ eqAdj y := by
    rw [← hp]
    exact eqAdj_update_step hL y p hsafe
  have hd : dH c (Function.update y p (!c p)) = dH c y + 1 := dH_update_flip c y p hp
  simp only [evalL, hd]
  omega

/-- Discrete intermediate value theorem for even-valued sequences stepping up by at most 2. -/
private lemma discrete_ivt_even {α : Type*} (val : α → ℕ) (heven : ∀ a, Even (val a))
    (seq : List α) (hne : seq ≠ [])
    (hstep : seq.IsChain (fun a b => val b ≤ val a + 2))
    {T : ℕ} (hTeven : Even T) (hlo : val (seq.head hne) ≤ T) (hhi : T ≤ val (seq.getLast hne)) :
    ∃ a ∈ seq, val a = T := by
  induction seq with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      exact ⟨x, List.mem_cons_self, by omega⟩
    | cons y ys =>
      simp only [List.head_cons] at hlo
      by_cases hx : val x = T
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hxy : val y ≤ val x + 2 := (List.isChain_cons_cons.mp hstep).1
        have hxs_chain : (y :: ys).IsChain (fun a b => val b ≤ val a + 2) :=
          (List.isChain_cons_cons.mp hstep).2
        have hyl : val y ≤ T := by
          obtain ⟨r, hr⟩ := heven x
          obtain ⟨s, hs⟩ := hTeven
          omega
        have hhi' : T ≤ val ((y :: ys).getLast (List.cons_ne_nil y ys)) := by
          simpa using hhi
        obtain ⟨a, ha, hva⟩ := ih (List.cons_ne_nil y ys) hxs_chain hyl hhi'
        exact ⟨a, List.mem_cons_of_mem x ha, hva⟩

/-- Helper: shift invariance of evalL under cyclic rotation of Fin L. -/
private lemma evalL_shift {L : ℕ} [NeZero L] (c y : Fin L → Bool) (s : Fin L) :
    evalL (fun i => c (i + s)) (fun i => y (i + s)) = evalL c y := by
  have hd : dH (fun i => c (i + s)) (fun i => y (i + s)) = dH c y := by
    refine Finset.card_bij (fun i _ => i + s) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; exact hi
    · intro a _ b _ hab; exact add_right_cancel hab
    · intro j hj; refine ⟨j - s, ?_, sub_add_cancel j s⟩
      simp at hj ⊢; simpa [sub_add_cancel] using hj
  have he : eqAdj (fun i => y (i + s)) = eqAdj y := by
    refine Finset.card_bij (fun i _ => i + s) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; rwa [add_right_comm]
    · intro a _ b _ hab; exact add_right_cancel hab
    · intro j hj; refine ⟨j - s, ?_, sub_add_cancel j s⟩
      simp at hj ⊢
      have : j - s + 1 + s = j + 1 := by abel
      rwa [this]
  simp only [evalL, hd, he]

/-- Helper: safe step sequence from state r to !c when c is neither constant nor alternating,
after rotating so c (L - 1) != c 0 and c 0 = c 1. -/
private lemma suffix_safe_chain {L : ℕ} [NeZero L] (hL : 3 ≤ L) (c : Fin L → Bool) :
    ∀ r : ℕ, (hr : r < L) →
      (r = 0 ∨ c ⟨r, hr⟩ ≠ c ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩) →
      ∃ seq : List (Fin L → Bool), ∃ hne : seq ≠ [],
        seq.head hne = (fun i : Fin L => if i.val = 0 ∨ r < i.val then !(c i) else c i) ∧
        seq.getLast hne = (fun i : Fin L => !(c i)) ∧
        seq.IsChain (fun a b => evalL c b ≤ evalL c a + 2) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hbd
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨[fun i => !(c i)], List.cons_ne_nil _ _, ?_, rfl, List.isChain_singleton _⟩
      ext i
      have : i.val = 0 ∨ 0 < i.val := by omega
      simp [this]
    · have hbd' : c ⟨r, hr⟩ ≠ c ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩ := hbd.resolve_left hr0
      -- Find smallest p in [1..r] such that c j = c r for all j in [p..r]
      have hex_p : ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧
          ∀ j (hj : j < L), p ≤ j → j ≤ r → c ⟨j, hj⟩ = c ⟨r, hr⟩ :=
        ⟨r, by omega, le_rfl, fun j hj h1 h2 => by
          have : j = r := by omega
          subst this; rfl⟩
      let p := Nat.find hex_p
      obtain ⟨hp1, hpr, hp_eq⟩ := Nat.find_spec hex_p
      -- Build the list flipping p, p+1, ..., r one by one!
      -- Define st t (for p <= t <= r+1): flipped set is {0} u {i | r < i} u {i | p <= i < t}
      let st : ℕ → (Fin L → Bool) := fun t i =>
        if i.val = 0 ∨ r < i.val ∨ (p ≤ i.val ∧ i.val < t) then !(c i) else c i
      have hst_start : st p = (fun i : Fin L => if i.val = 0 ∨ r < i.val then !(c i) else c i) := by
        ext i; simp only [st]
        have hnot : ¬ (p ≤ i.val ∧ i.val < p) := by omega
        simp [hnot]
      have hst_end : st (r + 1) = (fun i : Fin L => if i.val = 0 ∨ p - 1 < i.val then !(c i) else c i) := by
        ext i; simp only [st]
        have hiff : (i.val = 0 ∨ r < i.val ∨ (p ≤ i.val ∧ i.val < r + 1)) ↔
            (i.val = 0 ∨ p - 1 < i.val) := by omega
        exact if_congr hiff rfl rfl
      have hstep_st : ∀ t, p ≤ t → t ≤ r → evalL c (st (t + 1)) ≤ evalL c (st t) + 2 := by
        intro t hpt htr
        let pt : Fin L := ⟨t, by omega⟩
        have hupd : st (t + 1) = Function.update (st t) pt (!(c pt)) := by
          ext i
          by_cases hi : i = pt
          · subst hi
            have hdisj : pt.val = 0 ∨ r < pt.val ∨ (p ≤ pt.val ∧ pt.val < t + 1) :=
              Or.inr (Or.inr ⟨hpt, by simp [pt]⟩)
            simp only [st, Function.update_self, if_pos hdisj]
          · have hne : i.val ≠ t := fun hv => hi (Fin.ext hv)
            have hiff : (i.val = 0 ∨ r < i.val ∨ (p ≤ i.val ∧ i.val < t + 1)) ↔
                (i.val = 0 ∨ r < i.val ∨ (p ≤ i.val ∧ i.val < t)) := by omega
            simp only [st, Function.update_of_ne hi]
            exact if_congr hiff rfl rfl
        have hst_pt : st t pt = c pt := by
          have hnot : ¬ (pt.val = 0 ∨ r < pt.val ∨ (p ≤ pt.val ∧ pt.val < t)) := by
            simp only [pt]; omega
          simp only [st, if_neg hnot]
        have hsafe : st t (pt - 1) = st t pt ∨ st t pt = st t (pt + 1) := by
          right
          rw [hst_pt]
          have hpt1_val : (pt + 1).val = (t + 1) % L := by
            simp [pt, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
          by_cases hlt : t < r
          · have hmod : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt (by omega)
            have hnot1 : ¬ ((pt + 1).val = 0 ∨ r < (pt + 1).val ∨ (p ≤ (pt + 1).val ∧ (pt + 1).val < t)) := by
              rw [hpt1_val, hmod]; omega
            have hst1 : st t (pt + 1) = c (pt + 1) := by simp only [st, if_neg hnot1]
            rw [hst1]
            have he1 : c pt = c ⟨r, hr⟩ := hp_eq t (by omega) hpt htr
            have he2 : c (pt + 1) = c ⟨r, hr⟩ := by
              have hfin : pt + 1 = ⟨t + 1, by omega⟩ := Fin.ext (by rw [hpt1_val, hmod])
              rw [hfin]
              exact hp_eq (t + 1) (by omega) (by omega) (by omega)
            rw [he1, he2]
          · have htr_eq : t = r := by omega
            have hmem1 : (pt + 1).val = 0 ∨ r < (pt + 1).val := by
              rw [hpt1_val, htr_eq]
              by_cases hlast : r + 1 = L
              · left; rw [hlast, Nat.mod_self]
              · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hst1 : st t (pt + 1) = !(c (pt + 1)) := by
              have hdisj : (pt + 1).val = 0 ∨ r < (pt + 1).val ∨ (p ≤ (pt + 1).val ∧ (pt + 1).val < t) := by
                rcases hmem1 with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              simp only [st, if_pos hdisj]
            rw [hst1]
            have hpt_r : pt = ⟨r, hr⟩ := Fin.ext htr_eq
            have hfin : pt + 1 = ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by simp [hpt1_val, htr_eq])
            rw [hfin, hpt_r]
            exact (bool_ne_iff_not _ _).mp hbd'
        rw [hupd]
        exact evalL_flip_safe_le hL c (st t) pt hst_pt hsafe
      -- Build the segment list [st p, st (p+1), ..., st (r+1)]
      let seg : List (Fin L → Bool) := (List.range (r - p + 2)).map (fun k => st (p + k))
      have hseg_ne : seg ≠ [] := by simp [seg]
      have hseg_head : seg.head hseg_ne = st p := by
        simp [seg, List.head_map, List.range_succ_eq_map]
      have hseg_last : seg.getLast hseg_ne = st (r + 1) := by
        have hlen : 0 < seg.length := List.length_pos_iff.mpr hseg_ne
        rw [List.getLast_eq_getElem]
        simp [seg]
        congr 1; omega
      have hseg_chain : seg.IsChain (fun a b => evalL c b ≤ evalL c a + 2) := by
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [seg, List.length_map, List.length_range] at hi
        simp only [seg, List.getElem_map, List.getElem_range]
        have hadd : p + (i + 1) = (p + i) + 1 := by omega
        rw [hadd]
        exact hstep_st (p + i) (by omega) (by omega)
      -- Recurse on p - 1 < r
      have hpm1_lt : p - 1 < r := by omega
      have hpm1_bd : p - 1 = 0 ∨
          c ⟨p - 1, by omega⟩ ≠ c ⟨(p - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        by_cases hp1_eq : p = 1
        · left; omega
        · right
          intro heq
          have hmod : (p - 1 + 1) % L = p := by
            have : p - 1 + 1 = p := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hcp : c ⟨(p - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = c ⟨r, hr⟩ := by
            have hfin : (⟨(p - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨p, by omega⟩ :=
              Fin.ext hmod
            rw [hfin]
            exact hp_eq p (by omega) le_rfl hpr
          have hmin := Nat.find_min hex_p (show p - 1 < p by omega)
          apply hmin
          refine ⟨by omega, by omega, fun j hj h1 h2 => ?_⟩
          by_cases hjeq : j = p - 1
          · subst hjeq; exact heq.trans hcp
          · exact hp_eq j hj (by omega) h2
      obtain ⟨tail, htail_ne, htail_head, htail_last, htail_chain⟩ :=
        ih (p - 1) hpm1_lt (by omega) hpm1_bd
      -- Splice seg and tail (tail.head = st (r + 1) = seg.getLast)
      cases tail with
      | nil => exact absurd rfl htail_ne
      | cons th tt =>
        simp only [List.head_cons] at htail_head
        have hlink : seg.getLast hseg_ne = th := hseg_last.trans (hst_end.trans htail_head.symm)
        refine ⟨seg ++ tt, List.append_ne_nil_of_left_ne_nil hseg_ne tt, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hseg_ne, hseg_head, hst_start]
        · cases tt with
          | nil =>
            simp only [List.append_nil]
            rw [hlink]
            simpa using htail_last
          | cons t1 ts =>
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil t1 ts)]
            simpa using htail_last
        · cases tt with
          | nil => simpa using hseg_chain
          | cons t1 ts =>
            rw [List.isChain_append]
            refine ⟨hseg_chain, (List.isChain_cons_cons.mp htail_chain).2, ?_⟩
            intro x hx y hy
            have hx' : x = seg.getLast hseg_ne :=
              Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hseg_ne))
            have hy' : y = t1 := Option.some.inj (by simpa using hy.symm)
            rw [hx', hlink, hy']
            exact (List.isChain_cons_cons.mp htail_chain).1

/-- Main arithmetic theorem for Case t = 2: for every L >= 3 and every cyclic binary word c,
there exists y : Fin L -> Bool and k >= 2 with evalL c y = 2^k. -/
private lemma case_t2_arith {L : ℕ} [NeZero L] (hL : 3 ≤ L) (c : Fin L → Bool) :
    ∃ (y : Fin L → Bool) (k : ℕ), 2 ≤ k ∧ evalL c y = 2 ^ k := by
  by_cases hconst : ∀ i : Fin L, c i = c (i + 1)
  · -- Case 1: c is constant
    have hc_all : ∀ i : Fin L, c i = c 0 := by
      intro i
      obtain ⟨n, hn⟩ := i
      induction n with
      | zero => rfl
      | succ m ih =>
        have hm : m < L := by omega
        have hstep := hconst ⟨m, hm⟩
        have hfin : (⟨m, hm⟩ : Fin L) + 1 = ⟨m + 1, hn⟩ :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hn])
        rw [hfin] at hstep
        exact hstep.symm.trans (ih hm)
    let Y : ℕ → (Fin L → Bool) := fun r i => if i.val < r then !(c i) else c i
    have hY0 : evalL c (Y 0) = 2 * L := by
      have hd : dH c (Y 0) = 0 := by simp [dH, Y]
      have he : eqAdj (Y 0) = L := by
        have : Finset.univ.filter (fun i : Fin L => Y 0 i = Y 0 (i + 1)) = Finset.univ := by
          ext i; simp [Y, hconst i]
        simp [eqAdj, this]
      simp [evalL, hd, he]; omega
    have hYL1 : evalL c (Y (L - 1)) = 4 * L - 4 := by
      have hd : dH c (Y (L - 1)) = L - 1 := by
        have hset : Finset.univ.filter (fun i : Fin L => c i ≠ Y (L - 1) i) =
            Finset.univ.erase ⟨L - 1, by omega⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Y]
          by_cases hi : i.val < L - 1
          · have hne : i ≠ ⟨L - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hi, hne]
          · have heq : i = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        simp [dH, hset]
      have he : eqAdj (Y (L - 1)) = L - 2 := by
        let i1 : Fin L := ⟨L - 2, by omega⟩
        let i2 : Fin L := ⟨L - 1, by omega⟩
        have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this; omega
        have hset : Finset.univ.filter (fun i : Fin L => Y (L - 1) i = Y (L - 1) (i + 1)) =
            (Finset.univ.erase i1).erase i2 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Y]
          have hval1 : (i + 1).val = (i.val + 1) % L := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
          by_cases h1 : i = i1
          · subst h1
            have hi1 : i1.val = L - 2 := rfl
            have hlt_mod : L - 2 + 1 < L := by omega
            have hm : (i1 + 1).val = L - 1 := by
              rw [hval1, hi1, Nat.mod_eq_of_lt hlt_mod]; omega
            have hlt1 : i1.val < L - 1 := by omega
            simp [hi12, hm, hlt1, hc_all]
          · by_cases h2 : i = i2
            · subst h2
              have hi2 : i2.val = L - 1 := rfl
              have hm : (i2 + 1).val = 0 := by
                rw [hval1, hi2]
                have hL1 : L - 1 + 1 = L := by omega
                rw [hL1, Nat.mod_self]
              have h0lt : 0 < L - 1 := by omega
              simp [hm, h0lt, i2, hc_all]
            · have hilt : i.val < L - 2 := by
                have hv1 : i.val ≠ L - 2 := fun h => h1 (Fin.ext h)
                have hv2 : i.val ≠ L - 1 := fun h => h2 (Fin.ext h)
                omega
              have hm : (i + 1).val = i.val + 1 := by rw [hval1, Nat.mod_eq_of_lt (by omega)]
              have hlt1 : i.val < L - 1 := by omega
              have hlt2 : (i + 1).val < L - 1 := by omega
              simp [h1, h2, hlt1, hlt2, hc_all]
        have hcard : ((Finset.univ.erase i1).erase i2).card = L - 2 := by
          rw [Finset.card_erase_of_mem (by simp [hi12.symm]), Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp; omega
        simp [eqAdj, hset, hcard]
      simp [evalL, hd, he]; omega
    have hstepY : ∀ r, r + 1 < L → evalL c (Y (r + 1)) ≤ evalL c (Y r) + 2 := by
      intro r hr
      let pr : Fin L := ⟨r, by omega⟩
      have hupd : Y (r + 1) = Function.update (Y r) pr (!(c pr)) := by
        ext i
        by_cases hi : i = pr
        · subst hi; simp [Y, pr, Function.update_self]
        · have hne : i.val ≠ r := fun h => hi (Fin.ext h)
          have hiff : i.val < r + 1 ↔ i.val < r := by omega
          simp [Y, Function.update_of_ne hi, hiff]
      have hYr : Y r pr = c pr := by simp [Y, pr]
      have hsafe : Y r (pr - 1) = Y r pr ∨ Y r pr = Y r (pr + 1) := by
        right
        have hval1 : (pr + 1).val = r + 1 := by
          simp [pr, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hr]
        have hnot : ¬ (pr + 1).val < r := by omega
        simp [Y, pr, hnot, hconst pr]
      rw [hupd]
      exact evalL_flip_safe_le hL c (Y r) pr hYr hsafe
    obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow_two_in_even_interval_sub4 (a := 2 * L) (b := 4 * L - 4)
      (by omega) ⟨L, by ring⟩ (by omega)
    let seq : List (Fin L → Bool) := (List.range L).map Y
    have hne : seq ≠ [] := by simp [seq]; omega
    have hhead : seq.head hne = Y 0 := by
      have : 0 < seq.length := List.length_pos_iff.mpr hne
      rw [List.head_eq_getElem]; simp [seq]
    have hlast : seq.getLast hne = Y (L - 1) := by
      rw [List.getLast_eq_getElem]; simp [seq]
    have hchain : seq.IsChain (fun a b => evalL c b ≤ evalL c a + 2) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [seq, List.length_map, List.length_range] at hi
      simp only [seq, List.getElem_map, List.getElem_range]
      exact hstepY i hi
    have h2k_even : Even (2 ^ k) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      exact ⟨2 ^ m, by ring⟩
    obtain ⟨y, _, hy⟩ := discrete_ivt_even (evalL c) (evalL_even hL c) seq hne hchain h2k_even
      (by rw [hhead, hY0]; exact hlo) (by rw [hlast, hYL1]; exact hhi)
    exact ⟨y, k, hk2, hy⟩
  · by_cases halt : ∀ i : Fin L, c i ≠ c (i + 1)
    · -- Case 2: c is alternating
      have heq0 : eqAdj c = 0 := by
        have : Finset.univ.filter (fun i : Fin L => c i = c (i + 1)) = ∅ := by
          ext i; simp [halt i]
        simp [eqAdj, this]
      have heval_c : evalL c c = L := by simp [evalL, dH, heq0]
      have hL_even : Even L := by rw [← heval_c]; exact evalL_even hL c c
      have hL4 : 4 ≤ L := by obtain ⟨m, hm⟩ := hL_even; omega
      let Y : ℕ → (Fin L → Bool) := fun r i => if i.val < r then !(c i) else c i
      have hY_eval : ∀ r, 1 ≤ r → r ≤ L - 1 → evalL c (Y r) = L + 2 * r + 2 := by
        intro r hr1 hrl
        have hd : dH c (Y r) = r := by
          have hset : Finset.univ.filter (fun i : Fin L => c i ≠ Y r i) =
              Finset.univ.filter (fun i : Fin L => i.val < r) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
            by_cases hi : i.val < r <;> simp [hi, Bool.not_eq_self]
          rw [dH, hset]
          have hbij : (Finset.univ.filter (fun i : Fin L => i.val < r)).card =
              (Finset.range r).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp at hi ⊢; exact hi
            · intro a _ b _ hab; exact Fin.ext hab
            · intro n hn; simp at hn; exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
          rw [hbij, Finset.card_range]
        have he : eqAdj (Y r) = 2 := by
          let i1 : Fin L := ⟨r - 1, by omega⟩
          let i2 : Fin L := ⟨L - 1, by omega⟩
          have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this; omega
          have hset : Finset.univ.filter (fun i : Fin L => Y r i = Y r (i + 1)) = {i1, i2} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Y]
            have hval1 : (i + 1).val = (i.val + 1) % L := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
            have hne_c : c i = !(c (i + 1)) := (bool_ne_iff_not _ _).mp (halt i)
            by_cases h1 : i = i1
            · subst h1
              have hi1 : i1.val = r - 1 := rfl
              have hlt_mod : r - 1 + 1 < L := by omega
              have hm : (i1 + 1).val = r := by
                rw [hval1, hi1, Nat.mod_eq_of_lt hlt_mod]; omega
              have hlt1 : i1.val < r := by simp [i1]; omega
              have hnot2 : ¬ (i1 + 1).val < r := by omega
              simp [hlt1, hnot2, hne_c]
            · by_cases h2 : i = i2
              · subst h2
                have hi2 : i2.val = L - 1 := rfl
                have hm : (i2 + 1).val = 0 := by
                  rw [hval1, hi2]
                  have hL1 : L - 1 + 1 = L := by omega
                  rw [hL1, Nat.mod_self]
                have hnot1 : ¬ i2.val < r := by simp [i2]; omega
                have hlt2 : (i2 + 1).val < r := by omega
                simp [hnot1, hlt2, hne_c]
              · have hne1 : i.val ≠ r - 1 := fun h => h1 (Fin.ext h)
                have hne2 : i.val ≠ L - 1 := fun h => h2 (Fin.ext h)
                have hm : (i + 1).val = i.val + 1 := by rw [hval1, Nat.mod_eq_of_lt (by omega)]
                have hiff : i.val < r ↔ (i + 1).val < r := by omega
                by_cases hi : i.val < r
                · have hi1 : (i + 1).val < r := hiff.mp hi
                  simp [h1, h2, hi, hi1, halt i]
                · have hi1 : ¬ (i + 1).val < r := mt hiff.mpr hi
                  simp [h1, h2, hi, hi1, halt i]
          rw [eqAdj, hset, Finset.card_pair hi12]
        simp [evalL, hd, he]
      let k := Nat.log 2 L
      have hk2 : 2 ≤ k := by
        have := Nat.log_mono_right (b := 2) hL4
        have hlog4 : Nat.log 2 4 = 2 := by decide
        omega
      have hle : 2 ^ k ≤ L := Nat.pow_log_le_self 2 (by omega)
      have hlt : L < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
      by_cases hLpow : L = 2 ^ k
      · exact ⟨c, k, hk2, heval_c.trans hLpow⟩
      · have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hpow_ge8 : 8 ≤ 2 ^ (k + 1) := by
          have : 4 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2
            simpa using this
          omega
        by_cases hmid : L + 4 ≤ 2 ^ (k + 1)
        · -- 2^(k+1) lies in [L + 4, 3 * L], achieved at r = (2^(k+1) - L - 2) / 2
          obtain ⟨m, hm⟩ := hL_even
          let r := (2 ^ (k + 1) - L - 2) / 2
          have hr1 : 1 ≤ r := by omega
          have hrl : r ≤ L - 1 := by omega
          have hev_r : 2 * r = 2 ^ (k + 1) - L - 2 := by omega
          refine ⟨Y r, k + 1, by omega, ?_⟩
          rw [hY_eval r hr1 hrl]
          omega
        · -- L = 2^(k+1) - 2, so 2^(k+2) lies in [L + 4, 3 * L]
          obtain ⟨m, hm⟩ := hL_even
          have hL_eq : L = 2 ^ (k + 1) - 2 := by omega
          have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          let r := (2 ^ (k + 2) - L - 2) / 2
          have hr1 : 1 ≤ r := by omega
          have hrl : r ≤ L - 1 := by omega
          have hev_r : 2 * r = 2 ^ (k + 2) - L - 2 := by omega
          refine ⟨Y r, k + 2, by omega, ?_⟩
          rw [hY_eval r hr1 hrl]
          omega
    · -- Case 3: c is neither constant nor alternating
      push Not at hconst halt
      obtain ⟨a, ha⟩ := hconst -- c a != c (a + 1)
      obtain ⟨b, hb⟩ := halt   -- c b = c (b + 1)
      -- Find i0 with c i0 = c (i0 + 1) and c (i0 - 1) != c i0
      have hex_i0 : ∃ i0 : Fin L, c (i0 - 1) ≠ c i0 ∧ c i0 = c (i0 + 1) := by
        have hstep : ∃ (d : ℕ) (hd : d < L), c (b - ⟨d, hd⟩) = c (b - ⟨d, hd⟩ + 1) ∧
            c (b - ⟨d, hd⟩ - 1) ≠ c (b - ⟨d, hd⟩) := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ (d : ℕ) (hd : d < L), c (b - ⟨d, hd⟩) = c (b - ⟨d, hd⟩ + 1) := by
            intro d
            induction d with
            | zero => intro _; simpa using hb
            | succ m ih =>
              intro hm1
              have hm : m < L := by omega
              have hcur := ih hm
              have hprev := hnone m hm hcur
              have hfin : b - ⟨m + 1, hm1⟩ = b - ⟨m, hm⟩ - 1 := by
                have h1 : (⟨m + 1, hm1⟩ : Fin L) = ⟨m, hm⟩ + 1 :=
                  Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hm1])
                rw [h1]; abel
              rw [hfin, sub_add_cancel]
              exact hprev
          let d := (b - a).val
          have hd : d < L := (b - a).isLt
          have hba : b - ⟨d, hd⟩ = a := by
            have : (⟨d, hd⟩ : Fin L) = b - a := Fin.ext rfl
            rw [this]; abel
          have := hall d hd
          rw [hba] at this
          exact ha this
        obtain ⟨d, hd, h1, h2⟩ := hstep
        exact ⟨b - ⟨d, hd⟩, h2, h1⟩
      obtain ⟨i0, hi0_prev, hi0_next⟩ := hex_i0
      -- Rotate c by i0 so c' (L - 1) != c' 0 and c' 0 = c' 1
      let c' : Fin L → Bool := fun i => c (i + i0)
      have hc'01 : c' 0 = c' 1 := by simpa [c', add_comm] using hi0_next
      have hc'L0 : c' ⟨L - 1, by omega⟩ ≠ c' ⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        have h1 : (⟨L - 1, by omega⟩ : Fin L) + i0 = i0 - 1 := by
          have : (⟨L - 1, by omega⟩ : Fin L) = -1 := by
            apply Fin.ext
            simp [Fin.val_neg, Nat.mod_eq_of_lt (by omega : 1 < L)]; omega
          rw [this]; abel
        have h2 : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + i0 = i0 := by
          have : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = 0 := by
            apply Fin.ext
            have : L - 1 + 1 = L := by omega
            simp [this]
          rw [this, zero_add]
        simpa [c', h1, h2] using hi0_prev
      -- Step 0: flip index 0 from c' to st_init
      let st_init : Fin L → Bool := fun i => if i.val = 0 ∨ L - 1 < i.val then !(c' i) else c' i
      have hstep0 : evalL c' st_init ≤ evalL c' c' + 2 := by
        have hupd : st_init = Function.update c' 0 (!(c' 0)) := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [st_init, Function.update_self]
          · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            have hnot : ¬ (i.val = 0 ∨ L - 1 < i.val) := by omega
            simp only [st_init, Function.update_of_ne hi, if_neg hnot]
        rw [hupd]
        exact evalL_flip_safe_le hL c' c' 0 rfl (Or.inr (by simpa using hc'01))
      obtain ⟨tail, htail_ne, htail_head, htail_last, htail_chain⟩ :=
        suffix_safe_chain hL c' (L - 1) (by omega) (Or.inr hc'L0)
      let full : List (Fin L → Bool) := c' :: tail
      have hfull_ne : full ≠ [] := List.cons_ne_nil _ _
      have hfull_chain : full.IsChain (fun a b => evalL c' b ≤ evalL c' a + 2) := by
        cases tail with
        | nil => exact absurd rfl htail_ne
        | cons th tt =>
          simp only [List.head_cons] at htail_head
          rw [List.isChain_cons_cons]
          exact ⟨htail_head.symm ▸ hstep0, htail_chain⟩
      have hfull_last : full.getLast hfull_ne = fun i => !(c' i) := by
        rw [List.getLast_cons htail_ne]
        exact htail_last
      obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow_two_in_interval
        (evalL_self_ge_four hL c') (evalL_not_self_ge_double c')
      have h2k_even : Even (2 ^ k) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
        exact ⟨2 ^ m, by ring⟩
      obtain ⟨y', _, hy'⟩ := discrete_ivt_even (evalL c') (evalL_even hL c') full hfull_ne
        hfull_chain h2k_even (by simpa [full] using hlo) (by rw [hfull_last]; exact hhi)
      refine ⟨fun i => y' (i - i0), k, hk2, ?_⟩
      have hsh := evalL_shift c (fun i => y' (i - i0)) i0
      have hfun : (fun i : Fin L => y' (i + i0 - i0)) = y' := by ext i; simp
      rw [← hsh, show (fun i => c (i + i0)) = c' from rfl, hfun]
      exact hy'

/- ### Section 2B: Induced cycle lemma and Case t = 2 -/

private lemma exists_induced_cycle_of_deg_ge_two {α : Type} [Fintype α]
    (K : SimpleGraph α) [DecidableRel K.Adj] (hne : Nonempty α) (hdeg : ∀ x : α, 2 ≤ K.degree x) :
    ∃ (L : ℕ) (_ : NeZero L) (hL : 3 ≤ L) (U : Fin L ↪ α),
      (∀ i : Fin L, K.Adj (U i) (U (i + 1))) ∧
      (∀ i j : Fin L, K.Adj (U i) (U j) → j = i + 1 ∨ i = j + 1) := by
  -- Step 1: existence of some cycle of length >= 3 via a longest simple path
  have hex_cyc : ∃ (L : ℕ), ∃ (hL : 3 ≤ L), ∃ U : Fin L ↪ α,
      ∀ i : Fin L, K.Adj (U i) (U ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    let GoodLen (n : ℕ) : Prop :=
      ∃ P : List α, P.length = n ∧ P.Nodup ∧ P.IsChain K.Adj
    have h1 : GoodLen 1 := by
      obtain ⟨x0⟩ := hne
      exact ⟨[x0], rfl, List.nodup_singleton x0, List.isChain_singleton x0⟩
    have hbound : ∀ n, GoodLen n → n ≤ Fintype.card α := by
      rintro n ⟨P, rfl, hnd, _⟩
      exact hnd.length_le_card
    -- Pick maximum valid path length
    let S := (Finset.range (Fintype.card α + 1)).filter GoodLen
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := hbound 1 h1; omega), h1⟩⟩
    let M := S.max' hS_ne
    have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨P, hPlen, hPnd, hPch⟩ := (Finset.mem_filter.mp hM_mem).2
    have hM1 : 1 ≤ M := Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := hbound 1 h1; omega), h1⟩)
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let u := P.head hPne
    -- Every neighbor of u must lie in P, else w :: P is strictly longer
    have hnbr_mem : ∀ w, K.Adj u w → w ∈ P := by
      intro w huw
      by_contra hw
      have hgood : GoodLen (M + 1) := by
        refine ⟨w :: P, by simp [hPlen], List.nodup_cons.mpr ⟨hw, hPnd⟩, ?_⟩
        cases hP : P with
        | nil => exact absurd hP hPne
        | cons x xs =>
          have hu_eq : u = x := by simp [u, hP]
          rw [hu_eq] at huw
          rw [hP] at hPch
          exact List.isChain_cons_cons.mpr ⟨huw.symm, hPch⟩
      have hle := Finset.le_max' S (M + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hbound (M + 1) hgood; omega), hgood⟩)
      omega
    have hM2 : 2 ≤ M := by
      have hpos : 0 < (K.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree]; have := hdeg u; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have huw : K.Adj u w := (K.mem_neighborFinset u w).mp hw
      have hwm : w ∈ P := hnbr_mem w huw
      have hwu : w ≠ u := huw.ne.symm
      cases P with
      | nil => exact absurd rfl hPne
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hwm
          exact absurd hwm hwu
        | cons y ys => simp at hPlen; omega
    -- Pick a neighbor w of u distinct from P[1]
    have hlt1 : 1 < P.length := by omega
    let v1 := P[1]'hlt1
    have hcard_u : 1 < (K.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg u; omega
    obtain ⟨w, hw_mem, hw_ne1⟩ := Finset.exists_mem_ne hcard_u v1
    have huw : K.Adj u w := (K.mem_neighborFinset u w).mp hw_mem
    have hwm : w ∈ P := hnbr_mem w huw
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwm
    have hidx_ne0 : idx ≠ 0 := by
      intro h0; subst h0
      have : w = u := by rw [← hidx_eq]; simpa [u] using (List.head_eq_getElem hPne).symm
      exact huw.ne.symm this
    have hidx_ne1 : idx ≠ 1 := by
      intro h1; subst h1; exact hw_ne1 hidx_eq.symm
    have hidx2 : 2 ≤ idx := by omega
    let emb : Fin (idx + 1) ↪ α :=
      ⟨fun k => P[k.val]'(by omega), fun a b hab => by
        have hfin : (⟨a.val, by omega⟩ : Fin P.length) = ⟨b.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hPnd) hab
        exact Fin.ext (Fin.mk.inj hfin)⟩
    have hemb : ∀ k : Fin (idx + 1), emb k = P[k.val]'(by omega) := fun _ => rfl
    refine ⟨idx + 1, by omega, emb, ?_⟩
    intro i
    rw [hemb, hemb]
    by_cases hi : i.val + 1 < idx + 1
    · have hmod : (i.val + 1) % (idx + 1) = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]
      exact (List.isChain_iff_getElem.mp hPch) i.val (by omega)
    · have hi_eq : i.val = idx := by omega
      simp only [hi_eq, Nat.mod_self, hidx_eq]
      have hp0 : P[0]'(by omega) = u := (List.head_eq_getElem hPne).symm
      rw [hp0]
      exact huw.symm
  -- Step 2: Take minimum L >= 3
  let L := Nat.find hex_cyc
  obtain ⟨hL3, U, hUadj⟩ := Nat.find_spec hex_cyc
  have : NeZero L := ⟨by omega⟩
  have hUstep : ∀ i : Fin L, K.Adj (U i) (U (i + 1)) := by
    intro i
    have hfin : i + 1 = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)])
    rw [hfin]
    exact hUadj i
  refine ⟨L, inferInstance, hL3, U, hUstep, ?_⟩
  -- Step 3: Prove U is chordless by minimality of L
  intro i j hij
  by_contra hbad
  push Not at hbad
  have hne : i ≠ j := fun heq => K.loopless.irrefl (U i) (heq ▸ hij)
  let d := (j - i).val
  have hd_lt : d < L := (j - i).isLt
  have hd0 : d ≠ 0 := by
    intro h0; apply hne
    have : j - i = 0 := Fin.ext h0
    exact (sub_eq_zero.mp this).symm
  have hd1 : d ≠ 1 := by
    intro h1; apply hbad.1
    have : j - i = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt (by omega : 1 < L)] using h1)
    exact eq_add_of_sub_eq' this
  have hdL1 : d ≠ L - 1 := by
    intro hL1; apply hbad.2
    have hj_add : j - i + 1 = 0 := by
      apply Fin.ext
      have hv : (j - i).val = L - 1 := hL1
      simp [Fin.val_add, hv, Nat.mod_eq_of_lt (by omega : 1 < L)]
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]
    have : j + 1 = i := by
      have := congrArg (fun x => x + i) hj_add
      simpa [add_assoc, sub_add_cancel] using this
    exact this.symm
  have hd_ge2 : 2 ≤ d := by omega
  have hd_le : d + 1 < L := by omega
  -- Construct strictly shorter cycle of length d + 1 < L
  apply Nat.find_min hex_cyc hd_le
  let emb2 : Fin (d + 1) ↪ α :=
    ⟨fun k => U (i + (⟨k.val, by omega⟩ : Fin L)), fun a b hab => by
      dsimp only at hab
      have h1 : (⟨a.val, by omega⟩ : Fin L) = ⟨b.val, by omega⟩ := add_left_cancel (U.injective hab)
      exact Fin.ext (Fin.mk.inj h1)⟩
  have hemb2 : ∀ k : Fin (d + 1), emb2 k = U (i + (⟨k.val, by omega⟩ : Fin L)) := fun _ => rfl
  refine ⟨by omega, emb2, ?_⟩
  intro k
  rw [hemb2, hemb2]
  by_cases hk : k.val + 1 < d + 1
  · have hmod : (k.val + 1) % (d + 1) = k.val + 1 := Nat.mod_eq_of_lt hk
    simp only [hmod]
    have hfin : i + (⟨k.val + 1, by omega⟩ : Fin L) = (i + (⟨k.val, by omega⟩ : Fin L)) + 1 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.add_assoc]
    rw [hfin]
    exact hUstep (i + (⟨k.val, by omega⟩ : Fin L))
  · have hk_eq : k.val = d := by omega
    simp only [hk_eq, Nat.mod_self]
    have h1 : i + (⟨d, hd_lt⟩ : Fin L) = j := by
      have : (⟨d, hd_lt⟩ : Fin L) = j - i := Fin.ext rfl
      rw [this]; abel
    have h2 : i + (⟨0, by omega⟩ : Fin L) = i := by simp
    rw [h1, h2]
    exact hij.symm

/-- Canonical Finset of vertices of a 6-cycle copy. -/
private noncomputable def hexVerts {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) : Finset V :=
  Finset.univ.image c

private lemma mem_hexVerts_iff {V : Type} {G : SimpleGraph V} {c : (cycleGraph 6).Copy G} {v : V} :
    v ∈ hexVerts c ↔ ∃ i : Fin 6, c i = v := by
  simp [hexVerts]

/-- Two 6-cycles sharing a 2-path have the same vertex set. -/
private lemma hexVerts_eq_of_two_path {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    {c1 c2 : (cycleGraph 6).Copy G}
    (h0 : c2 0 = c1 0) (h1 : c2 1 = c1 1) (h2 : c2 2 = c1 2) :
    hexVerts c2 = hexVerts c1 := by
  have heq := hex_unique_of_two_path hdeg hvt hcollar c1 c2 h0 h1 h2
  ext v; simp [mem_hexVerts_iff, heq]

/-- If c1 and c2 are 6-cycles both containing an edge (v, u) and another neighbor w of v,
then hexVerts c1 = hexVerts c2. -/
private lemma hexVerts_eq_of_shared_triple {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c1 c2 : (cycleGraph 6).Copy G) {v u w : V} (huw : u ≠ w)
    (hv1 : v ∈ hexVerts c1) (hu1 : u ∈ hexVerts c1) (hw1 : w ∈ hexVerts c1)
    (hv2 : v ∈ hexVerts c2) (hu2 : u ∈ hexVerts c2) (hw2 : w ∈ hexVerts c2)
    (hvu : G.Adj v u) (hvw : G.Adj v w) :
    hexVerts c1 = hexVerts c2 := by
  -- Helper: given c with v, u, w in hexVerts c and v~u, v~w, u!=w, reindex c so c' 0=u, c' 1=v, c' 2=w
  have reindex (c : (cycleGraph 6).Copy G)
      (hv : v ∈ hexVerts c) (hu : u ∈ hexVerts c) (hw : w ∈ hexVerts c) :
      ∃ c' : (cycleGraph 6).Copy G, c' 0 = u ∧ c' 1 = v ∧ c' 2 = w ∧ hexVerts c' = hexVerts c := by
    obtain ⟨iv, hiv⟩ := mem_hexVerts_iff.mp hv
    obtain ⟨wcol, hdisj, hadj, _, _, _⟩ := hcollar c
    have hu_nb : u = c (iv + 1) ∨ u = c (iv + 5) := by
      rcases hex_nbrs hdeg c wcol hdisj hadj iv u (hiv ▸ hvu) with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · obtain ⟨iu, hiu⟩ := mem_hexVerts_iff.mp hu
        exact absurd (hiu.trans h3) (hdisj iu iv)
    have hw_nb : w = c (iv + 1) ∨ w = c (iv + 5) := by
      rcases hex_nbrs hdeg c wcol hdisj hadj iv w (hiv ▸ hvw) with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · obtain ⟨iw, hiw⟩ := mem_hexVerts_iff.mp hw
        exact absurd (hiw.trans h3) (hdisj iw iv)
    have hshift_verts (s : Fin 6) : hexVerts (copy6Shift c s) = hexVerts c := by
      ext x; simp only [mem_hexVerts_iff, copy6Shift_apply]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨s + k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨k - s, by simp⟩
    have hrev_verts (d : (cycleGraph 6).Copy G) : hexVerts (copy6Rev d) = hexVerts d := by
      ext x; simp only [mem_hexVerts_iff, copy6Rev_apply]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨2 - k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨2 - k, by simp⟩
    have h52_all : ∀ k : Fin 6, (k + 5) + 2 = k + 1 := by decide
    have h51_all : ∀ k : Fin 6, (k + 5) + 1 = k := by decide
    rcases hu_nb with hu1 | hu5 <;> rcases hw_nb with hw1 | hw5
    · exact absurd (hu1.trans hw1.symm) huw
    · refine ⟨copy6Rev (copy6Shift c (iv + 5)), ?_, ?_, ?_, by rw [hrev_verts, hshift_verts]⟩
      · simpa [copy6Rev_apply, copy6Shift_apply, h52_all iv] using hu1.symm
      · simpa [copy6Rev_apply, copy6Shift_apply, h51_all iv] using hiv
      · simpa [copy6Rev_apply, copy6Shift_apply] using hw5.symm
    · refine ⟨copy6Shift c (iv + 5), ?_, ?_, ?_, hshift_verts _⟩
      · simpa [copy6Shift_apply] using hu5.symm
      · simpa [copy6Shift_apply, h51_all iv] using hiv
      · simpa [copy6Shift_apply, h52_all iv] using hw1.symm
    · exact absurd (hu5.trans hw5.symm) huw
  obtain ⟨c1', h10, h11, h12, hv1'⟩ := reindex c1 hv1 hu1 hw1
  obtain ⟨c2', h20, h21, h22, hv2'⟩ := reindex c2 hv2 hu2 hw2
  rw [← hv1', ← hv2']
  exact (hexVerts_eq_of_two_path hdeg hvt hcollar (h20.trans h10.symm)
    (h21.trans h11.symm) (h22.trans h12.symm)).symm

/-- Case t = 2: every vertex lies in 2 six-cycles -> heavy edge matching, cubic quotient K,
chordless cycle lift + run-flipping arithmetic theorem yields a power-of-2 cycle. -/
private lemma case_t2_extract_verts {V : Type} [Fintype V] {G : SimpleGraph V}
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (m : V → V) (hm_adj : ∀ v : V, G.Adj v (m v))
    (hex_closed_m : ∀ (c : (cycleGraph 6).Copy G) {v : V}, v ∈ hexVerts c → m v ∈ hexVerts c)
    (hex_std_copy : ∀ (S : Finset V), (∃ c : (cycleGraph 6).Copy G, hexVerts c = S) →
      ∃ c : (cycleGraph 6).Copy G, hexVerts c = S ∧
        col (c 0) = false ∧ col (c 2) = false ∧ col (c 4) = false ∧
        c 1 = m (c 0) ∧ c 3 = m (c 2) ∧ c 5 = m (c 4))
    (hex_share_unique_false : ∀ (H1 H2 : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}),
      H1 ≠ H2 → ∀ x y : V, x ∈ H1.val → x ∈ H2.val → y ∈ H1.val → y ∈ H2.val →
        col x = false → col y = false → x = y)
    (hex_other_of_mem : ∀ (H : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}) (v : V),
      v ∈ H.val → ∃ H' : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S},
        H' ≠ H ∧ v ∈ H'.val ∧ ∀ H'', v ∈ H''.val → H'' = H ∨ H'' = H')
    (L : ℕ) [NeZero L] (hL3 : 3 ≤ L)
    (U : Fin L ↪ {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S})
    (hUstep : ∀ i : Fin L, U i ≠ U (i + 1) ∧ ∃ v, v ∈ (U i).val ∧ v ∈ (U (i + 1)).val)
    (hUchord : ∀ i j : Fin L, (U i ≠ U j ∧ ∃ v, v ∈ (U i).val ∧ v ∈ (U j).val) → j = i + 1 ∨ i = j + 1) :
    ∃ (a b a' b' : Fin L → V),
      (∀ i, col (a i) = false) ∧ (∀ i, col (b i) = true) ∧
      (∀ i, col (a' i) = false) ∧ (∀ i, col (b' i) = true) ∧
      (∀ i, b i = m (a i)) ∧ (∀ i, b' i = m (a' i)) ∧
      Function.Injective a ∧ Function.Injective a' ∧ (∀ i j, a' i ≠ a j) ∧
      (∀ i, (G.Adj (b (i - 1)) (a i) ∧ G.Adj (a (i - 1)) (b' i) ∧ G.Adj (a' i) (b i)) ∨
            (G.Adj (a (i - 1)) (b i) ∧ G.Adj (b (i - 1)) (a' i) ∧ G.Adj (b' i) (a i))) := by
  -- Extract the unique color-false vertex a i in U i ∩ U (i + 1)
  have hex_shared_false : ∀ i : Fin L, ∃ x : V, col x = false ∧ x ∈ (U i).val ∧ x ∈ (U (i + 1)).val := by
    intro i
    obtain ⟨_, v, hv1, hv2⟩ := hUstep i
    by_cases hcv : col v = false
    · exact ⟨v, hcv, hv1, hv2⟩
    · obtain ⟨c1, hc1v⟩ := (U i).property
      obtain ⟨c2, hc2v⟩ := (U (i + 1)).property
      refine ⟨m v, ?_, hc1v ▸ hex_closed_m c1 (hc1v.symm ▸ hv1), hc2v ▸ hex_closed_m c2 (hc2v.symm ▸ hv2)⟩
      have hne : col (m v) = !(col v) := col_ne_of_adj hcol (hm_adj v).symm
      rw [hne]; cases h1 : col v
      · exact absurd h1 hcv
      · rfl
  obtain ⟨a, ha_col, ha_memL, ha_memR⟩ :
      ∃ a : Fin L → V, (∀ i, col (a i) = false) ∧ (∀ i, a i ∈ (U i).val) ∧ (∀ i, a i ∈ (U (i + 1)).val) :=
    ⟨fun i => Classical.choose (hex_shared_false i),
      fun i => (Classical.choose_spec (hex_shared_false i)).1,
      fun i => (Classical.choose_spec (hex_shared_false i)).2.1,
      fun i => (Classical.choose_spec (hex_shared_false i)).2.2⟩
  let b : Fin L → V := fun i => m (a i)
  have hb_col : ∀ i, col (b i) = true := fun i => by
    have hne : col (b i) = !(col (a i)) := col_ne_of_adj hcol (hm_adj (a i)).symm
    rw [hne, ha_col i]; rfl
  -- Extract the third color-false vertex a' i in U i (distinct from a (i - 1) and a i)
  have hex_third_false : ∀ i : Fin L, ∃ x : V, col x = false ∧ x ∈ (U i).val ∧
      x ≠ a (i - 1) ∧ x ≠ a i ∧
      ((G.Adj (b (i - 1)) (a i) ∧ G.Adj (a (i - 1)) (m x) ∧ G.Adj x (b i)) ∨
       (G.Adj (a (i - 1)) (b i) ∧ G.Adj (b (i - 1)) x ∧ G.Adj (m x) (a i))) := by
    intro i
    obtain ⟨c, hcv, hc0, hc2, hc4, hm0, hm2, hm4⟩ := hex_std_copy (U i).val (U i).property
    have hmem_prev : a (i - 1) ∈ hexVerts c := by
      have : (i - 1) + 1 = i := sub_add_cancel i 1
      simpa [hcv, this] using ha_memR (i - 1)
    have hmem_curr : a i ∈ hexVerts c := hcv.symm ▸ ha_memL i
    have hne_ai : a (i - 1) ≠ a i := by
      intro heq
      obtain ⟨_, _, _, huniq⟩ := hex_other_of_mem (U i) (a i) (ha_memL i)
      -- Both U (i - 1) and U (i + 1) contain a i and differ from U i
      have hUi_ne_prev : U (i - 1) ≠ U i := (hUstep (i - 1)).1 ∘ by
        have : (i - 1) + 1 = i := sub_add_cancel i 1; simp [this]
      have hUi_ne_next : U (i + 1) ≠ U i := (hUstep i).1.symm
      have hpm : U (i - 1) ≠ U (i + 1) := by
        intro h
        have h1 := U.injective h
        have h2 : (2 : Fin L) = 0 := by
          have hsub := congrArg (fun x => x - (i - 1)) h1
          have htwo : i + 1 - (i - 1) = (1 : Fin L) + 1 := by abel
          have h11 : (1 : Fin L) + 1 = 2 := by
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 2 < L)]
          rw [sub_self, htwo, h11] at hsub; exact hsub.symm
        have hv := congrArg Fin.val h2
        have hval2 : (2 : Fin L).val = 2 % L := rfl
        rw [hval2, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv; simp at hv
      have hprev_mem : a i ∈ (U (i - 1)).val := heq ▸ ha_memL (i - 1)
      have hnext_mem : a i ∈ (U (i + 1)).val := ha_memR i
      rcases huniq (U (i - 1)) hprev_mem with h1 | h1
      · exact hUi_ne_prev h1
      · rcases huniq (U (i + 1)) hnext_mem with h2 | h2
        · exact hUi_ne_next h2
        · exact hpm (h1.trans h2.symm)
    have false_idx {z : V} (hz : z ∈ hexVerts c) (hcz : col z = false) :
        z = c 0 ∨ z = c 2 ∨ z = c 4 := by
      obtain ⟨k, rfl⟩ := mem_hexVerts_iff.mp hz
      have hc1 : col (c 1) = true := by
        have h := col_ne_of_adj hcol (copy6_adj_next c 0).symm
        change col (c 1) = !(col (c 0)) at h; rw [h, hc0]; rfl
      have hc3 : col (c 3) = true := by
        have h := col_ne_of_adj hcol (copy6_adj_next c 2).symm
        change col (c 3) = !(col (c 2)) at h; rw [h, hc2]; rfl
      have hc5 : col (c 5) = true := by
        have h := col_ne_of_adj hcol (copy6_adj_next c 4).symm
        change col (c 5) = !(col (c 4)) at h; rw [h, hc4]; rfl
      fin_cases k
      · exact Or.inl rfl
      · change col (c 1) = false at hcz; rw [hc1] at hcz; exact absurd hcz (by decide)
      · exact Or.inr (Or.inl rfl)
      · change col (c 3) = false at hcz; rw [hc3] at hcz; exact absurd hcz (by decide)
      · exact Or.inr (Or.inr rfl)
      · change col (c 5) = false at hcz; rw [hc5] at hcz; exact absurd hcz (by decide)
    have h02 : c 0 ≠ c 2 := fun h => by have := c.injective h; revert this; decide
    have h04 : c 0 ≠ c 4 := fun h => by have := c.injective h; revert this; decide
    have h24 : c 2 ≠ c 4 := fun h => by have := c.injective h; revert this; decide
    have e12 : G.Adj (m (c 0)) (c 2) := by rw [← hm0]; exact copy6_adj_next c 1
    have e34 : G.Adj (m (c 2)) (c 4) := by rw [← hm2]; exact copy6_adj_next c 3
    have e50 : G.Adj (m (c 4)) (c 0) := by rw [← hm4]; exact copy6_adj_next c 5
    rcases false_idx hmem_prev (ha_col (i - 1)) with hp | hp | hp <;>
      rcases false_idx hmem_curr (ha_col i) with hc | hc | hc
    · exact absurd (hp.trans hc.symm) hne_ai
    · refine ⟨c 4, hc4, hcv ▸ mem_hexVerts_iff.mpr ⟨4, rfl⟩,
        by rw [hp]; exact h04.symm, by rw [hc]; exact h24.symm,
        Or.inl ⟨by simp [b, hp, hc, e12], by rw [hp]; exact e50.symm, by simp [b, hc, e34.symm]⟩⟩
    · refine ⟨c 2, hc2, hcv ▸ mem_hexVerts_iff.mpr ⟨2, rfl⟩,
        by rw [hp]; exact h02.symm, by rw [hc]; exact h24,
        Or.inr ⟨by simp [b, hp, hc, e50.symm], by simp [b, hp, e12], by rw [hc]; exact e34⟩⟩
    · refine ⟨c 4, hc4, hcv ▸ mem_hexVerts_iff.mpr ⟨4, rfl⟩,
        by rw [hp]; exact h24.symm, by rw [hc]; exact h04.symm,
        Or.inr ⟨by simp [b, hp, hc, e12.symm], by simp [b, hp, e34], by rw [hc]; exact e50⟩⟩
    · exact absurd (hp.trans hc.symm) hne_ai
    · refine ⟨c 0, hc0, hcv ▸ mem_hexVerts_iff.mpr ⟨0, rfl⟩,
        by rw [hp]; exact h02, by rw [hc]; exact h04,
        Or.inl ⟨by simp [b, hp, hc, e34], by rw [hp]; exact e12.symm, by simp [b, hc, e50.symm]⟩⟩
    · refine ⟨c 2, hc2, hcv ▸ mem_hexVerts_iff.mpr ⟨2, rfl⟩,
        by rw [hp]; exact h24, by rw [hc]; exact h02.symm,
        Or.inl ⟨by simp [b, hp, hc, e50], by rw [hp]; exact e34.symm, by simp [b, hc, e12.symm]⟩⟩
    · refine ⟨c 0, hc0, hcv ▸ mem_hexVerts_iff.mpr ⟨0, rfl⟩,
        by rw [hp]; exact h04, by rw [hc]; exact h02,
        Or.inr ⟨by simp [b, hp, hc, e34.symm], by simp [b, hp, e50], by rw [hc]; exact e12⟩⟩
    · exact absurd (hp.trans hc.symm) hne_ai
  obtain ⟨a', ha'_col, ha'_mem, ha'_ne_prev, ha'_ne_curr, ha'_or⟩ :
      ∃ a' : Fin L → V, (∀ i, col (a' i) = false) ∧ (∀ i, a' i ∈ (U i).val) ∧
        (∀ i, a' i ≠ a (i - 1)) ∧ (∀ i, a' i ≠ a i) ∧
        (∀ i, (G.Adj (b (i - 1)) (a i) ∧ G.Adj (a (i - 1)) (m (a' i)) ∧ G.Adj (a' i) (b i)) ∨
              (G.Adj (a (i - 1)) (b i) ∧ G.Adj (b (i - 1)) (a' i) ∧ G.Adj (m (a' i)) (a i))) :=
    ⟨fun i => Classical.choose (hex_third_false i),
      fun i => (Classical.choose_spec (hex_third_false i)).1,
      fun i => (Classical.choose_spec (hex_third_false i)).2.1,
      fun i => (Classical.choose_spec (hex_third_false i)).2.2.1,
      fun i => (Classical.choose_spec (hex_third_false i)).2.2.2.1,
      fun i => (Classical.choose_spec (hex_third_false i)).2.2.2.2⟩
  let b' : Fin L → V := fun i => m (a' i)
  have hb'_col : ∀ i, col (b' i) = true := fun i => by
    have hne : col (b' i) = !(col (a' i)) := col_ne_of_adj hcol (hm_adj (a' i)).symm
    rw [hne, ha'_col i]; rfl
  -- Pairwise distinctness of all 2L color-false vertices a i and a' i
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨_, _, _, huniq⟩ := hex_other_of_mem (U i) (a i) (ha_memL i)
    -- Every U k containing a i is either U i or U (i + 1)
    have hmem_two (k : Fin L) (hk : a i ∈ (U k).val) : k = i ∨ k = i + 1 := by
      rcases huniq (U k) hk with h1 | h1
      · exact Or.inl (U.injective h1)
      · rcases huniq (U (i + 1)) (ha_memR i) with h2 | h2
        · exact absurd h2 (hUstep i).1.symm
        · exact Or.inr (U.injective (h1.trans h2.symm))
    have hj1 := hmem_two j (hij ▸ ha_memL j)
    have hj2 := hmem_two (j + 1) (hij ▸ ha_memR j)
    rcases hj1 with rfl | hj1'
    · exact hne rfl
    · rcases hj2 with hj2' | hj2'
      · have h2 : (2 : Fin L) = 0 := by
          have hsub := congrArg (fun x => x - i) (hj2'.symm.trans (by rw [hj1']))
          have htwo : i + 1 + 1 - i = (1 : Fin L) + 1 := by abel
          have h11 : (1 : Fin L) + 1 = 2 := by
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 2 < L)]
          rw [sub_self, htwo, h11] at hsub; exact hsub.symm
        have hv := congrArg Fin.val h2
        have hval2 : (2 : Fin L).val = 2 % L := rfl
        rw [hval2, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv; simp at hv
      · exact hne (add_right_cancel hj2').symm
  have ha'_ne_a : ∀ i j : Fin L, a' i ≠ a j := by
    intro i j heq
    obtain ⟨_, _, _, huniq⟩ := hex_other_of_mem (U j) (a j) (ha_memL j)
    have hmem_i : a j ∈ (U i).val := heq ▸ ha'_mem i
    rcases huniq (U i) hmem_i with h1 | h1
    · have hij : i = j := U.injective h1
      subst hij; exact ha'_ne_curr i heq
    · rcases huniq (U (j + 1)) (ha_memR j) with h2 | h2
      · exact (hUstep j).1.symm h2
      · have hij : i = j + 1 := U.injective (h1.trans h2.symm)
        have hji : j = i - 1 := by rw [hij]; abel
        rw [hji] at heq
        exact ha'_ne_prev i heq
  have ha'_inj : Function.Injective a' := by
    intro i j hij
    by_contra hne
    have hadj : U i ≠ U j ∧ ∃ v, v ∈ (U i).val ∧ v ∈ (U j).val := ⟨fun h => hne (U.injective h), a' i, ha'_mem i, hij ▸ ha'_mem j⟩
    rcases hUchord i j hadj with rfl | rfl
    · have heq := hex_share_unique_false (U i) (U (i + 1)) (hUstep i).1 (a' i) (a i)
        (ha'_mem i) (hij ▸ ha'_mem (i + 1)) (ha_memL i) (ha_memR i) (ha'_col i) (ha_col i)
      exact ha'_ne_curr i heq
    · have heq := hex_share_unique_false (U j) (U (j + 1)) (hUstep j).1 (a' (j + 1)) (a j)
        (hij.symm ▸ ha'_mem j) (ha'_mem (j + 1)) (ha_memL j) (ha_memR j) (ha'_col (j + 1)) (ha_col j)
      have hj : a j = a ((j + 1) - 1) := congrArg a (by abel)
      exact ha'_ne_prev (j + 1) (heq.trans hj)
  exact ⟨a, b, a', b', ha_col, hb_col, ha'_col, hb'_col, fun _ => rfl, fun _ => rfl,
    ha_inj, ha'_inj, ha'_ne_a, ha'_or⟩

private lemma case_t2_lift_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (m : V → V) (hm_adj : ∀ v : V, G.Adj v (m v)) (hm_symm : ∀ v : V, m (m v) = v)
    (hex_closed_m : ∀ (c : (cycleGraph 6).Copy G) {v : V}, v ∈ hexVerts c → m v ∈ hexVerts c)
    (hex_std_copy : ∀ (S : Finset V), (∃ c : (cycleGraph 6).Copy G, hexVerts c = S) →
      ∃ c : (cycleGraph 6).Copy G, hexVerts c = S ∧
        col (c 0) = false ∧ col (c 2) = false ∧ col (c 4) = false ∧
        c 1 = m (c 0) ∧ c 3 = m (c 2) ∧ c 5 = m (c 4))
    (hex_share_unique_false : ∀ (H1 H2 : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}),
      H1 ≠ H2 → ∀ x y : V, x ∈ H1.val → x ∈ H2.val → y ∈ H1.val → y ∈ H2.val →
        col x = false → col y = false → x = y)
    (hex_other_of_mem : ∀ (H : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}) (v : V),
      v ∈ H.val → ∃ H' : {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S},
        H' ≠ H ∧ v ∈ H'.val ∧ ∀ H'', v ∈ H''.val → H'' = H ∨ H'' = H')
    (L : ℕ) [NeZero L] (hL3 : 3 ≤ L)
    (U : Fin L ↪ {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S})
    (hUstep : ∀ i : Fin L, U i ≠ U (i + 1) ∧ ∃ v, v ∈ (U i).val ∧ v ∈ (U (i + 1)).val)
    (hUchord : ∀ i j : Fin L, (U i ≠ U j ∧ ∃ v, v ∈ (U i).val ∧ v ∈ (U j).val) → j = i + 1 ∨ i = j + 1) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨a, b, a', b', ha_col, hb_col, ha'_col, hb'_col, hb_eq, hb'_eq,
    ha_inj, ha'_inj, ha'_ne_a, ha'_or⟩ :=
    case_t2_extract_verts col hcol m hm_adj hex_closed_m hex_std_copy
      hex_share_unique_false hex_other_of_mem L hL3 U hUstep hUchord
  -- Define cyclic word c : Fin L -> Bool and apply case_t2_arith!
  let c : Fin L → Bool := fun i =>
    if G.Adj (b (i - 1)) (a i) ∧ G.Adj (a (i - 1)) (b' i) ∧ G.Adj (a' i) (b i) then false else true
  have hc_false : ∀ i, c i = false →
      G.Adj (b (i - 1)) (a i) ∧ G.Adj (a (i - 1)) (b' i) ∧ G.Adj (a' i) (b i) := by
    intro i h; simp only [c] at h; split_ifs at h with hcond; exact hcond
  have hc_true : ∀ i, c i = true →
      G.Adj (a (i - 1)) (b i) ∧ G.Adj (b (i - 1)) (a' i) ∧ G.Adj (b' i) (a i) := by
    intro i h; simp only [c] at h; split_ifs at h with hcond; exact (ha'_or i).resolve_left hcond
  obtain ⟨y, k, hk2, hy_eval⟩ := case_t2_arith hL3 c
  -- Build the lifted cycle via seg i = mid i ++ end i
  let inV : Fin L → V := fun i => if y i = false then b (i - 1) else a (i - 1)
  let outV : Fin L → V := fun i => if y i = false then a i else b i
  let mid : Fin L → List V := fun i =>
    if c i = y i then []
    else if y i = true then [b' i, a' i]
    else [a' i, b' i]
  let endL : Fin L → List V := fun i =>
    if y i = y (i + 1) then [outV i, inV (i + 1)] else [outV i]
  let seg : Fin L → List V := fun i => mid i ++ endL i
  let walk : List V := (List.finRange L).flatMap seg
  -- Helper: vertices of seg i belong only to {a' i, b' i, a i, b i}
  have hseg_mem : ∀ (i : Fin L) (v : V), v ∈ seg i →
      v = a' i ∨ v = b' i ∨ v = a i ∨ v = b i := by
    intro i v hv
    simp only [seg, List.mem_append] at hv
    rcases hv with hm | he
    · simp only [mid] at hm
      split_ifs at hm <;> simp at hm
      · rcases hm with rfl | rfl <;> tauto
      · rcases hm with rfl | rfl <;> tauto
    · have hi_sub : (i + 1) - 1 = i := by abel
      simp only [endL, outV, inV, hi_sub] at he
      split_ifs at he <;> simp at he <;> rcases he with rfl | rfl <;> tauto
  -- Disjointness of seg i and seg j for i != j
  have hseg_disj : ∀ i j : Fin L, i ≠ j → List.Disjoint (seg i) (seg j) := by
    intro i j hij v hvi hvj
    have h1 := hseg_mem i v hvi
    have h2 := hseg_mem j v hvj
    have hnb {x y : V} (hx : col x = false) (hy : col y = true) : x ≠ y := by
      intro h; rw [h, hy] at hx; exact Bool.false_ne_true hx.symm
    have hbm_inj : Function.Injective b := fun p q h => ha_inj (by
      have := congrArg m h; simpa [hb_eq, hm_symm] using this)
    have hb'm_inj : Function.Injective b' := fun p q h => ha'_inj (by
      have := congrArg m h; simpa [hb'_eq, hm_symm] using this)
    have hb'_ne_b : ∀ p q, b' p ≠ b q := fun p q h => ha'_ne_a p q (by
      have := congrArg m h; simpa [hb_eq, hb'_eq, hm_symm] using this)
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with heq | heq | heq | heq
    · exact hij (ha'_inj heq)
    · exact hnb (ha'_col i) (hb'_col j) heq
    · exact ha'_ne_a i j heq
    · exact hnb (ha'_col i) (hb_col j) heq
    · exact hnb (ha'_col j) (hb'_col i) heq.symm
    · exact hij (hb'm_inj heq)
    · exact hnb (ha_col j) (hb'_col i) heq.symm
    · exact hb'_ne_b i j heq
    · exact ha'_ne_a j i heq.symm
    · exact hnb (ha_col i) (hb'_col j) heq
    · exact hij (ha_inj heq)
    · exact hnb (ha_col i) (hb_col j) heq
    · exact hnb (ha'_col j) (hb_col i) heq.symm
    · exact hb'_ne_b j i heq.symm
    · exact hnb (ha_col j) (hb_col i) heq.symm
    · exact hij (hbm_inj heq)
  -- Each seg i is Nodup, nonempty, IsChain G.Adj, has last = inV (i + 1), and inV i ~ head (seg i)
  have hseg_ne : ∀ i : Fin L, seg i ≠ [] := by
    intro i; simp only [seg, endL]; split_ifs <;> simp
  have hseg_nodup : ∀ i : Fin L, (seg i).Nodup := by
    intro i
    have hnb {x y : V} (hx : col x = false) (hy : col y = true) : x ≠ y := by
      intro h; rw [h, hy] at hx; exact Bool.false_ne_true hx.symm
    have h1 : a' i ≠ b' i := hnb (ha'_col i) (hb'_col i)
    have h2 : a' i ≠ a i := ha'_ne_a i i
    have h3 : a' i ≠ b i := hnb (ha'_col i) (hb_col i)
    have h4 : b' i ≠ a i := (hnb (ha_col i) (hb'_col i)).symm
    have h5 : b' i ≠ b i := fun h => ha'_ne_a i i (by
      have := congrArg m h; simpa [hb_eq, hb'_eq, hm_symm] using this)
    have h6 : a i ≠ b i := hnb (ha_col i) (hb_col i)
    have hi_sub : (i + 1) - 1 = i := by abel
    simp only [seg, mid, endL, outV, inV, hi_sub]
    cases hci : c i <;> cases hyi : y i <;> cases hyi1 : y (i + 1) <;>
      simp [h1, h1.symm, h2, h3, h4, h5, h6, h6.symm]
  have hseg_last : ∀ i : Fin L, (seg i).getLast (hseg_ne i) = inV (i + 1) := by
    intro i
    have hi_sub : (i + 1) - 1 = i := by abel
    simp only [seg]
    have hend_ne : endL i ≠ [] := by simp only [endL]; split_ifs <;> simp
    rw [List.getLast_append_of_ne_nil _ hend_ne]
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hend_ne]
    simp only [endL, outV, inV, hi_sub]
    cases hyi : y i <;> cases hyi1 : y (i + 1) <;> simp
  have hseg_chain_and_head : ∀ i : Fin L,
      (seg i).IsChain G.Adj ∧ G.Adj (inV i) ((seg i).head (hseg_ne i)) := by
    intro i
    have ha_b : G.Adj (a i) (b i) := by rw [hb_eq i]; exact hm_adj (a i)
    have ha'_b' : G.Adj (a' i) (b' i) := by rw [hb'_eq i]; exact hm_adj (a' i)
    cases hci : c i
    · obtain ⟨hba, hab', ha'b⟩ := hc_false i hci
      cases hyi : y i <;> cases hyi1 : y (i + 1) <;>
        simp [seg, mid, endL, outV, inV, hci, hyi, hyi1,
          hba, hab', ha'b, ha_b, ha_b.symm, ha'_b'.symm]
    · obtain ⟨hab, hba', hb'a⟩ := hc_true i hci
      cases hyi : y i <;> cases hyi1 : y (i + 1) <;>
        simp [seg, mid, endL, outV, inV, hci, hyi, hyi1,
          hab, hba', hb'a, ha_b, ha_b.symm, ha'_b']
  -- Length of walk = evalL c y = 2 ^ k
  have hwalk_len : walk.length = evalL c y := by
    have hseg_len : ∀ i : Fin L, (seg i).length =
        1 + (if c i ≠ y i then 2 else 0) + (if y i = y (i + 1) then 1 else 0) := by
      intro i
      simp only [seg, mid, endL, List.length_append]
      cases hci : c i <;> cases hyi : y i <;> cases hyi1 : y (i + 1) <;> simp
    rw [show walk = (List.finRange L).flatMap seg from rfl, List.length_flatMap]
    have hsum : ((List.finRange L).map (fun i => (seg i).length)).sum =
        ∑ i : Fin L, (seg i).length := by
      rw [← Fin.sum_univ_def]
    rw [hsum]
    have hrewrite : ∑ i : Fin L, (seg i).length =
        ∑ i : Fin L, (1 + (if c i ≠ y i then 2 else 0) + (if y i = y (i + 1) then 1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => hseg_len i)
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ _i : Fin L, 1) = L := by simp
    have h2 : (∑ i : Fin L, if c i ≠ y i then 2 else 0) = 2 * dH c y := by
      simp only [dH, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> omega
    have h3 : (∑ i : Fin L, if y i = y (i + 1) then 1 else 0) = eqAdj y := by
      rw [eqAdj, Finset.card_filter]
    rw [h1, h2, h3]
    rfl
  -- Nodup of walk
  have hwalk_nodup : walk.Nodup := by
    rw [show walk = (List.finRange L).flatMap seg from rfl, List.nodup_flatMap]
    refine ⟨fun i _ => hseg_nodup i, ?_⟩
    exact (List.nodup_finRange L).imp_of_mem (fun {i j} _ _ hij => hseg_disj i j hij)
  -- Helper for flatMap of nonempty chains with consecutive links
  have hflat_chain : ∀ (ls : List (Fin L)), ls.IsChain (fun i j => j = i + 1) →
      (ls.flatMap seg).IsChain G.Adj := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons i rest ih =>
      intro hch
      cases rest with
      | nil => simpa using (hseg_chain_and_head i).1
      | cons j ts =>
        simp only [List.flatMap_cons]
        have hj_eq : j = i + 1 := (List.isChain_cons_cons.mp hch).1
        have hrest_ch : ((j :: ts).flatMap seg).IsChain G.Adj := ih (List.isChain_cons_cons.mp hch).2
        rw [List.isChain_append]
        refine ⟨(hseg_chain_and_head i).1, hrest_ch, ?_⟩
        intro x hx y hy
        have hx' : x = inV (i + 1) := by
          have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast (hseg_ne i)))
          rw [this, hseg_last i]
        have hrest_ne : (j :: ts).flatMap seg ≠ [] := by
          simp only [List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil (hseg_ne j) _
        have hy' : y = (seg j).head (hseg_ne j) := by
          have := Option.some.inj (hy.symm.trans (List.head?_eq_some_head hrest_ne))
          rw [this]
          simp only [List.flatMap_cons, List.head_append_of_ne_nil (hseg_ne j)]
        rw [hx', ← hj_eq, hy']
        exact (hseg_chain_and_head j).2
  have hfinRange_chain : (List.finRange L).IsChain (fun i j => j = i + 1) := by
    rw [List.isChain_iff_getElem]
    intro idx hidx
    simp only [List.length_finRange] at hidx
    simp only [List.getElem_finRange]
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hidx]
  have hwalk_chain : walk.IsChain G.Adj := hflat_chain (List.finRange L) hfinRange_chain
  have hwalk_len3 : 3 ≤ walk.length := by
    rw [hwalk_len, hy_eval]
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2
    have h4 : 4 ≤ 2 ^ k := by simpa using this
    omega
  have hwalk_close : ∀ h : walk ≠ [], G.Adj (walk.getLast h) (walk.head h) := by
    intro hne
    -- First element of finRange L is 0, last element is ⟨L - 1, _⟩
    have hfr_ne : List.finRange L ≠ [] := by
      rw [← List.length_pos_iff, List.length_finRange]; omega
    have hhead_w : walk.head hne = (seg 0).head (hseg_ne 0) := by
      have h0 : (List.finRange L).head hfr_ne = 0 := by
        rw [List.head_eq_getElem]; exact Fin.ext (by simp)
      have hfr_eq : List.finRange L = 0 :: (List.finRange L).tail := by
        rw [← h0, List.cons_head_tail hfr_ne]
      have hw_eq : walk = seg 0 ++ ((List.finRange L).tail).flatMap seg := by
        conv_lhs => rw [show walk = (List.finRange L).flatMap seg from rfl, hfr_eq]
        rw [List.flatMap_cons]
      have h1 : (seg 0 ++ ((List.finRange L).tail).flatMap seg).head (hw_eq ▸ hne) =
          (seg 0).head (hseg_ne 0) := List.head_append_of_ne_nil (hseg_ne 0)
      simpa [hw_eq] using h1
    have hlast_w : walk.getLast hne = inV 0 := by
      have hfr_last : (List.finRange L).getLast hfr_ne = ⟨L - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]; simp
      have hfr_eq : List.finRange L = (List.finRange L).dropLast ++ [⟨L - 1, by omega⟩] := by
        rw [← hfr_last, List.dropLast_append_getLast hfr_ne]
      have hw_eq : walk = ((List.finRange L).dropLast).flatMap seg ++ seg ⟨L - 1, by omega⟩ := by
        conv_lhs => rw [show walk = (List.finRange L).flatMap seg from rfl, hfr_eq]
        rw [List.flatMap_append, List.flatMap_singleton]
      have h1 : (((List.finRange L).dropLast).flatMap seg ++ seg ⟨L - 1, by omega⟩).getLast (hw_eq ▸ hne) =
          (seg ⟨L - 1, by omega⟩).getLast (hseg_ne _) := List.getLast_append_of_ne_nil _ (hseg_ne _)
      have hfin0 : (⟨L - 1, by omega⟩ : Fin L) + 1 = 0 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      have hlast_eq : walk.getLast hne = (seg ⟨L - 1, by omega⟩).getLast (hseg_ne _) := by
        simpa [hw_eq] using h1
      rw [hlast_eq, hseg_last, hfin0]
    rw [hhead_w, hlast_w]
    exact (hseg_chain_and_head 0).2
  have hcyc := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G walk hwalk_len3 hwalk_nodup
    hwalk_chain hwalk_close
  rw [hwalk_len, hy_eval] at hcyc
  exact ⟨k, hk2, hcyc⟩

private lemma case_t2 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (hnc4 : ¬ cycleGraph 4 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (hneV : Nonempty V)
    (ht2 : ∀ v : V, (hexPairs G v).card = 2) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
  -- Step 1: Unique heavy neighbor m v at every vertex v
  have hex_heavy : ∀ v : V, ∃ u : V, G.Adj v u ∧
      (∀ w, G.Adj v w → w ≠ u → InHex G v u w) ∧
      (∀ w1 w2, G.Adj v w1 → G.Adj v w2 → w1 ≠ u → w2 ≠ u → ¬ InHex G v w1 w2) := by
    intro v
    obtain ⟨a, b, d, hva, hvb, hvd, hab, had, hbd⟩ := exists_three_nbrs hdeg v
    have hsub : hexPairs G v ⊆ {{a, b}, {a, d}, {b, d}} := by
      intro p hp
      simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp
      obtain ⟨_, x, y, rfl, hih⟩ := hp
      have hx := cubic_three_nbrs hdeg hva hvb hvd hab had hbd x hih.2.1
      have hy := cubic_three_nbrs hdeg hva hvb hvd hab had hbd y hih.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hih.1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hih.1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact absurd rfl hih.1
    have hmem_iff (x y : V) (hxy : x ≠ y) (hx : G.Adj v x) (hy : G.Adj v y) :
        ({x, y} : Finset V) ∈ hexPairs G v ↔ InHex G v x y := by
      simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨_, x', y', heq, hih⟩
        have hxm : x ∈ ({x', y'} : Finset V) := heq ▸ Finset.mem_insert_self _ _
        have hym : y ∈ ({x', y'} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
        rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
        · exact absurd rfl hxy
        · exact hih
        · exact inHex_symm hih
        · exact absurd rfl hxy
      · intro hih
        refine ⟨⟨?_, Finset.card_pair hxy⟩, x, y, rfl, hih⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
    have hp_ne1 : ({a, b} : Finset V) ≠ {a, d} := fun h => by
      have : b ∈ ({a, d} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp [hab.symm, hbd] at this
    have hp_ne2 : ({a, b} : Finset V) ≠ {b, d} := fun h => by
      have : a ∈ ({b, d} : Finset V) := h ▸ Finset.mem_insert_self a {b}
      simp [hab, had] at this
    have hp_ne3 : ({a, d} : Finset V) ≠ {b, d} := fun h => by
      have : a ∈ ({b, d} : Finset V) := h ▸ Finset.mem_insert_self a {d}
      simp [hab, had] at this
    have hcard3 : (({{a, b}, {a, d}, {b, d}} : Finset (Finset V))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hp_ne3]
      · simp [hp_ne1, hp_ne2]
    -- One of the 3 pairs is NOT in hexPairs G v, and the other 2 ARE!
    have hnot_all : ∃ p ∈ ({{a, b}, {a, d}, {b, d}} : Finset (Finset V)), p ∉ hexPairs G v := by
      by_contra hall
      push Not at hall
      have hge := Finset.card_le_card hall
      rw [hcard3, ht2 v] at hge
      omega
    have hpair_excl (p : Finset V) (hp_mem : p ∈ ({{a, b}, {a, d}, {b, d}} : Finset (Finset V)))
        (hp_not : p ∉ hexPairs G v) :
        hexPairs G v = ({{a, b}, {a, d}, {b, d}} : Finset (Finset V)).erase p := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; exact Finset.mem_erase.mpr ⟨fun heq => hp_not (heq ▸ hq), hsub hq⟩
      · rw [Finset.card_erase_of_mem hp_mem, hcard3, ht2 v]
    obtain ⟨p, hp_mem, hp_not⟩ := hnot_all
    have heq_hp := hpair_excl p hp_mem hp_not
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · -- {a, b} not in hexPairs -> d is heavy!
      have had_in : InHex G v d a := inHex_symm ((hmem_iff a d had hva hvd).mp
        (by rw [heq_hp]; simp [hp_ne1.symm]))
      have hbd_in : InHex G v d b := inHex_symm ((hmem_iff b d hbd hvb hvd).mp
        (by rw [heq_hp]; simp [hp_ne2.symm]))
      have hab_not : ¬ InHex G v a b := mt (hmem_iff a b hab hva hvb).mpr hp_not
      refine ⟨d, hvd, ?_, ?_⟩
      · intro w hvw hwd
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w hvw with rfl | rfl | rfl
        · exact had_in
        · exact hbd_in
        · exact absurd rfl hwd
      · intro w1 w2 hw1 hw2 hw1d hw2d hih
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w1 hw1 with rfl | rfl | rfl
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact hih.1 rfl
          · exact hab_not hih
          · exact hw2d rfl
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact hab_not (inHex_symm hih)
          · exact hih.1 rfl
          · exact hw2d rfl
        · exact hw1d rfl
    · -- {a, d} not in hexPairs -> b is heavy!
      have hba_in : InHex G v b a := inHex_symm ((hmem_iff a b hab hva hvb).mp
        (by rw [heq_hp]; simp [hp_ne1]))
      have hbd_in : InHex G v b d := (hmem_iff b d hbd hvb hvd).mp
        (by rw [heq_hp]; simp [hp_ne3.symm])
      have had_not : ¬ InHex G v a d := mt (hmem_iff a d had hva hvd).mpr hp_not
      refine ⟨b, hvb, ?_, ?_⟩
      · intro w hvw hwb
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w hvw with rfl | rfl | rfl
        · exact hba_in
        · exact absurd rfl hwb
        · exact hbd_in
      · intro w1 w2 hw1 hw2 hw1b hw2b hih
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w1 hw1 with rfl | rfl | rfl
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact hih.1 rfl
          · exact hw2b rfl
          · exact had_not hih
        · exact hw1b rfl
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact had_not (inHex_symm hih)
          · exact hw2b rfl
          · exact hih.1 rfl
    · -- {b, d} not in hexPairs -> a is heavy!
      have hab_in : InHex G v a b := (hmem_iff a b hab hva hvb).mp
        (by rw [heq_hp]; simp [hp_ne2])
      have had_in : InHex G v a d := (hmem_iff a d had hva hvd).mp
        (by rw [heq_hp]; simp [hp_ne3])
      have hbd_not : ¬ InHex G v b d := mt (hmem_iff b d hbd hvb hvd).mpr hp_not
      refine ⟨a, hva, ?_, ?_⟩
      · intro w hvw hwa
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w hvw with rfl | rfl | rfl
        · exact absurd rfl hwa
        · exact hab_in
        · exact had_in
      · intro w1 w2 hw1 hw2 hw1a hw2a hih
        rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w1 hw1 with rfl | rfl | rfl
        · exact hw1a rfl
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact hw2a rfl
          · exact hih.1 rfl
          · exact hbd_not hih
        · rcases cubic_three_nbrs hdeg hva hvb hvd hab had hbd w2 hw2 with rfl | rfl | rfl
          · exact hw2a rfl
          · exact hbd_not (inHex_symm hih)
          · exact hih.1 rfl
  let m : V → V := fun v => Classical.choose (hex_heavy v)
  have hm_adj : ∀ v, G.Adj v (m v) := fun v => (Classical.choose_spec (hex_heavy v)).1
  have hm_in : ∀ v w, G.Adj v w → w ≠ m v → InHex G v (m v) w :=
    fun v => (Classical.choose_spec (hex_heavy v)).2.1
  have hm_not : ∀ v w1 w2, G.Adj v w1 → G.Adj v w2 → w1 ≠ m v → w2 ≠ m v → ¬ InHex G v w1 w2 :=
    fun v => (Classical.choose_spec (hex_heavy v)).2.2
  have hm_ne : ∀ v, m v ≠ v := fun v => (hm_adj v).ne.symm
  -- Symmetry: m (m v) = v
  have hm_symm : ∀ v, m (m v) = v := by
    intro v
    let u := m v
    have hvu : G.Adj v u := hm_adj v
    obtain ⟨w1, w2, hw1, hw2, hw12, hne1, hne2⟩ :
        ∃ w1 w2, G.Adj v w1 ∧ G.Adj v w2 ∧ w1 ≠ w2 ∧ w1 ≠ u ∧ w2 ≠ u := by
      obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := exists_three_nbrs hdeg v
      rcases cubic_three_nbrs hdeg ha hb hd hab had hbd u hvu with rfl | rfl | rfl
      · exact ⟨b, d, hb, hd, hbd, hab.symm, had.symm⟩
      · exact ⟨a, d, ha, hd, had, hab, hbd.symm⟩
      · exact ⟨a, b, ha, hb, hab, had, hbd⟩
    obtain ⟨_, _, _, c1, hc1_0, hc1_1, hc1_2⟩ := hm_in v w1 hw1 hne1
    obtain ⟨_, _, _, c2, hc2_0, hc2_1, hc2_2⟩ := hm_in v w2 hw2 hne2
    -- At u = c1 0 = c2 0, the other neighbors on c1 and c2 are c1 5 and c2 5
    let x1 := c1 5; let x2 := c2 5
    have hux1 : G.Adj u x1 := by show G.Adj (m v) (c1 5); rw [← hc1_0]; exact copy6_adj_prev c1 0
    have hux2 : G.Adj u x2 := by show G.Adj (m v) (c2 5); rw [← hc2_0]; exact copy6_adj_prev c2 0
    have hx1_nev : x1 ≠ v := fun h => by
      have := c1.injective (h.trans hc1_1.symm); revert this; decide
    have hx2_nev : x2 ≠ v := fun h => by
      have := c2.injective (h.trans hc2_1.symm); revert this; decide
    have hx12 : x1 ≠ x2 := by
      intro heq
      have huniq := hex_unique_of_two_path hdeg hvt hcollar (copy6Shift c1 5) (copy6Shift c2 5)
        (by simpa [copy6Shift_apply] using heq.symm)
        (by simpa [copy6Shift_apply] using hc2_0.trans hc1_0.symm)
        (by simpa [copy6Shift_apply] using hc2_1.trans hc1_1.symm) 3
      have h53 : (5 : Fin 6) + 3 = 2 := by decide
      have : w2 = w1 := by simpa [copy6Shift_apply, h53, hc1_2, hc2_2] using huniq
      exact hw12 this.symm
    have hih1 : InHex G u x1 v :=
      ⟨hx1_nev, hux1, hvu.symm, copy6Shift c1 5, rfl,
        by simpa [copy6Shift_apply] using hc1_0, by simpa [copy6Shift_apply] using hc1_1⟩
    have hih2 : InHex G u x2 v :=
      ⟨hx2_nev, hux2, hvu.symm, copy6Shift c2 5, rfl,
        by simpa [copy6Shift_apply] using hc2_0, by simpa [copy6Shift_apply] using hc2_1⟩
    by_contra hmu
    rcases cubic_three_nbrs hdeg hvu.symm hux1 hux2 hx1_nev.symm hx2_nev.symm hx12 (m u) (hm_adj u) with
      h1 | h2 | h3
    · exact hmu h1
    · exact hm_not u x2 v hux2 hvu.symm (by rw [h2]; exact hx12.symm) (Ne.symm hmu) hih2
    · exact hm_not u x1 v hux1 hvu.symm (by rw [h3]; exact hx12) (Ne.symm hmu) hih1
  -- Every 6-cycle contains m v for every v in it, and alternates heavy/light edges
  have hex_has_heavy : ∀ (c : (cycleGraph 6).Copy G) (i : Fin 6),
      c (i + 1) = m (c i) ∨ c (i + 5) = m (c i) := by
    intro c i
    by_contra hnone
    push Not at hnone
    have h52_all : ∀ k : Fin 6, k + 5 + 2 = k + 1 := by decide
    have hih : InHex G (c i) (c (i + 5)) (c (i + 1)) :=
      ⟨fun h => (fin6_ne_step i).symm (c.injective h), copy6_adj_prev c i, copy6_adj_next c i,
        copy6Shift c (i + 5), by simp [copy6Shift_apply],
        by simp [copy6Shift_apply, fin6_add5_add1],
        by simp [copy6Shift_apply, h52_all i]⟩
    exact hm_not (c i) (c (i + 5)) (c (i + 1)) (copy6_adj_prev c i) (copy6_adj_next c i)
      hnone.2 hnone.1 hih
  have hex_closed_m : ∀ (c : (cycleGraph 6).Copy G) {v : V}, v ∈ hexVerts c → m v ∈ hexVerts c := by
    intro c v hv
    obtain ⟨i, rfl⟩ := mem_hexVerts_iff.mp hv
    rcases hex_has_heavy c i with h1 | h5
    · exact mem_hexVerts_iff.mpr ⟨i + 1, h1⟩
    · exact mem_hexVerts_iff.mpr ⟨i + 5, h5⟩
  -- Standard alternating reindexing of any 6-cycle: col (c 0) = false, heavy edges (0,1), (2,3), (4,5)
  have hex_std_copy : ∀ (S : Finset V), (∃ c : (cycleGraph 6).Copy G, hexVerts c = S) →
      ∃ c : (cycleGraph 6).Copy G, hexVerts c = S ∧
        col (c 0) = false ∧ col (c 2) = false ∧ col (c 4) = false ∧
        c 1 = m (c 0) ∧ c 3 = m (c 2) ∧ c 5 = m (c 4) := by
    rintro S ⟨c, rfl⟩
    -- First align heavy edge at (0, 1)
    have hshift_v (d : (cycleGraph 6).Copy G) (s : Fin 6) : hexVerts (copy6Shift d s) = hexVerts d := by
      ext x; simp only [mem_hexVerts_iff, copy6Shift_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨s + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - s, by simpa using hk⟩⟩
    have hrev_v (d : (cycleGraph 6).Copy G) : hexVerts (copy6Rev d) = hexVerts d := by
      ext x; simp only [mem_hexVerts_iff, copy6Rev_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨2 - k, hk⟩, fun ⟨k, hk⟩ => ⟨2 - k, by simpa using hk⟩⟩
    obtain ⟨c1, hc1v, hc1_01⟩ : ∃ c1 : (cycleGraph 6).Copy G, hexVerts c1 = hexVerts c ∧ c1 1 = m (c1 0) := by
      rcases hex_has_heavy c 0 with h1 | h5
      · exact ⟨c, rfl, h1⟩
      · refine ⟨copy6Shift c 5, hshift_v c 5, ?_⟩
        have h51 : (5 : Fin 6) + 1 = 0 := by decide
        have h50 : (5 : Fin 6) + 0 = 5 := by decide
        simp only [copy6Shift_apply, h51, h50]
        have := congrArg m h5
        simpa [hm_symm] using this.symm
    -- Now ensure col (c2 0) = false while keeping c2 1 = m (c2 0)
    obtain ⟨c2, hc2v, hc2_01, hc2_col0⟩ :
        ∃ c2 : (cycleGraph 6).Copy G, hexVerts c2 = hexVerts c ∧ c2 1 = m (c2 0) ∧ col (c2 0) = false := by
      by_cases hc0 : col (c1 0) = false
      · exact ⟨c1, hc1v, hc1_01, hc0⟩
      · refine ⟨copy6Shift (copy6Rev c1) 1, by rw [hshift_v, hrev_v, hc1v], ?_, ?_⟩
        · have h10 : (2 : Fin 6) - (1 + 0) = 1 := by decide
          have h11 : (2 : Fin 6) - (1 + 1) = 0 := by decide
          simp only [copy6Shift_apply, copy6Rev_apply, h10, h11]
          rw [hc1_01, hm_symm]
        · have h10 : (2 : Fin 6) - (1 + 0) = 1 := by decide
          simp only [copy6Shift_apply, copy6Rev_apply, h10]
          have hne : col (c1 1) = !(col (c1 0)) := col_ne_of_adj hcol (copy6_adj_next c1 0).symm
          rw [hne]; cases hcv : col (c1 0)
          · exact absurd hcv hc0
          · rfl
    -- Deduce c2 3 = m (c2 2) and c2 5 = m (c2 4)
    have hc2_23 : c2 3 = m (c2 2) := by
      rcases hex_has_heavy c2 2 with h3 | h1
      · exact h3
      · exfalso
        have h25 : (2 : Fin 6) + 5 = 1 := by decide
        rw [h25] at h1
        have : c2 2 = c2 0 := by
          have := congrArg m h1
          rw [hm_symm, hc2_01, hm_symm] at this
          exact this.symm
        have := c2.injective this; revert this; decide
    have hc2_45 : c2 5 = m (c2 4) := by
      rcases hex_has_heavy c2 4 with h5 | h3
      · exact h5
      · exfalso
        have h45 : (4 : Fin 6) + 5 = 3 := by decide
        rw [h45] at h3
        have : c2 4 = c2 2 := by
          have := congrArg m h3
          rw [hm_symm, hc2_23, hm_symm] at this
          exact this.symm
        have := c2.injective this; revert this; decide
    have hc2_col2 : col (c2 2) = false := by
      rw [← hc2_col0]; exact (col_eq_of_adj2 hcol (copy6_adj_next c2 0) (copy6_adj_next c2 1)).symm
    have hc2_col4 : col (c2 4) = false := by
      rw [← hc2_col2]; exact (col_eq_of_adj2 hcol (copy6_adj_next c2 2) (copy6_adj_next c2 3)).symm
    exact ⟨c2, hc2v, hc2_col0, hc2_col2, hc2_col4, hc2_01, hc2_23, hc2_45⟩
  -- Step 2: Quotient graph K on HexSet
  let HexSet := {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}
  have hHex_ne : Nonempty HexSet := by
    obtain ⟨v0⟩ := hneV
    obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := exists_three_nbrs hdeg v0
    have hw : ∃ w, G.Adj v0 w ∧ w ≠ m v0 := by
      by_cases h : a = m v0
      · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨w, hvw, hwm⟩ := hw
    obtain ⟨_, _, _, c, _, _, _⟩ := hm_in v0 w hvw hwm
    exact ⟨⟨hexVerts c, c, rfl⟩⟩
  -- Two distinct hexagons share at most one heavy edge (i.e. at most one color-false vertex)
  have hex_share_unique_false : ∀ (H1 H2 : HexSet), H1 ≠ H2 →
      ∀ x y : V, x ∈ H1.val → x ∈ H2.val → y ∈ H1.val → y ∈ H2.val →
        col x = false → col y = false → x = y := by
    intro H1 H2 hne x y hx1 hx2 hy1 hy2 hcx hcy
    by_contra hxy
    obtain ⟨c1, hc1v, hc1_0, hc1_2, hc1_4, hm1_0, hm1_2, hm1_4⟩ := hex_std_copy H1.val H1.property
    obtain ⟨c2, hc2v, hc2_0, hc2_2, hc2_4, hm2_0, hm2_2, hm2_4⟩ := hex_std_copy H2.val H2.property
    -- In any std copy c containing distinct false vertices x, y, either G.Adj (m x) y or G.Adj x (m y)
    have hex_link (c : (cycleGraph 6).Copy G) (h0 : col (c 0) = false) (h2 : col (c 2) = false)
        (h4 : col (c 4) = false) (hm0 : c 1 = m (c 0)) (hm2 : c 3 = m (c 2)) (hm4 : c 5 = m (c 4))
        (hx : x ∈ hexVerts c) (hy : y ∈ hexVerts c) :
        G.Adj (m x) y ∨ G.Adj x (m y) := by
      have false_idx {z : V} (hz : z ∈ hexVerts c) (hcz : col z = false) :
          z = c 0 ∨ z = c 2 ∨ z = c 4 := by
        obtain ⟨i, rfl⟩ := mem_hexVerts_iff.mp hz
        have hc1 : col (c 1) = true := by
          have h := col_ne_of_adj hcol (copy6_adj_next c 0).symm
          change col (c 1) = !(col (c 0)) at h; rw [h, h0]; rfl
        have hc3 : col (c 3) = true := by
          have h := col_ne_of_adj hcol (copy6_adj_next c 2).symm
          change col (c 3) = !(col (c 2)) at h; rw [h, h2]; rfl
        have hc5 : col (c 5) = true := by
          have h := col_ne_of_adj hcol (copy6_adj_next c 4).symm
          change col (c 5) = !(col (c 4)) at h; rw [h, h4]; rfl
        fin_cases i
        · exact Or.inl rfl
        · change col (c 1) = false at hcz; rw [hc1] at hcz; exact absurd hcz (by decide)
        · exact Or.inr (Or.inl rfl)
        · change col (c 3) = false at hcz; rw [hc3] at hcz; exact absurd hcz (by decide)
        · exact Or.inr (Or.inr rfl)
        · change col (c 5) = false at hcz; rw [hc5] at hcz; exact absurd hcz (by decide)
      rcases false_idx hx hcx with rfl | rfl | rfl <;> rcases false_idx hy hcy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; rw [← hm0]; exact copy6_adj_next c 1
      · right; rw [← hm4]; exact copy6_adj_prev c 0
      · right; rw [← hm0]; exact copy6_adj_prev c 2
      · exact absurd rfl hxy
      · left; rw [← hm2]; exact copy6_adj_next c 3
      · left; rw [← hm4]; exact copy6_adj_next c 5
      · right; rw [← hm2]; exact copy6_adj_prev c 4
      · exact absurd rfl hxy
    have hL1 := hex_link c1 hc1_0 hc1_2 hc1_4 hm1_0 hm1_2 hm1_4 (hc1v.symm ▸ hx1) (hc1v.symm ▸ hy1)
    have hL2 := hex_link c2 hc2_0 hc2_2 hc2_4 hm2_0 hm2_2 hm2_4 (hc2v.symm ▸ hx2) (hc2v.symm ▸ hy2)
    have hmx1 : m x ∈ hexVerts c1 := hex_closed_m c1 (hc1v.symm ▸ hx1)
    have hmx2 : m x ∈ hexVerts c2 := hex_closed_m c2 (hc2v.symm ▸ hx2)
    have hmy1 : m y ∈ hexVerts c1 := hex_closed_m c1 (hc1v.symm ▸ hy1)
    have hmy2 : m y ∈ hexVerts c2 := hex_closed_m c2 (hc2v.symm ▸ hy2)
    have hne_mx_my : m x ≠ m y := fun h => hxy (by rw [← hm_symm x, ← hm_symm y, h])
    rcases hL1 with ha1 | hb1 <;> rcases hL2 with ha2 | hb2
    · -- Both share x - m x - y
      have heq := hexVerts_eq_of_shared_triple hdeg hvt hcollar c1 c2 hxy
        hmx1 (hc1v.symm ▸ hx1) (hc1v.symm ▸ hy1) hmx2 (hc2v.symm ▸ hx2) (hc2v.symm ▸ hy2)
        (hm_adj x).symm ha1
      exact hne (Subtype.ext (hc1v.symm.trans (heq.trans hc2v)))
    · -- C4: x - m x - y - m y - x
      exact hnc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four (hm_adj x) ha1 (hm_adj y) hb2.symm hxy hne_mx_my)
    · -- C4: x - m x - y - m y - x
      exact hnc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four (hm_adj x) ha2 (hm_adj y) hb1.symm hxy hne_mx_my)
    · -- Both share m x - x - m y
      have heq := hexVerts_eq_of_shared_triple hdeg hvt hcollar c1 c2 hne_mx_my
        (hc1v.symm ▸ hx1) hmx1 hmy1 (hc2v.symm ▸ hx2) hmx2 hmy2 (hm_adj x) hb1
      exact hne (Subtype.ext (hc1v.symm.trans (heq.trans hc2v)))
  -- Every vertex v belongs to a unique second hexagon besides any H containing v
  have hex_other_of_mem : ∀ (H : HexSet) (v : V), v ∈ H.val →
      ∃ H' : HexSet, H' ≠ H ∧ v ∈ H'.val ∧
        ∀ H'' : HexSet, v ∈ H''.val → H'' = H ∨ H'' = H' := by
    intro H v hv
    obtain ⟨c, hcv⟩ := H.property
    obtain ⟨iv, hiv⟩ := mem_hexVerts_iff.mp (hcv.symm ▸ hv)
    obtain ⟨wcol, hdisj, hadj, _, _, _⟩ := hcollar c
    let w3 := wcol iv
    have hvw3 : G.Adj v w3 := hiv ▸ hadj iv
    have hw3_not : w3 ∉ H.val := by
      rw [← hcv, mem_hexVerts_iff]; rintro ⟨j, hj⟩; exact hdisj j iv hj
    have hmv_in : m v ∈ H.val := hcv ▸ hex_closed_m c (hcv.symm ▸ hv)
    have hw3_ne_m : w3 ≠ m v := fun h => hw3_not (h ▸ hmv_in)
    obtain ⟨_, _, _, c', hc'0, hc'1, hc'2⟩ := hm_in v w3 hvw3 hw3_ne_m
    let H' : HexSet := ⟨hexVerts c', c', rfl⟩
    have hv' : v ∈ H'.val := mem_hexVerts_iff.mpr ⟨1, hc'1⟩
    have hw3' : w3 ∈ H'.val := mem_hexVerts_iff.mpr ⟨2, hc'2⟩
    have hne : H' ≠ H := fun heq => hw3_not (heq ▸ hw3')
    refine ⟨H', hne, hv', ?_⟩
    intro H'' hv''
    obtain ⟨c'', hc''v⟩ := H''.property
    have hmv'' : m v ∈ hexVerts c'' := hex_closed_m c'' (hc''v.symm ▸ hv'')
    obtain ⟨i'', hi''⟩ := mem_hexVerts_iff.mp (hc''v.symm ▸ hv'')
    -- The other neighbor of v on c'' (distinct from m v) is either c(iv+1), c(iv+5), or w3
    have hother_c'' : ∃ z ∈ hexVerts c'', G.Adj v z ∧ z ≠ m v := by
      have ha1 : G.Adj v (c'' (i'' + 1)) := hi'' ▸ copy6_adj_next c'' i''
      have ha5 : G.Adj v (c'' (i'' + 5)) := hi'' ▸ copy6_adj_prev c'' i''
      have hne15 : c'' (i'' + 1) ≠ c'' (i'' + 5) := fun h => fin6_ne_step i'' (c''.injective h)
      by_cases h1 : c'' (i'' + 1) = m v
      · exact ⟨c'' (i'' + 5), mem_hexVerts_iff.mpr ⟨i'' + 5, rfl⟩, ha5, fun h5 => hne15 (h1.trans h5.symm)⟩
      · exact ⟨c'' (i'' + 1), mem_hexVerts_iff.mpr ⟨i'' + 1, rfl⟩, ha1, h1⟩
    obtain ⟨z, hz'', hvz, hzm⟩ := hother_c''
    rcases hex_nbrs hdeg c wcol hdisj hadj iv z (hiv ▸ hvz) with hz1 | hz5 | hzw3
    · left
      have hz_in : z ∈ hexVerts c := mem_hexVerts_iff.mpr ⟨iv + 1, hz1.symm⟩
      have heq := hexVerts_eq_of_shared_triple hdeg hvt hcollar c'' c hzm.symm
        (hc''v.symm ▸ hv'') hmv'' hz'' (hcv.symm ▸ hv) (hcv.symm ▸ hmv_in) hz_in (hm_adj v) hvz
      exact Subtype.ext (hc''v.symm.trans (heq.trans hcv))
    · left
      have hz_in : z ∈ hexVerts c := mem_hexVerts_iff.mpr ⟨iv + 5, hz5.symm⟩
      have heq := hexVerts_eq_of_shared_triple hdeg hvt hcollar c'' c hzm.symm
        (hc''v.symm ▸ hv'') hmv'' hz'' (hcv.symm ▸ hv) (hcv.symm ▸ hmv_in) hz_in (hm_adj v) hvz
      exact Subtype.ext (hc''v.symm.trans (heq.trans hcv))
    · right
      have hmv' : m v ∈ hexVerts c' := mem_hexVerts_iff.mpr ⟨0, hc'0⟩
      have hz' : z ∈ hexVerts c' := by rw [hzw3]; exact hw3'
      have heq := hexVerts_eq_of_shared_triple hdeg hvt hcollar c'' c' hzm.symm
        (hc''v.symm ▸ hv'') hmv'' hz'' hv' hmv' hz' (hm_adj v) hvz
      exact Subtype.ext (hc''v.symm.trans heq)
  let K : SimpleGraph HexSet := {
    Adj := fun H1 H2 => H1 ≠ H2 ∧ ∃ v, v ∈ H1.val ∧ v ∈ H2.val
    symm := ⟨by rintro _ _ ⟨hne, v, h1, h2⟩; exact ⟨hne.symm, v, h2, h1⟩⟩
    loopless := ⟨by rintro _ ⟨hne, _⟩; exact hne rfl⟩
  }
  have hKdeg : ∀ H : HexSet, 2 ≤ K.degree H := by
    intro H
    obtain ⟨c, hcv, hc0, hc2, _, _, _, _⟩ := hex_std_copy H.val H.property
    have hv0 : c 0 ∈ H.val := hcv ▸ mem_hexVerts_iff.mpr ⟨0, rfl⟩
    have hv2 : c 2 ∈ H.val := hcv ▸ mem_hexVerts_iff.mpr ⟨2, rfl⟩
    obtain ⟨H1, hH1_ne, hv0_1, _⟩ := hex_other_of_mem H (c 0) hv0
    obtain ⟨H2, hH2_ne, hv2_2, _⟩ := hex_other_of_mem H (c 2) hv2
    have hH12 : H1 ≠ H2 := by
      intro heq
      have h02 : c 0 = c 2 := hex_share_unique_false H H1 hH1_ne.symm (c 0) (c 2)
        hv0 hv0_1 hv2 (heq ▸ hv2_2) hc0 hc2
      have := c.injective h02; revert this; decide
    have hsub : ({H1, H2} : Finset HexSet) ⊆ K.neighborFinset H := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rw [SimpleGraph.mem_neighborFinset]
      rcases hX with rfl | rfl
      · exact ⟨hH1_ne.symm, c 0, hv0, hv0_1⟩
      · exact ⟨hH2_ne.symm, c 2, hv2, hv2_2⟩
    calc 2 = ({H1, H2} : Finset HexSet).card := (Finset.card_pair hH12).symm
      _ ≤ (K.neighborFinset H).card := Finset.card_le_card hsub
      _ = K.degree H := card_neighborFinset_eq_degree K H
  -- Step 3: Get a chordless cycle U of length L >= 3 in K
  obtain ⟨L, _, hL3, U, hUstep, hUchord⟩ := exists_induced_cycle_of_deg_ge_two K hHex_ne hKdeg
  exact case_t2_lift_cycle col hcol m hm_adj hm_symm hex_closed_m hex_std_copy
    hex_share_unique_false hex_other_of_mem L hL3 U hUstep hUchord

/- ### Section 3: Case t = 1 (Disjoint hexagons + ring-lifting + maximal d=1-tree) -/

private def portOut : Fin 3 → Fin 6 := ![0, 2, 4]
private def portIn : Fin 3 → Fin 6 := ![1, 3, 5]

private def dist6 (i j : Fin 6) : ℕ := min (j - i).val (i - j).val

private lemma portOut_inj : Function.Injective portOut := by decide
private lemma portIn_inj : Function.Injective portIn := by decide
private lemma portOut_even : ∀ p : Fin 3, (portOut p).val % 2 = 0 := by decide
private lemma portIn_odd : ∀ q : Fin 3, (portIn q).val % 2 = 1 := by decide
private lemma portOut_dist : ∀ p1 p2 : Fin 3, p1 ≠ p2 → dist6 (portOut p1) (portOut p2) = 2 := by decide
private lemma portIn_dist : ∀ q1 q2 : Fin 3, q1 ≠ q2 → dist6 (portIn q1) (portIn q2) = 2 := by decide
private lemma portIn_out_ne : ∀ q p : Fin 3, portIn q ≠ portOut p := by decide
private lemma portIn_out_dist : ∀ q p : Fin 3, dist6 (portIn q) (portOut p) = 1 ∨ dist6 (portIn q) (portOut p) = 3 := by decide
private lemma portIn_d1_a : ∀ q : Fin 3, dist6 (portIn q) (portOut q) = 1 := by decide
private lemma portIn_d1_b : ∀ q : Fin 3, dist6 (portIn q) (portOut (q + 1)) = 1 := by decide
private lemma fin3_ne_succ : ∀ q : Fin 3, q ≠ q + 1 := by decide
private lemma dist6_symm : ∀ i j : Fin 6, dist6 i j = dist6 j i := by decide
private lemma dist6_cases : ∀ i j : Fin 6, i ≠ j → dist6 i j = 1 ∨ dist6 i j = 2 ∨ dist6 i j = 3 := by decide
private lemma fin6_even_exists : ∀ i : Fin 6, i.val % 2 = 0 → ∃ p : Fin 3, portOut p = i := by decide
private lemma fin6_odd_exists : ∀ i : Fin 6, i.val % 2 = 1 → ∃ q : Fin 3, portIn q = i := by decide

private def fwdArc (i : Fin 6) : ℕ → List (Fin 6)
  | 0 => [i]
  | n + 1 => i :: fwdArc (i + 1) n

private def bwdArc (i : Fin 6) : ℕ → List (Fin 6)
  | 0 => [i]
  | n + 1 => i :: bwdArc (i + 5) n

private def hexArc (i j : Fin 6) (long : Bool) : List (Fin 6) :=
  let k := (j - i).val
  if k ≤ 3 then
    if long then bwdArc i (6 - k) else fwdArc i k
  else
    if long then fwdArc i k else bwdArc i (6 - k)

private lemma hexArc_ne_nil : ∀ (i j : Fin 6) (b : Bool), i ≠ j → hexArc i j b ≠ [] := by decide
private lemma hexArc_nodup : ∀ (i j : Fin 6) (b : Bool), i ≠ j → (hexArc i j b).Nodup := by decide
private lemma hexArc_chain : ∀ (i j : Fin 6) (b : Bool), i ≠ j → (hexArc i j b).IsChain (cycleGraph 6).Adj := by decide
private lemma hexArc_head : ∀ (i j : Fin 6) (b : Bool) (h : hexArc i j b ≠ []), i ≠ j → (hexArc i j b).head h = i := by decide
private lemma hexArc_last : ∀ (i j : Fin 6) (b : Bool) (h : hexArc i j b ≠ []), i ≠ j → (hexArc i j b).getLast h = j := by decide
private lemma hexArc_len_false : ∀ i j : Fin 6, i ≠ j → (hexArc i j false).length = dist6 i j + 1 := by decide
private lemma hexArc_len_true : ∀ i j : Fin 6, i ≠ j → (hexArc i j true).length = 7 - dist6 i j := by decide
private lemma dist6_parity_eq : ∀ i1 i2 j1 j2 : Fin 6,
    (i1.val + j1.val) % 2 = 1 → (i2.val + j2.val) % 2 = 1 → dist6 i1 i2 % 2 = dist6 j1 j2 % 2 := by
  decide

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → S (f a) (f b)) : ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => List.isChain_cons_cons.mpr ⟨hf a b (List.isChain_cons_cons.mp h).1,
      isChain_map f hf (List.isChain_cons_cons.mp h).2⟩

/-- Arithmetic core for Case t = 1: given counts a >= 1 (dist 1), b = 2 (dist 2), c <= 1 (dist 3),
we can choose a subset of dist-1 and dist-2 turns to take the long arc so the total cycle length is 2^k. -/
private lemma ring_pow_two_choice (a c : ℕ) (ha : 1 ≤ a) (hc : c ≤ 1) :
    ∃ (k s1 s2 : ℕ), 2 ≤ k ∧ s1 ≤ a ∧ s2 ≤ 2 ∧
      (2 * a + 6 + 4 * c) + 4 * s1 + 2 * s2 = 2 ^ k := by
  let lo := 2 * a + 6 + 4 * c
  let hi := 6 * a + 10 + 4 * c
  have hex_k : ∃ k : ℕ, 2 ≤ k ∧ lo ≤ 2 ^ k ∧ 2 ^ k ≤ hi := by
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl
    · by_cases ha1 : a = 1
      · subst ha1; exact ⟨3, by decide, by simp [lo], by simp [hi]⟩
      · exact exists_pow_two_in_interval (a := lo) (b := hi) (by dsimp [lo]; omega) (by dsimp [lo, hi]; omega)
    · by_cases ha1 : a = 1
      · subst ha1; exact ⟨4, by decide, by simp [lo], by simp [hi]⟩
      · by_cases ha2 : a = 2
        · subst ha2; exact ⟨4, by decide, by simp [lo], by simp [hi]⟩
        · exact exists_pow_two_in_interval (a := lo) (b := hi) (by dsimp [lo]; omega) (by dsimp [lo, hi]; omega)
  obtain ⟨k, hk2, hlo, hhi⟩ := hex_k
  have h2k_even : Even (2 ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    exact ⟨2 ^ m, by ring⟩
  obtain ⟨m, hm⟩ := h2k_even
  have hlo_even : Even lo := ⟨a + 3 + 2 * c, by simp [lo]; ring⟩
  let d := (2 ^ k - lo) / 2
  have hd_eq : 2 * d = 2 ^ k - lo := by omega
  have hd_le : d ≤ 2 * a + 2 := by simp [lo, hi] at hlo hhi; omega
  let s1 := min a (d / 2)
  let s2 := d - 2 * s1
  refine ⟨k, s1, s2, hk2, min_le_left _ _, ?_, ?_⟩
  · by_cases h : d / 2 ≤ a
    · have hs1 : s1 = d / 2 := min_eq_right h
      omega
    · have hs1 : s1 = a := min_eq_left (by omega)
      omega
  · have hle2 : 2 * s1 ≤ d := by
      have : s1 ≤ d / 2 := min_le_right _ _
      omega
    omega

/-- Auxiliary: pick a Bool function on Fin n that is true on exactly s elements of a Finset S (s <= S.card). -/
private lemma exists_subset_card {α : Type*} [DecidableEq α] (S : Finset α) (s : ℕ) (hs : s ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = s :=
  Finset.exists_subset_card_eq hs

/-- Tree structure for an arbitrary d=1-tree rooted at X in the simple 3-in, 3-out hexagon quotient. -/
private structure D1Tree {α : Type} (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3) (X : α) where
  nodes : Finset α
  hX : X ∈ nodes
  par : α → α
  parP : α → Fin 3
  inP : α → Fin 3
  depth : α → ℕ
  hdepthX : depth X = 0
  hpar_mem : ∀ u ∈ nodes, u ≠ X → par u ∈ nodes
  hdepth_par : ∀ u ∈ nodes, u ≠ X → depth u = depth (par u) + 1
  hpar_edge : ∀ u ∈ nodes, u ≠ X →
    outTo (par u) (parP u) = u ∧ outInPort (par u) (parP u) = inP u ∧
    (par u ≠ X → dist6 (portIn (inP (par u))) (portOut (parP u)) = 1)

private def D1Tree.allowedOut {α : Type} {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3}
    {X : α} (T : D1Tree outTo outInPort X) (u : α) (p : Fin 3) : Prop :=
  u = X ∨ dist6 (portIn (T.inP u)) (portOut p) = 1

/-- Extend a D1Tree by one new node v = outTo u p not yet in T.nodes. -/
private def D1Tree.extend {α : Type} [DecidableEq α]
    {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3} {X : α}
    (T : D1Tree outTo outInPort X) (u : α) (hu : u ∈ T.nodes) (p : Fin 3)
    (hallow : T.allowedOut u p) (hv_not : outTo u p ∉ T.nodes) :
    D1Tree outTo outInPort X :=
  let v := outTo u p
  have hv_not' : v ∉ T.nodes := hv_not
  { nodes := insert v T.nodes
    hX := Finset.mem_insert_of_mem T.hX
    par := Function.update T.par v u
    parP := Function.update T.parP v p
    inP := Function.update T.inP v (outInPort u p)
    depth := Function.update T.depth v (T.depth u + 1)
    hdepthX := by
      have hvX : X ≠ v := fun h => hv_not' (h ▸ T.hX)
      rw [Function.update_of_ne hvX, T.hdepthX]
    hpar_mem := by
      intro w hw hwX
      rcases Finset.mem_insert.mp hw with rfl | hw_old
      · rw [Function.update_self]; exact Finset.mem_insert_of_mem hu
      · have hwv : w ≠ v := fun h => hv_not' (h ▸ hw_old)
        rw [Function.update_of_ne hwv]
        exact Finset.mem_insert_of_mem (T.hpar_mem w hw_old hwX)
    hdepth_par := by
      intro w hw hwX
      rcases Finset.mem_insert.mp hw with rfl | hw_old
      · have huv : u ≠ v := fun h => hv_not' (h ▸ hu)
        rw [Function.update_self, Function.update_self, Function.update_of_ne huv]
      · have hwv : w ≠ v := fun h => hv_not' (h ▸ hw_old)
        have hpw_mem : T.par w ∈ T.nodes := T.hpar_mem w hw_old hwX
        have hpw_v : T.par w ≠ v := fun h => hv_not' (h ▸ hpw_mem)
        rw [Function.update_of_ne hwv, Function.update_of_ne hwv, Function.update_of_ne hpw_v]
        exact T.hdepth_par w hw_old hwX
    hpar_edge := by
      intro w hw hwX
      rcases Finset.mem_insert.mp hw with rfl | hw_old
      · have huv : u ≠ v := fun h => hv_not' (h ▸ hu)
        rw [Function.update_self, Function.update_self, Function.update_self, Function.update_of_ne huv]
        refine ⟨rfl, rfl, fun huX => hallow.resolve_left huX⟩
      · have hwv : w ≠ v := fun h => hv_not' (h ▸ hw_old)
        have hpw_mem : T.par w ∈ T.nodes := T.hpar_mem w hw_old hwX
        have hpw_v : T.par w ≠ v := fun h => hv_not' (h ▸ hpw_mem)
        rw [Function.update_of_ne hwv, Function.update_of_ne hwv, Function.update_of_ne hwv,
          Function.update_of_ne hpw_v]
        exact T.hpar_edge w hw_old hwX }

private lemma exists_maximal_d1Tree {α : Type} [Fintype α] [DecidableEq α]
    (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3) (X : α) :
    ∃ T : D1Tree outTo outInPort X,
      ∀ u ∈ T.nodes, ∀ p : Fin 3, T.allowedOut u p → outTo u p ∈ T.nodes := by
  have hstep : ∀ k : ℕ, ∀ T : D1Tree outTo outInPort X,
      Fintype.card α - T.nodes.card ≤ k →
      ∃ T' : D1Tree outTo outInPort X,
        ∀ u ∈ T'.nodes, ∀ p : Fin 3, T'.allowedOut u p → outTo u p ∈ T'.nodes := by
    intro k
    induction k with
    | zero =>
      intro T hle
      have hall : T.nodes = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hcard_le : T.nodes.card ≤ Fintype.card α := Finset.card_le_univ _
        omega
      exact ⟨T, fun _ _ _ _ => by rw [hall]; exact Finset.mem_univ _⟩
    | succ m ih =>
      intro T hle
      by_cases hmax : ∀ u ∈ T.nodes, ∀ p : Fin 3, T.allowedOut u p → outTo u p ∈ T.nodes
      · exact ⟨T, hmax⟩
      · push Not at hmax
        obtain ⟨u, hu, p, hallow, hv_not⟩ := hmax
        let T1 := T.extend u hu p hallow hv_not
        have hcard1 : T1.nodes.card = T.nodes.card + 1 := Finset.card_insert_of_notMem hv_not
        have hle1 : Fintype.card α - T1.nodes.card ≤ m := by omega
        exact ih T1 hle1
  let T0 : D1Tree outTo outInPort X := {
    nodes := {X}
    hX := Finset.mem_singleton_self X
    par := fun _ => X
    parP := fun _ => 0
    inP := fun _ => 0
    depth := fun _ => 0
    hdepthX := rfl
    hpar_mem := fun u hu huX => absurd (Finset.mem_singleton.mp hu) huX
    hdepth_par := fun u hu huX => absurd (Finset.mem_singleton.mp hu) huX
    hpar_edge := fun u hu huX => absurd (Finset.mem_singleton.mp hu) huX
  }
  exact hstep (Fintype.card α) T0 (by omega)

/-- Ancestor path from root X down to u (ending at u), defined by recursion on depth. -/
private def D1Tree.ancPath {α : Type} {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3}
    {X : α} (T : D1Tree outTo outInPort X) : ℕ → α → List α
  | 0, u => [u]
  | n + 1, u => T.ancPath n (T.par u) ++ [u]

private def D1Tree.rootPath {α : Type} {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3}
    {X : α} (T : D1Tree outTo outInPort X) (u : α) : List α :=
  T.ancPath (T.depth u) u

private lemma D1Tree.ancPath_props {α : Type} {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3}
    {X : α} (T : D1Tree outTo outInPort X) :
    ∀ n u, u ∈ T.nodes → T.depth u = n →
      (T.ancPath n u).length = n + 1 ∧
      (∀ h : T.ancPath n u ≠ [], (T.ancPath n u).head h = X) ∧
      (∀ h : T.ancPath n u ≠ [], (T.ancPath n u).getLast h = u) ∧
      (∀ v ∈ T.ancPath n u, v ∈ T.nodes ∧ T.depth v ≤ n) ∧
      (T.ancPath n u).Nodup ∧
      (T.ancPath n u).IsChain (fun a b => b ∈ T.nodes ∧ b ≠ X ∧ T.par b = a) := by
  intro n
  induction n with
  | zero =>
    intro u hu hd0
    have huX : u = X := by
      by_contra hne
      have := T.hdepth_par u hu hne
      omega
    subst u
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, List.nodup_singleton X, List.isChain_singleton X⟩
    intro v hv; simp [D1Tree.ancPath] at hv; subst hv; exact ⟨T.hX, by rw [T.hdepthX]⟩
  | succ m ih =>
    intro u hu hdm
    have huX : u ≠ X := fun h => by rw [h, T.hdepthX] at hdm; omega
    have hpu_mem : T.par u ∈ T.nodes := T.hpar_mem u hu huX
    have hpu_d : T.depth (T.par u) = m := by have := T.hdepth_par u hu huX; omega
    obtain ⟨hlen, hhead, hlast, hmem, hnd, hch⟩ := ih (T.par u) hpu_mem hpu_d
    have hne_prev : T.ancPath m (T.par u) ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hu_not : u ∉ T.ancPath m (T.par u) := fun hm => by
      have := (hmem u hm).2; omega
    refine ⟨by simp [D1Tree.ancPath, hlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro _; simp only [D1Tree.ancPath, List.head_append_of_ne_nil hne_prev]; exact hhead hne_prev
    · intro _; simp [D1Tree.ancPath]
    · intro v hv
      simp only [D1Tree.ancPath, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | rfl
      · exact ⟨(hmem v h1).1, by have := (hmem v h1).2; omega⟩
      · exact ⟨hu, by omega⟩
    · simp only [D1Tree.ancPath]
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton u, fun a ha b hb hab => by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hu_not ha⟩
    · simp only [D1Tree.ancPath]
      rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton u, ?_⟩
      intro x hx y hy
      have hx' : x = T.par u := by
        have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hne_prev))
        rw [this, hlast hne_prev]
      have hy' : y = u := Option.some.inj (by simpa using hy.symm)
      rw [hx', hy']
      exact ⟨hu, huX, rfl⟩

/-- Path down the tree from ancestor a to descendant b (assuming a ∈ T.rootPath b).
Represented as the suffix of T.rootPath b starting at a! -/
private lemma D1Tree.exists_treePath {α : Type} {outTo : α → Fin 3 → α} {outInPort : α → Fin 3 → Fin 3}
    {X : α} (T : D1Tree outTo outInPort X) {a b : α} (hb : b ∈ T.nodes) (ha : a ∈ T.rootPath b) :
    ∃ mid : List α,
      let P := a :: mid
      (∀ h : P ≠ [], P.getLast h = b) ∧
      P.length = T.depth b - T.depth a + 1 ∧
      P.Nodup ∧
      (∀ v ∈ P, v ∈ T.nodes ∧ T.depth a ≤ T.depth v ∧ T.depth v ≤ T.depth b) ∧
      (∀ v ∈ mid, T.depth a < T.depth v) ∧
      P.IsChain (fun x y => y ∈ T.nodes ∧ y ≠ X ∧ T.par y = x) ∧
      (∀ v ∈ P, v ∈ T.rootPath b) := by
  have hrec : ∀ n b, b ∈ T.nodes → T.depth b = n → a ∈ T.ancPath n b →
      ∃ mid : List α,
        (∀ h : (a :: mid) ≠ [], (a :: mid).getLast h = b) ∧
        (a :: mid).length = T.depth b - T.depth a + 1 ∧
        (a :: mid).Nodup ∧
        (∀ v ∈ a :: mid, v ∈ T.nodes ∧ T.depth a ≤ T.depth v ∧ T.depth v ≤ T.depth b) ∧
        (∀ v ∈ mid, T.depth a < T.depth v) ∧
        (a :: mid).IsChain (fun x y => y ∈ T.nodes ∧ y ≠ X ∧ T.par y = x) ∧
        (∀ v ∈ a :: mid, v ∈ T.ancPath n b) := by
    intro n
    induction n with
    | zero =>
      intro b hb hd0 ham
      simp only [D1Tree.ancPath, List.mem_singleton] at ham
      subst ham
      refine ⟨[], fun _ => rfl, by simp, List.nodup_singleton _, ?_, fun _ h => by simp at h,
        List.isChain_singleton _, fun v hv => by simpa [D1Tree.ancPath] using hv⟩
      intro v hv; simp at hv; subst hv; exact ⟨hb, le_rfl, le_rfl⟩
    | succ m ih =>
      intro b hb hdm ham
      by_cases hab : a = b
      · subst hab
        refine ⟨[], fun _ => rfl, by simp, List.nodup_singleton _, ?_, fun _ h => by simp at h,
          List.isChain_singleton _, fun v hv => by simp at hv; subst hv; exact ham⟩
        intro v hv; simp at hv; subst hv; exact ⟨hb, le_rfl, le_rfl⟩
      · simp only [D1Tree.ancPath, List.mem_append, List.mem_singleton] at ham
        have ham' : a ∈ T.ancPath m (T.par b) := ham.resolve_right hab
        have hbX : b ≠ X := fun h => by rw [h, T.hdepthX] at hdm; omega
        have hpb_mem : T.par b ∈ T.nodes := T.hpar_mem b hb hbX
        have hpb_d : T.depth (T.par b) = m := by have := T.hdepth_par b hb hbX; omega
        obtain ⟨mid, hlast, hlen, hnd, hmem, hgt, hch, hsub⟩ := ih (T.par b) hpb_mem hpb_d ham'
        have hda_le : T.depth a ≤ m := by
          have := (hmem a List.mem_cons_self).2.2; omega
        have hb_not : b ∉ a :: mid := fun hbm => by
          have := (hmem b hbm).2.2; omega
        refine ⟨mid ++ [b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; simp
        · simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
          omega
        · rw [show a :: (mid ++ [b]) = (a :: mid) ++ [b] from rfl, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton b, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hb_not hx⟩
        · intro v hv
          rw [show a :: (mid ++ [b]) = (a :: mid) ++ [b] from rfl, List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | rfl
          · have hv1 := hmem v h1
            exact ⟨hv1.1, hv1.2.1, by omega⟩
          · exact ⟨hb, by omega, le_rfl⟩
        · intro v hv
          simp only [List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | rfl
          · exact hgt v h1
          · omega
        · rw [show a :: (mid ++ [b]) = (a :: mid) ++ [b] from rfl, List.isChain_append]
          refine ⟨hch, List.isChain_singleton b, ?_⟩
          intro x hx y hy
          have hne_am : a :: mid ≠ [] := List.cons_ne_nil _ _
          have hx' : x = T.par b := by
            have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hne_am))
            rw [this, hlast hne_am]
          have hy' : y = b := Option.some.inj (by simpa using hy.symm)
          rw [hx', hy']
          exact ⟨hb, hbX, rfl⟩
        · intro v hv
          rw [show a :: (mid ++ [b]) = (a :: mid) ++ [b] from rfl, List.mem_append, List.mem_singleton] at hv
          simp only [D1Tree.ancPath, List.mem_append, List.mem_singleton]
          rcases hv with h1 | rfl
          · exact Or.inl (hsub v h1)
          · exact Or.inr rfl
  exact hrec (T.depth b) b hb rfl ha

/-- Case t = 1: Disjoint hexagons -> simple 3-in, 3-out quotient -> maximal d=1-tree -> power-of-2 cycle. -/
private def t1DirEdge {α : Type} (outTo : α → Fin 3 → α) (u v : α) : Prop :=
  ∃ p : Fin 3, outTo u p = v

private noncomputable def t1EdgePort {α : Type} (outTo : α → Fin 3 → α) (u v : α) : Fin 3 :=
  if h : ∃ p : Fin 3, outTo u p = v then Classical.choose h else 0

private lemma t1EdgePort_spec {α : Type} {outTo : α → Fin 3 → α} {u v : α}
    (h : t1DirEdge outTo u v) : outTo u (t1EdgePort outTo u v) = v := by
  change ∃ p : Fin 3, outTo u p = v at h
  unfold t1EdgePort; rw [dif_pos h]; exact Classical.choose_spec h

private lemma t1EdgePort_eq {α : Type} {outTo : α → Fin 3 → α}
    (hout_inj : ∀ H p1 p2, outTo H p1 = outTo H p2 → p1 = p2)
    {u v : α} {p : Fin 3} (hp : outTo u p = v) : t1EdgePort outTo u v = p :=
  hout_inj u _ _ ((t1EdgePort_spec ⟨p, hp⟩).trans hp.symm)

private noncomputable def t1BuildIntTriples {α : Type}
    (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3)
    (rev : Bool) (prev last : α) : List α → List (α × Fin 6 × Fin 6)
  | [] => []
  | cur :: rest =>
    let nxt := match rest with | [] => last | x :: _ => x
    let pin := portIn (outInPort prev (t1EdgePort outTo prev cur))
    let pout := portOut (t1EdgePort outTo cur nxt)
    let entry := if rev then (cur, pout, pin) else (cur, pin, pout)
    entry :: t1BuildIntTriples outTo outInPort rev cur last rest

private lemma t1BuildIntTriples_map {α : Type}
    (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3)
    (rev : Bool) (prev last : α) (mid : List α) :
    (t1BuildIntTriples outTo outInPort rev prev last mid).map Prod.fst = mid := by
  induction mid generalizing prev with
  | nil => rfl
  | cons cur rest ih =>
    simp only [t1BuildIntTriples, List.map_cons]
    cases rev <;> simp [ih cur]

private noncomputable def t1IsD1Turn {α : Type}
    (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3) (prev cur nxt : α) : Prop :=
  dist6 (portIn (outInPort prev (t1EdgePort outTo prev cur))) (portOut (t1EdgePort outTo cur nxt)) = 1

private lemma t1BuildIntTriples_props {α : Type}
    (outTo : α → Fin 3 → α) (outInPort : α → Fin 3 → Fin 3)
    (rev : Bool) (prev last : α) (mid : List α)
    (hch : (prev :: mid ++ [last]).IsChain (t1DirEdge outTo)) :
    let ts := t1BuildIntTriples outTo outInPort rev prev last mid
    (∀ e ∈ ts, e.2.1 ≠ e.2.2 ∧ (dist6 e.2.1 e.2.2 = 1 ∨ dist6 e.2.1 e.2.2 = 3)) ∧
    ∃ (hlen : ts.length = mid.length),
    (∀ idx (h : idx < mid.length),
      let e := ts[idx]'(by omega)
      let p_prev := (prev :: mid ++ [last])[idx]'(by simp; omega)
      let p_cur := (prev :: mid ++ [last])[idx + 1]'(by simp; omega)
      let p_nxt := (prev :: mid ++ [last])[idx + 2]'(by simp; omega)
      e.1 = p_cur ∧
      (rev = false → e.2.1 = portIn (outInPort p_prev (t1EdgePort outTo p_prev p_cur)) ∧
        e.2.2 = portOut (t1EdgePort outTo p_cur p_nxt)) ∧
      (rev = true → e.2.1 = portOut (t1EdgePort outTo p_cur p_nxt) ∧
        e.2.2 = portIn (outInPort p_prev (t1EdgePort outTo p_prev p_cur))) ∧
      (dist6 e.2.1 e.2.2 = 1 ↔ t1IsD1Turn outTo outInPort p_prev p_cur p_nxt)) := by
  induction mid generalizing prev with
  | nil =>
    exact ⟨fun _ h => by simp [t1BuildIntTriples] at h, rfl, fun idx h => by simp at h⟩
  | cons cur rest ih =>
    have hch_rest : (cur :: rest ++ [last]).IsChain (t1DirEdge outTo) := (List.isChain_cons_cons.mp hch).2
    obtain ⟨hmem_r, hlen_r, hget_r⟩ := ih cur hch_rest
    let nxt := match rest with | [] => last | x :: _ => x
    let pin := portIn (outInPort prev (t1EdgePort outTo prev cur))
    let pout := portOut (t1EdgePort outTo cur nxt)
    have hdist_13 : dist6 pin pout = 1 ∨ dist6 pin pout = 3 := portIn_out_dist _ _
    have hne_io : pin ≠ pout := portIn_out_ne _ _
    have hlen_c : (t1BuildIntTriples outTo outInPort rev prev last (cur :: rest)).length = (cur :: rest).length := by
      simp only [t1BuildIntTriples, List.length_cons, hlen_r]
    refine ⟨?_, hlen_c, ?_⟩
    · intro e he
      simp only [t1BuildIntTriples, List.mem_cons] at he
      rcases he with rfl | hrest
      · cases rev
        · exact ⟨hne_io, hdist_13⟩
        · exact ⟨hne_io.symm, by rw [dist6_symm]; exact hdist_13⟩
      · exact hmem_r e hrest
    · intro idx hidx
      cases idx with
      | zero =>
        have h0 : (prev :: (cur :: rest) ++ [last])[0]'(by simp) = prev := rfl
        have h1 : (prev :: (cur :: rest) ++ [last])[1]'(by simp) = cur := rfl
        have h2 : (prev :: (cur :: rest) ++ [last])[2]'(by simp) = nxt := by
          cases rest <;> rfl
        have hhead : (t1BuildIntTriples outTo outInPort rev prev last (cur :: rest))[0]'(by omega) =
            (if rev then (cur, pout, pin) else (cur, pin, pout)) := rfl
        dsimp only
        rw [hhead, h0, h1, h2]
        cases rev
        · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), Iff.rfl⟩
        · exact ⟨rfl, fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, by rw [dist6_symm]; exact Iff.rfl⟩
      | succ m =>
        have hm_lt : m < rest.length := by simp at hidx; omega
        have hr := hget_r m hm_lt
        have hstep : (t1BuildIntTriples outTo outInPort rev prev last (cur :: rest))[m + 1]'(by omega) =
            (t1BuildIntTriples outTo outInPort rev cur last rest)[m]'(by omega) := rfl
        have hp0 : (prev :: (cur :: rest) ++ [last])[m + 1]'(by simp; omega) =
            (cur :: rest ++ [last])[m]'(by simp; omega) := rfl
        have hp1 : (prev :: (cur :: rest) ++ [last])[m + 1 + 1]'(by simp; omega) =
            (cur :: rest ++ [last])[m + 1]'(by simp; omega) := rfl
        have hp2 : (prev :: (cur :: rest) ++ [last])[m + 1 + 2]'(by simp; omega) =
            (cur :: rest ++ [last])[m + 2]'(by simp; omega) := rfl
        dsimp only
        rw [hstep, hp0, hp1, hp2]
        exact hr

private lemma case_t1_ring_lifts {V : Type} [Fintype V] {G : SimpleGraph V}
    {HexSet : Type} (hCopy : HexSet → (cycleGraph 6).Copy G)
    (hHex_disj : ∀ H1 H2 : HexSet, H1 ≠ H2 → Disjoint (hexVerts (hCopy H1)) (hexVerts (hCopy H2)))
    (ring : List (HexSet × Fin 6 × Fin 6))
    (hlen : 3 ≤ ring.length)
    (hnd_H : (ring.map Prod.fst).Nodup)
    (hport_ne : ∀ e ∈ ring, e.2.1 ≠ e.2.2)
    (hstep_adj : ∀ idx (hidx : idx + 1 < ring.length),
      G.Adj (hCopy (ring[idx]).1 (ring[idx]).2.2) (hCopy (ring[idx + 1]).1 (ring[idx + 1]).2.1))
    (hclose_adj : ∀ hne : ring ≠ [],
      G.Adj (hCopy (ring.getLast hne).1 (ring.getLast hne).2.2) (hCopy (ring.head hne).1 (ring.head hne).2.1))
    (hb2 : ring.countP (fun e => decide (dist6 e.2.1 e.2.2 = 2)) = 2)
    (hc1 : ring.countP (fun e => decide (dist6 e.2.1 e.2.2 = 3)) ≤ 1)
    (ha1 : 1 ≤ ring.countP (fun e => decide (dist6 e.2.1 e.2.2 = 1))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  let N := ring.length
  let S1 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 1)
  let S2 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 2)
  let S3 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 3)
  have hcount_eq (d : ℕ) :
      (Finset.univ.filter (fun i : Fin N => dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = d)).card =
        ring.countP (fun e => decide (dist6 e.2.1 e.2.2 = d)) := by
    have h1 : ring = (List.finRange N).map (fun i : Fin N => ring[i.val]) := by
      apply List.ext_getElem (by simp [N])
      intro idx h1 h2; simp
    conv_rhs => rw [h1, List.countP_map, List.countP_eq_length_filter]
    have hnd_f : ((List.finRange N).filter ((fun e => decide (dist6 e.2.1 e.2.2 = d)) ∘ (fun i : Fin N => ring[i.val]))).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1; ext i; simp
  -- Pick T1 ⊆ S1 of size s1 and T2 ⊆ S2 of size s2 from ring_pow_two_choice!
  have hS1 : 1 ≤ S1.card := by simpa [S1, hcount_eq 1] using ha1
  have hS2 : S2.card = 2 := by simpa [S2, hcount_eq 2] using hb2
  have hS3 : S3.card ≤ 1 := by simpa [S3, hcount_eq 3] using hc1
  obtain ⟨k, s1, s2, hk2, hs1_le, hs2_le, hsum_eq⟩ := ring_pow_two_choice S1.card S3.card hS1 hS3
  obtain ⟨T1, hT1_sub, hT1_card⟩ := exists_subset_card S1 s1 hs1_le
  obtain ⟨T2, hT2_sub, hT2_card⟩ := exists_subset_card S2 s2 (by omega)
  let ch : Fin N → Bool := fun i => decide (i ∈ T1 ∨ i ∈ T2)
  let seg : Fin N → List V := fun i =>
    (hexArc (ring[i.val]).2.1 (ring[i.val]).2.2 (ch i)).map (hCopy (ring[i.val]).1)
  let walk : List V := (List.finRange N).flatMap seg
  have hpart : S1 ∪ S2 ∪ S3 = Finset.univ := by
    ext i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
    rcases dist6_cases _ _ hne with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp [S1, S2] at h1 h2; omega
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun i h1 h3 => by
    simp [S1, S3] at h1 h3; omega
  have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h2 h3 => by
    simp [S2, S3] at h2 h3; omega
  have hT12_disj : Disjoint T1 T2 := Disjoint.mono hT1_sub hT2_sub hdisj12
  -- Length of walk = 2 ^ k
  have hwalk_len : walk.length = 2 ^ k := by
    rw [show walk = (List.finRange N).flatMap seg from rfl, List.length_flatMap]
    have hsum : ((List.finRange N).map (fun i => (seg i).length)).sum = ∑ i : Fin N, (seg i).length :=
      (Fin.sum_univ_def _).symm
    rw [hsum, ← hpart]
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    rw [Finset.sum_union hd12_3, Finset.sum_union hdisj12]
    have hsum1 : ∑ i ∈ S1, (seg i).length = 2 * S1.card + 4 * s1 := by
      have hterm : ∀ i ∈ S1, (seg i).length = 2 + if i ∈ T1 then 4 else 0 := by
        intro i hi
        have hd1 : dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 1 := (Finset.mem_filter.mp hi).2
        have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
        have hnot2 : i ∉ T2 := fun h => Finset.disjoint_left.mp hdisj12 hi (hT2_sub h)
        by_cases h1 : i ∈ T1
        · have hch : ch i = true := by simp [ch, h1]
          simp only [seg, hch, List.length_map, hexArc_len_true _ _ hne, hd1, h1, ite_true]
        · have hch : ch i = false := by simp [ch, h1, hnot2]
          simp only [seg, hch, List.length_map, hexArc_len_false _ _ hne, hd1, h1, ite_false]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hf : (∑ i ∈ S1, if i ∈ T1 then 4 else 0) = 4 * T1.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hfilt : S1.filter (fun i => i ∈ T1) = T1 := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT1_sub h, h⟩⟩
        rw [hfilt]; ring
      rw [hf, hT1_card]; ring
    have hsum2 : ∑ i ∈ S2, (seg i).length = 6 + 2 * s2 := by
      have hterm : ∀ i ∈ S2, (seg i).length = 3 + if i ∈ T2 then 2 else 0 := by
        intro i hi
        have hd2 : dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 2 := (Finset.mem_filter.mp hi).2
        have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
        have hnot1 : i ∉ T1 := fun h => Finset.disjoint_left.mp hdisj12 (hT1_sub h) hi
        by_cases h2 : i ∈ T2
        · have hch : ch i = true := by simp [ch, h2]
          simp only [seg, hch, List.length_map, hexArc_len_true _ _ hne, hd2, h2, ite_true]
        · have hch : ch i = false := by simp [ch, hnot1, h2]
          simp only [seg, hch, List.length_map, hexArc_len_false _ _ hne, hd2, h2, ite_false]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hf : (∑ i ∈ S2, if i ∈ T2 then 2 else 0) = 2 * T2.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hfilt : S2.filter (fun i => i ∈ T2) = T2 := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT2_sub h, h⟩⟩
        rw [hfilt]; ring
      rw [hf, hT2_card, hS2]
    have hsum3 : ∑ i ∈ S3, (seg i).length = 4 * S3.card := by
      have hterm : ∀ i ∈ S3, (seg i).length = 4 := by
        intro i hi
        have hd3 : dist6 (ring[i.val]).2.1 (ring[i.val]).2.2 = 3 := (Finset.mem_filter.mp hi).2
        have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
        cases hch : ch i
        · simp [seg, hch, hexArc_len_false _ _ hne, hd3]
        · simp [seg, hch, hexArc_len_true _ _ hne, hd3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
    rw [hsum1, hsum2, hsum3]
    omega
  -- Nodup, IsChain, and closing edge of walk
  have hseg_ne : ∀ i : Fin N, seg i ≠ [] := fun i => by
    simp [seg, hexArc_ne_nil _ _ _ (hport_ne (ring[i.val]) (List.getElem_mem _))]
  have hseg_nodup : ∀ i : Fin N, (seg i).Nodup := fun i =>
    (hexArc_nodup _ _ _ (hport_ne (ring[i.val]) (List.getElem_mem _))).map (hCopy _).injective
  have hseg_disj : ∀ i j : Fin N, i ≠ j → List.Disjoint (seg i) (seg j) := by
    intro i j hij v hvi hvj
    rcases List.mem_map.mp hvi with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hvj with ⟨b, _, hb⟩
    have hHne : (ring[i.val]).1 ≠ (ring[j.val]).1 := by
      intro heq
      have hfin := (List.nodup_iff_injective_getElem.mp hnd_H)
        (a₁ := ⟨i.val, by simp [N]⟩) (a₂ := ⟨j.val, by simp [N]⟩) (by simpa using heq)
      exact hij (Fin.ext (Fin.mk.inj hfin))
    exact Finset.disjoint_left.mp (hHex_disj _ _ hHne)
      (mem_hexVerts_iff.mpr ⟨a, rfl⟩)
      (mem_hexVerts_iff.mpr ⟨b, hb⟩)
  have hwalk_nodup : walk.Nodup := by
    rw [show walk = (List.finRange N).flatMap seg from rfl, List.nodup_flatMap]
    exact ⟨fun i _ => hseg_nodup i, (List.nodup_finRange N).imp_of_mem (fun {i j} _ _ hij => hseg_disj i j hij)⟩
  have hseg_chain : ∀ i : Fin N, (seg i).IsChain G.Adj := fun i =>
    isChain_map (hCopy _) (fun _ _ h => (hCopy _).toHom.map_rel' h)
      (hexArc_chain _ _ _ (hport_ne (ring[i.val]) (List.getElem_mem _)))
  have hseg_head : ∀ i : Fin N, (seg i).head (hseg_ne i) = hCopy (ring[i.val]).1 (ring[i.val]).2.1 := by
    intro i
    have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
    simp [seg, List.head_map, hexArc_head _ _ _ (hexArc_ne_nil _ _ _ hne) hne]
  have hseg_last : ∀ i : Fin N, (seg i).getLast (hseg_ne i) = hCopy (ring[i.val]).1 (ring[i.val]).2.2 := by
    intro i
    have hne := hport_ne (ring[i.val]) (List.getElem_mem _)
    simp [seg, List.getLast_map, hexArc_last _ _ _ (hexArc_ne_nil _ _ _ hne) hne]
  have hflat_ch : ∀ (ls : List (Fin N)), ls.IsChain (fun i j => j.val = i.val + 1) →
      (ls.flatMap seg).IsChain G.Adj := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons i rest ih =>
      intro hch
      cases rest with
      | nil => simpa using hseg_chain i
      | cons j ts =>
        simp only [List.flatMap_cons]
        have hj_eq : j.val = i.val + 1 := (List.isChain_cons_cons.mp hch).1
        rw [List.isChain_append]
        refine ⟨hseg_chain i, ih (List.isChain_cons_cons.mp hch).2, fun x hx y hy => ?_⟩
        have hx' : x = hCopy (ring[i.val]).1 (ring[i.val]).2.2 := by
          have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast (hseg_ne i)))
          rw [this, hseg_last i]
        have hrest_ne : (j :: ts).flatMap seg ≠ [] := by
          simp only [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (hseg_ne j) _
        have hy' : y = hCopy (ring[j.val]).1 (ring[j.val]).2.1 := by
          have := Option.some.inj (hy.symm.trans (List.head?_eq_some_head hrest_ne))
          rw [this]; simp only [List.flatMap_cons, List.head_append_of_ne_nil (hseg_ne j)]; exact hseg_head j
        rw [hx', hy']
        have hstep := hstep_adj i.val (by omega)
        simpa [hj_eq] using hstep
  have hwalk_chain : walk.IsChain G.Adj := by
    apply hflat_ch
    rw [List.isChain_iff_getElem]
    intro idx hidx; simp
  have hwalk_len3 : 3 ≤ walk.length := by
    rw [hwalk_len]
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2
    have h4 : 4 ≤ 2 ^ k := by simpa using this
    omega
  have hwalk_close : ∀ h : walk ≠ [], G.Adj (walk.getLast h) (walk.head h) := by
    intro hne
    have hNpos : 0 < N := by omega
    have hfr_ne : List.finRange N ≠ [] := by rw [← List.length_pos_iff, List.length_finRange]; omega
    have hring_ne : ring ≠ [] := List.ne_nil_of_length_pos hNpos
    have hhead_w : walk.head hne = hCopy (ring.head hring_ne).1 (ring.head hring_ne).2.1 := by
      have hfr_eq : List.finRange N = ⟨0, hNpos⟩ :: (List.finRange N).tail := by
        cases hfr : List.finRange N with
        | nil => exact absurd hfr hfr_ne
        | cons x xs =>
          have hx0 : x = ⟨0, hNpos⟩ := by
            have := congrArg (fun l => l[0]?) hfr
            rw [List.getElem?_eq_getElem (by simp; omega)] at this
            simp at this
            exact this.symm
          simp [hx0]
      have hw_eq : walk = seg ⟨0, hNpos⟩ ++ ((List.finRange N).tail).flatMap seg := by
        conv_lhs => rw [show walk = (List.finRange N).flatMap seg from rfl, hfr_eq, List.flatMap_cons]
      have h1 : (seg ⟨0, hNpos⟩ ++ ((List.finRange N).tail).flatMap seg).head (hw_eq ▸ hne) =
          (seg ⟨0, hNpos⟩).head (hseg_ne _) := List.head_append_of_ne_nil (hseg_ne _)
      have h2 : walk.head hne = (seg ⟨0, hNpos⟩).head (hseg_ne _) := by simpa [hw_eq] using h1
      rw [h2, hseg_head, List.head_eq_getElem]
    have hlast_w : walk.getLast hne = hCopy (ring.getLast hring_ne).1 (ring.getLast hring_ne).2.2 := by
      have hfr_last : (List.finRange N).getLast hfr_ne = ⟨N - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]; simp
      have hfr_eq : List.finRange N = (List.finRange N).dropLast ++ [⟨N - 1, by omega⟩] := by
        rw [← hfr_last, List.dropLast_append_getLast hfr_ne]
      have hw_eq : walk = ((List.finRange N).dropLast).flatMap seg ++ seg ⟨N - 1, by omega⟩ := by
        conv_lhs => rw [show walk = (List.finRange N).flatMap seg from rfl, hfr_eq, List.flatMap_append, List.flatMap_singleton]
      have h1 : (((List.finRange N).dropLast).flatMap seg ++ seg ⟨N - 1, by omega⟩).getLast (hw_eq ▸ hne) =
          (seg ⟨N - 1, by omega⟩).getLast (hseg_ne _) := List.getLast_append_of_ne_nil _ (hseg_ne _)
      have h2 : walk.getLast hne = (seg ⟨N - 1, by omega⟩).getLast (hseg_ne _) := by simpa [hw_eq] using h1
      rw [h2, hseg_last, List.getLast_eq_getElem]
    rw [hhead_w, hlast_w]
    exact hclose_adj hring_ne
  have hcyc := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G walk hwalk_len3 hwalk_nodup hwalk_chain hwalk_close
  rw [hwalk_len] at hcyc
  exact ⟨k, hk2, hcyc⟩

private lemma case_t1_two_paths {V : Type} [Fintype V] {G : SimpleGraph V}
    {HexSet : Type} [DecidableEq HexSet]
    (hCopy : HexSet → (cycleGraph 6).Copy G)
    (hHex_disj : ∀ H1 H2 : HexSet, H1 ≠ H2 → Disjoint (hexVerts (hCopy H1)) (hexVerts (hCopy H2)))
    (outTo : HexSet → Fin 3 → HexSet) (outInPort : HexSet → Fin 3 → Fin 3)
    (hout_adj : ∀ H p, G.Adj (hCopy H (portOut p)) (hCopy (outTo H p) (portIn (outInPort H p))))
    (hout_inj : ∀ H p1 p2, outTo H p1 = outTo H p2 → p1 = p2)
    (hinPort_inj : ∀ {u1 u2 W0 : HexSet}, u1 ≠ u2 → t1DirEdge outTo u1 W0 → t1DirEdge outTo u2 W0 →
      outInPort u1 (t1EdgePort outTo u1 W0) ≠ outInPort u2 (t1EdgePort outTo u2 W0))
    (W V0 : HexSet) (int1 int2 : List HexSet) (bad : Option HexSet)
    (hnd : (W :: V0 :: (int1 ++ int2)).Nodup)
    (hch1 : (W :: int1 ++ [V0]).IsChain (t1DirEdge outTo))
    (hch2 : (W :: int2 ++ [V0]).IsChain (t1DirEdge outTo))
    (hd1_1 : ∀ idx (h : idx + 2 < (W :: int1 ++ [V0]).length),
      t1IsD1Turn outTo outInPort ((W :: int1 ++ [V0])[idx]) ((W :: int1 ++ [V0])[idx + 1]) ((W :: int1 ++ [V0])[idx + 2]))
    (hd1_2 : ∀ idx (h : idx + 2 < (W :: int2 ++ [V0]).length),
      ((W :: int2 ++ [V0])[idx + 1] : HexSet) ∈ bad.toList ∨
      t1IsD1Turn outTo outInPort ((W :: int2 ++ [V0])[idx]) ((W :: int2 ++ [V0])[idx + 1]) ((W :: int2 ++ [V0])[idx + 2]))
    (hex_good : ∃ u ∈ int1 ++ int2, u ∉ bad.toList) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  let DirEdge := t1DirEdge outTo
  let edgePort := t1EdgePort outTo
  let isD1Turn := t1IsD1Turn outTo outInPort
  let buildIntTriples := t1BuildIntTriples outTo outInPort
  have hedgePort_spec : ∀ {u v : HexSet}, DirEdge u v → outTo u (edgePort u v) = v := t1EdgePort_spec
  have hbuild_map := t1BuildIntTriples_map outTo outInPort
  have ring_lifts := case_t1_ring_lifts hCopy hHex_disj
  let V := V0
  have hWV : W ≠ V := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hlen_pos : 1 ≤ int1.length + int2.length := by
    obtain ⟨u, hu, _⟩ := hex_good
    have := List.length_pos_of_mem hu
    simp only [List.length_append] at this; omega
  -- First and last neighbors of W and V along P1 = W :: int1 ++ [V] and P2 = W :: int2 ++ [V]
  let l1 := match int1 with | [] => V | x :: _ => x
  let r1 := match int2 with | [] => V | x :: _ => x
  let l2 := (W :: int1).getLast (List.cons_ne_nil _ _)
  let r2 := (W :: int2).getLast (List.cons_ne_nil _ _)
  have hl1_ne_r1 : l1 ≠ r1 := by
    cases int1 with
    | nil =>
      cases int2 with
      | nil => simp at hlen_pos
      | cons y ys =>
        simp only [l1, r1]
        simp only [List.nodup_cons, List.mem_cons, List.nil_append, not_or] at hnd
        exact hnd.2.1.1
    | cons x xs =>
      cases int2 with
      | nil =>
        simp only [l1, r1]
        simp only [List.nodup_cons, List.mem_cons, List.cons_append, not_or] at hnd
        exact Ne.symm hnd.2.1.1
      | cons y ys =>
        simp only [l1, r1]
        have hnd_app : ((x :: xs) ++ (y :: ys)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        have hxy := (List.nodup_append.mp hnd_app).2.2 x List.mem_cons_self y List.mem_cons_self
        exact hxy
  have hl2_ne_r2 : l2 ≠ r2 := by
    cases int1 with
    | nil =>
      cases int2 with
      | nil => simp at hlen_pos
      | cons y ys =>
        simp only [l2, r2, List.getLast_singleton]
        have hmem : (W :: y :: ys).getLast (List.cons_ne_nil _ _) ∈ y :: ys := by
          rw [List.getLast_cons (List.cons_ne_nil y ys)]; exact List.getLast_mem _
        have hW_not : W ∉ y :: ys := by
          simp only [List.nodup_cons, List.mem_cons, List.nil_append, not_or] at hnd
          simp [hnd.1.2]
        exact fun h => hW_not (h ▸ hmem)
    | cons x xs =>
      cases int2 with
      | nil =>
        simp only [l2, r2, List.getLast_singleton]
        have hmem : (W :: x :: xs).getLast (List.cons_ne_nil _ _) ∈ x :: xs := by
          rw [List.getLast_cons (List.cons_ne_nil x xs)]; exact List.getLast_mem _
        have hW_not : W ∉ x :: xs := by
          simp only [List.nodup_cons, List.mem_cons, List.cons_append, List.mem_append, not_or] at hnd
          simp [hnd.1.2.1, hnd.1.2.2.1]
        exact fun h => hW_not (h ▸ hmem)
      | cons y ys =>
        simp only [l2, r2]
        have hm1 : (W :: x :: xs).getLast (List.cons_ne_nil _ _) ∈ x :: xs := by
          rw [List.getLast_cons (List.cons_ne_nil x xs)]; exact List.getLast_mem _
        have hm2 : (W :: y :: ys).getLast (List.cons_ne_nil _ _) ∈ y :: ys := by
          rw [List.getLast_cons (List.cons_ne_nil y ys)]; exact List.getLast_mem _
        have hnd_app : ((x :: xs) ++ (y :: ys)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        exact (List.nodup_append.mp hnd_app).2.2 _ hm1 _ hm2
  -- Directed edges at W and V
  have he_Wl1 : DirEdge W l1 := by
    cases int1 with
    | nil => simpa [l1] using hch1
    | cons x xs => exact (List.isChain_cons_cons.mp hch1).1
  have he_Wr1 : DirEdge W r1 := by
    cases int2 with
    | nil => simpa [r1] using hch2
    | cons y ys => exact (List.isChain_cons_cons.mp hch2).1
  have he_l2V : DirEdge l2 V := by
    have hget := (List.isChain_iff_getElem.mp hch1) ((W :: int1).length - 1) (by simp)
    have hlast_eq : (W :: int1 ++ [V])[(W :: int1).length - 1]'(by simp) = l2 := by
      have h1 : ((W :: int1) ++ [V])[(W :: int1).length - 1]'(by simp) = (W :: int1)[(W :: int1).length - 1]'(by simp) :=
        List.getElem_append_left (by simp)
      rw [← List.getLast_eq_getElem (List.cons_ne_nil W int1)] at h1
      simpa [List.cons_append, l2] using h1
    have hV_eq : (W :: int1 ++ [V])[((W :: int1).length - 1) + 1]'(by simp) = V := by
      simp [List.cons_append]
    rwa [hlast_eq, hV_eq] at hget
  have he_r2V : DirEdge r2 V := by
    have hget := (List.isChain_iff_getElem.mp hch2) ((W :: int2).length - 1) (by simp)
    have hlast_eq : (W :: int2 ++ [V])[(W :: int2).length - 1]'(by simp) = r2 := by
      have h1 : ((W :: int2) ++ [V])[(W :: int2).length - 1]'(by simp) = (W :: int2)[(W :: int2).length - 1]'(by simp) :=
        List.getElem_append_left (by simp)
      rw [← List.getLast_eq_getElem (List.cons_ne_nil W int2)] at h1
      simpa [List.cons_append, r2] using h1
    have hV_eq : (W :: int2 ++ [V])[((W :: int2).length - 1) + 1]'(by simp) = V := by
      simp [List.cons_append]
    rwa [hlast_eq, hV_eq] at hget
  -- Assemble ring = (W, portOut r1, portOut l1) :: t1 ++ (V, portIn l2, portIn r2) :: t2.reverse
  let eW : HexSet × Fin 6 × Fin 6 := (W, portOut (edgePort W r1), portOut (edgePort W l1))
  let eV : HexSet × Fin 6 × Fin 6 := (V, portIn (outInPort l2 (edgePort l2 V)), portIn (outInPort r2 (edgePort r2 V)))
  let t1 := t1BuildIntTriples outTo outInPort false W V int1
  let t2 := (t1BuildIntTriples outTo outInPort true W V int2).reverse
  let ring := eW :: (t1 ++ (eV :: t2))
  -- Distinct out-ports at W and distinct in-ports at V
  have hpW_ne : edgePort W r1 ≠ edgePort W l1 := fun h =>
    hl1_ne_r1 ((hedgePort_spec he_Wl1).symm.trans ((congrArg (outTo W) h.symm).trans (hedgePort_spec he_Wr1)))
  have hpV_ne : outInPort l2 (edgePort l2 V) ≠ outInPort r2 (edgePort r2 V) :=
    hinPort_inj hl2_ne_r2 he_l2V he_r2V
  obtain ⟨ht1_mem, ht1_len, ht1_get⟩ := t1BuildIntTriples_props outTo outInPort false W V int1 hch1
  obtain ⟨ht2_mem, ht2_len, ht2_get⟩ := t1BuildIntTriples_props outTo outInPort true W V int2 hch2
  have ht1_len' : t1.length = int1.length := ht1_len
  have ht2_len' : t2.length = int2.length := by simp [t2, ht2_len]
  -- Apply ring_lifts!
  apply ring_lifts ring
  · -- 3 <= ring.length
    simp only [ring, List.length_cons, List.length_append, List.length_reverse, t1, t2, ht1_len, ht2_len]
    omega
  · -- (ring.map Prod.fst).Nodup
    have hmap : ring.map Prod.fst = W :: (int1 ++ (V :: int2.reverse)) := by
      simp [ring, eW, eV, t1, t2, List.map_append, List.map_reverse, t1BuildIntTriples_map]
    rw [hmap]
    -- Permutation of W :: V :: (int1 ++ int2)
    have hperm : List.Perm (W :: (int1 ++ (V :: int2.reverse))) (W :: V :: (int1 ++ int2)) :=
      List.Perm.cons W (List.Perm.trans List.perm_middle
        (List.Perm.cons V (List.Perm.append_left int1 (List.reverse_perm int2))))
    exact hperm.nodup_iff.mpr hnd
  · -- ∀ e ∈ ring, e.2.1 ≠ e.2.2
    intro e he
    simp only [ring, List.mem_cons, List.mem_append, List.mem_reverse, t1, t2] at he
    rcases he with rfl | h1 | rfl | h2
    · exact fun h => hpW_ne (portOut_inj h)
    · exact (ht1_mem e h1).1
    · exact fun h => hpV_ne (portIn_inj h)
    · exact (ht2_mem e h2).1
  · -- Consecutive adjacencies along ring
    intro idx hidx
    have hlen_ring : ring.length = 1 + int1.length + 1 + int2.length := by
      simp [ring, t1, t2, ht1_len, ht2_len]; omega
    have hring_pos : ∀ k (hk : k ≠ 0) (hlt : k < ring.length),
        ring[k]'hlt = (t1 ++ eV :: t2)[k - 1]'(by simp only [ring, List.length_cons] at hlt; omega) := by
      intro k hk hlt; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; rfl
    -- Split on which segment idx lies in: 0 (eW), [1..int1.length] (t1), int1.length+1 (eV), rest (t2)
    by_cases h0 : idx = 0
    · subst h0
      cases int1 with
      | nil =>
        simp only [ring, t1, t1BuildIntTriples, List.nil_append, List.getElem_cons_zero,
          List.getElem_cons_succ, eW, eV, l1, l2, List.getLast_singleton]
        have h := hout_adj W (edgePort W V)
        rwa [hedgePort_spec he_Wl1] at h
      | cons x xs =>
        have hg0 := ht1_get 0 (by simp)
        have hr0 : ring[0]'(by omega) = eW := rfl
        have hr1 : ring[0 + 1]'(by omega) = t1[0]'(by simp [ht1_len']) := by
          simp only [ring, List.getElem_cons_succ]
          exact List.getElem_append_left (by simp [ht1_len'])
        have hp0 : (W :: (x :: xs) ++ [V])[0]'(by simp) = W := rfl
        have hp1 : (W :: (x :: xs) ++ [V])[0 + 1]'(by simp) = x := rfl
        rw [hr0, hr1, hg0.1, (hg0.2.1 rfl).1, hp0, hp1]
        simp only [eW, l1]
        have h := hout_adj W (edgePort W x)
        rwa [hedgePort_spec he_Wl1] at h
    · by_cases h1 : idx < int1.length
      · -- Both idx and idx+1 in t1 (indices idx-1 and idx of t1)
        have hidx_pos : 1 ≤ idx := by omega
        have hgA := ht1_get (idx - 1) (by omega)
        have hgB := ht1_get idx (by omega)
        have hrA : ring[idx] = t1[idx - 1]'(by omega) := by
          rw [hring_pos idx h0 _, List.getElem_append_left (by omega)]
        have hrB : ring[idx + 1] = t1[idx]'(by omega) := by
          simp only [ring, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
        rw [hrA, hrB, hgA.1, (hgA.2.1 rfl).2, hgB.1, (hgB.2.1 rfl).1]
        have hstep_dir : DirEdge ((W :: int1 ++ [V])[idx]'(by simp; omega))
            ((W :: int1 ++ [V])[idx + 1]'(by simp; omega)) :=
          (List.isChain_iff_getElem.mp hch1) idx (by simp; omega)
        have hidx1 : (idx - 1) + 1 = idx := by omega
        have hidx2 : (idx - 1) + 2 = idx + 1 := by omega
        simp only [hidx1, hidx2]
        have h := hout_adj ((W :: int1 ++ [V])[idx]'(by simp; omega))
            (edgePort ((W :: int1 ++ [V])[idx]'(by simp; omega))
              ((W :: int1 ++ [V])[idx + 1]'(by simp; omega)))
        rwa [hedgePort_spec hstep_dir] at h
      · by_cases h2 : idx = int1.length
        · -- Transition from last of t1 (idx = int1.length >= 1) to eV!
          subst h2
          have hlen1 : 1 ≤ int1.length := by omega
          have hgA := ht1_get (int1.length - 1) (by omega)
          have hrA : ring[int1.length] = t1[int1.length - 1]'(by omega) := by
            rw [hring_pos int1.length h0 _, List.getElem_append_left (by omega)]
          have hrB : ring[int1.length + 1] = eV := by
            simp only [ring, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]
            have : int1.length - t1.length = 0 := by omega
            simp [this]
          rw [hrA, hrB, hgA.1, (hgA.2.1 rfl).2]
          simp only [eV]
          have hcur : (W :: int1 ++ [V])[(int1.length - 1) + 1]'(by simp) = l2 := by
            have h1 : (int1.length - 1) + 1 = (W :: int1).length - 1 := by simp; omega
            have h2 : ((W :: int1) ++ [V])[(W :: int1).length - 1]'(by simp) = (W :: int1)[(W :: int1).length - 1]'(by simp) :=
              List.getElem_append_left (by simp)
            rw [← List.getLast_eq_getElem (List.cons_ne_nil W int1)] at h2
            simpa [h1, List.cons_append, l2] using h2
          have hnxt : (W :: int1 ++ [V])[(int1.length - 1) + 2]'(by simp; omega) = V := by
            have h1 : (int1.length - 1) + 2 = (W :: int1).length := by simp; omega
            simp [List.cons_append, h1]
          rw [hcur, hnxt]
          have h := hout_adj l2 (edgePort l2 V)
          rwa [hedgePort_spec he_l2V] at h
        · by_cases h3 : idx = int1.length + 1
          · -- Transition from eV to first of t2 (which is LAST of t1BuildIntTriples outTo outInPort true W V int2)!
            subst h3
            have hlen2 : 1 ≤ int2.length := by omega
            have hrA : ring[int1.length + 1] = eV := by
              simp only [ring, List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have : int1.length - t1.length = 0 := by omega
              simp [this]
            have hrB : ring[int1.length + 2] = (t1BuildIntTriples outTo outInPort true W V int2)[int2.length - 1]'(by omega) := by
              simp only [ring, List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have hsub : int1.length + 1 - t1.length = 1 := by omega
              simp only [hsub, List.getElem_cons_succ, t2, List.getElem_reverse]
              congr 1; omega
            have hgB := ht2_get (int2.length - 1) (by omega)
            rw [hrA, hrB, hgB.1, (hgB.2.2.1 rfl).1]
            simp only [eV]
            have hcur : (W :: int2 ++ [V])[(int2.length - 1) + 1]'(by simp) = r2 := by
              have h1 : (int2.length - 1) + 1 = (W :: int2).length - 1 := by simp; omega
              have h2 : ((W :: int2) ++ [V])[(W :: int2).length - 1]'(by simp) = (W :: int2)[(W :: int2).length - 1]'(by simp) :=
                List.getElem_append_left (by simp)
              rw [← List.getLast_eq_getElem (List.cons_ne_nil W int2)] at h2
              simpa [h1, List.cons_append, r2] using h2
            have hnxt : (W :: int2 ++ [V])[(int2.length - 1) + 2]'(by simp; omega) = V := by
              have h1 : (int2.length - 1) + 2 = (W :: int2).length := by simp; omega
              simp [List.cons_append, h1]
            rw [hcur, hnxt]
            have h := (hout_adj r2 (edgePort r2 V)).symm
            rwa [hedgePort_spec he_r2V] at h
          · -- Both idx and idx + 1 in t2 (reversed t1BuildIntTriples outTo outInPort true)!
            let j := idx - (int1.length + 2)
            have hj_lt : j + 1 < int2.length := by omega
            let kA := int2.length - 1 - j
            let kB := int2.length - 2 - j
            have hrA : ring[idx] = (t1BuildIntTriples outTo outInPort true W V int2)[kA]'(by omega) := by
              rw [hring_pos idx h0 _, List.getElem_append_right (by omega)]
              have hsub : idx - 1 - t1.length = j + 1 := by omega
              simp only [hsub, List.getElem_cons_succ, t2, List.getElem_reverse]
              congr 1; omega
            have hrB : ring[idx + 1] = (t1BuildIntTriples outTo outInPort true W V int2)[kB]'(by omega) := by
              simp only [ring, List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have hsub : idx - t1.length = j + 2 := by omega
              simp only [hsub, List.getElem_cons_succ, t2, List.getElem_reverse]
              congr 1; omega
            have hgA := ht2_get kA (by omega)
            have hgB := ht2_get kB (by omega)
            rw [hrA, hrB, hgA.1, (hgA.2.2.1 rfl).2, hgB.1, (hgB.2.2.1 rfl).1]
            have hkAB : kB + 2 = kA + 1 := by omega
            have hkA0 : kB + 1 = kA := by omega
            simp only [hkAB, ← hkA0]
            have hstep_dir : DirEdge ((W :: int2 ++ [V])[kB + 1]'(by simp; omega))
                ((W :: int2 ++ [V])[kB + 2]'(by simp; omega)) :=
              (List.isChain_iff_getElem.mp hch2) (kB + 1) (by simp; omega)
            have helem : (W :: int2 ++ [V])[kB + 2]'(by simp; omega) =
                (W :: int2 ++ [V])[kA + 1]'(by simp; omega) := by congr 1
            have h := (hout_adj ((W :: int2 ++ [V])[kB + 1]'(by simp; omega))
                (edgePort ((W :: int2 ++ [V])[kB + 1]'(by simp; omega))
                  ((W :: int2 ++ [V])[kB + 2]'(by simp; omega)))).symm
            rwa [hedgePort_spec hstep_dir, helem] at h
  · -- Closing edge from ring.getLast to ring.head = eW
    intro hne
    simp only [ring, List.head_cons]
    cases int2 with
    | nil =>
      have ht2_nil : t2 = [] := by simp [t2, t1BuildIntTriples]
      have hlast : (eW :: (t1 ++ (eV :: t2))).getLast hne = eV := by
        have hreq : eW :: (t1 ++ (eV :: t2)) = eW :: (t1 ++ [eV]) := by simp [ht2_nil]
        have h1 : (eW :: (t1 ++ [eV])).getLast (hreq ▸ hne) = eV := by
          rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil t1 (List.cons_ne_nil eV []))]
          simp
        simpa [hreq] using h1
      rw [hlast]
      simp only [eV, eW, r1, r2, List.getLast_singleton]
      have h := (hout_adj W (edgePort W V)).symm
      rwa [hedgePort_spec he_Wr1] at h
    | cons y ys =>
      have ht2_ne : t2 ≠ [] := by simp [t2, t1BuildIntTriples]
      have hlast : (eW :: (t1 ++ (eV :: t2))).getLast hne = t2.getLast ht2_ne := by
        rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil t1 (List.cons_ne_nil eV t2)),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil eV t2),
          List.getLast_cons ht2_ne]
      rw [hlast]
      have ht2_last : t2.getLast ht2_ne = (t1BuildIntTriples outTo outInPort true W V (y :: ys))[0]'(by simp [t1BuildIntTriples]) := by
        simp [t2, List.getLast_reverse, List.head_eq_getElem]
      rw [ht2_last]
      simp only [t1BuildIntTriples, List.getElem_cons_zero, eW, r1]
      have h := (hout_adj W (edgePort W y)).symm
      rwa [hedgePort_spec he_Wr1] at h
  · -- countP (dist = 2) = 2
    have hc_t1 : t1.countP (fun e => decide (dist6 e.2.1 e.2.2 = 2)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he; rcases (ht1_mem e he).2 with h | h <;> simp [h]
    have hc_t2 : t2.countP (fun e => decide (dist6 e.2.1 e.2.2 = 2)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he; rcases (ht2_mem e (List.mem_reverse.mp he)).2 with h | h <;> simp [h]
    have hdW : dist6 eW.2.1 eW.2.2 = 2 := portOut_dist _ _ hpW_ne
    have hdV : dist6 eV.2.1 eV.2.2 = 2 := portIn_dist _ _ hpV_ne
    simp [ring, List.countP_append, hc_t1, hc_t2, hdW, hdV]
  · -- countP (dist = 3) <= 1
    have hc_t1 : t1.countP (fun e => decide (dist6 e.2.1 e.2.2 = 3)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      have ht1_len' : t1.length = int1.length := ht1_len
      have hg := ht1_get idx (by omega)
      have hd1 : dist6 (t1[idx]).2.1 (t1[idx]).2.2 = 1 :=
        hg.2.2.2.mpr (hd1_1 idx (by simp; omega))
      simp [hd1]
    have hdW : dist6 eW.2.1 eW.2.2 ≠ 3 := by rw [portOut_dist _ _ hpW_ne]; decide
    have hdV : dist6 eV.2.1 eV.2.2 ≠ 3 := by rw [portIn_dist _ _ hpV_ne]; decide
    have hc_t2 : t2.countP (fun e => decide (dist6 e.2.1 e.2.2 = 3)) ≤ 1 := by
      rw [show t2 = (t1BuildIntTriples outTo outInPort true W V int2).reverse from rfl, List.countP_reverse]
      -- Every entry in t1BuildIntTriples outTo outInPort true W V int2 with dist = 3 has e.1 ∈ bad.toList!
      have hsub_bad : ∀ e ∈ t1BuildIntTriples outTo outInPort true W V int2,
          dist6 e.2.1 e.2.2 = 3 → e.1 ∈ bad.toList := by
        intro e he h3
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
        have hg := ht2_get idx (by omega)
        rcases hd1_2 idx (by simp; omega) with hbad | hd1
        · rwa [hg.1]
        · have h1 := hg.2.2.2.mpr hd1
          omega
      cases bad with
      | none =>
        have hz : (t1BuildIntTriples outTo outInPort true W V int2).countP (fun e => decide (dist6 e.2.1 e.2.2 = 3)) = 0 := by
          rw [List.countP_eq_zero]; intro e he; simp only [decide_eq_true_eq]
          intro h3; exact absurd (hsub_bad e he h3) (by simp)
        omega
      | some b0 =>
        -- Since (t1BuildIntTriples outTo outInPort true W V int2).map Prod.fst = int2 is Nodup, at most 1 element has e.1 = b0!
        have hnd_int2 : int2.Nodup :=
          (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2.1
        have hnd_ts : ((t1BuildIntTriples outTo outInPort true W V int2).map Prod.fst).Nodup := by
          rw [t1BuildIntTriples_map]; exact hnd_int2
        have hle_b0 : (t1BuildIntTriples outTo outInPort true W V int2).countP (fun e => decide (dist6 e.2.1 e.2.2 = 3)) ≤
            (t1BuildIntTriples outTo outInPort true W V int2).countP (fun e => decide (e.1 = b0)) := by
          apply List.countP_mono_left
          intro e he h3
          simp only [decide_eq_true_eq] at h3 ⊢
          simpa using hsub_bad e he h3
        have hcnt_b0 : (t1BuildIntTriples outTo outInPort true W V int2).countP (fun e => decide (e.1 = b0)) ≤ 1 := by
          rw [show (fun e : HexSet × Fin 6 × Fin 6 => decide (e.1 = b0)) = (fun x => decide (x = b0)) ∘ Prod.fst from rfl,
            ← List.countP_map]
          rw [t1BuildIntTriples_map]
          rw [List.countP_eq_length_filter]
          have hnd_f : (int2.filter (fun x => decide (x = b0))).Nodup := hnd_int2.filter _
          by_cases hm : (int2.filter (fun x => decide (x = b0))) = []
          · simp [hm]
          · cases hf : int2.filter (fun x => decide (x = b0)) with
            | nil => simp
            | cons x xs =>
              cases xs with
              | nil => simp
              | cons y ys =>
                rw [hf] at hnd_f
                have hx : x = b0 := by
                  have := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).2
                  simpa using this
                have hy : y = b0 := by
                  have := (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem x List.mem_cons_self)).2
                  simpa using this
                exact False.elim ((List.nodup_cons.mp hnd_f).1 (by rw [hx, hy]; exact List.mem_cons_self))
        omega
    simp [ring, List.countP_cons, List.countP_append, hc_t1, hdW, hdV]
    exact hc_t2
  · -- 1 <= countP (dist = 1)
    obtain ⟨u, hu_mem, hu_notbad⟩ := hex_good
    have hpos : 0 < ring.countP (fun e => decide (dist6 e.2.1 e.2.2 = 1)) := by
      rw [List.countP_pos_iff]
      rcases List.mem_append.mp hu_mem with hu1 | hu2
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu1
        have hg := ht1_get idx hidx
        refine ⟨t1[idx]'(by omega), ?_, ?_⟩
        · simp [ring, List.getElem_mem]
        · simp only [decide_eq_true_eq]
          exact hg.2.2.2.mpr (hd1_1 idx (by simp; omega))
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu2
        have hg := ht2_get idx hidx
        refine ⟨(t1BuildIntTriples outTo outInPort true W V int2)[idx]'(by omega), ?_, ?_⟩
        · simp [ring, t2, List.mem_reverse, List.getElem_mem]
        · simp only [decide_eq_true_eq]
          have hu_eq : (W :: int2 ++ [V])[idx + 1]'(by simp; omega) = u := by
            simp [List.cons_append, List.getElem_append_left hidx, hget]
          rcases hd1_2 idx (by simp; omega) with hbad | hd1
          · rw [hu_eq] at hbad; exact absurd hbad hu_notbad
          · exact hg.2.2.2.mpr hd1
    omega


private lemma case_t1_tree_contradiction {HexSet : Type} [Fintype HexSet] [DecidableEq HexSet]
    (X : HexSet) (outTo : HexSet → Fin 3 → HexSet) (outInPort : HexSet → Fin 3 → Fin 3)
    (hout_ne : ∀ H p, outTo H p ≠ H)
    (hout_inj : ∀ H p1 p2, outTo H p1 = outTo H p2 → p1 = p2)
    (hout_no_two_cycle : ∀ H1 p1 p2, outTo (outTo H1 p1) p2 ≠ H1)
    (kill : ∀ (W V : HexSet) (int1 int2 : List HexSet) (bad : Option HexSet),
      (W :: V :: (int1 ++ int2)).Nodup →
      (W :: int1 ++ [V]).IsChain (t1DirEdge outTo) →
      (W :: int2 ++ [V]).IsChain (t1DirEdge outTo) →
      (∀ idx (h : idx + 2 < (W :: int1 ++ [V]).length),
        t1IsD1Turn outTo outInPort ((W :: int1 ++ [V])[idx]) ((W :: int1 ++ [V])[idx + 1]) ((W :: int1 ++ [V])[idx + 2])) →
      (∀ idx (h : idx + 2 < (W :: int2 ++ [V]).length),
        ((W :: int2 ++ [V])[idx + 1] : HexSet) ∈ bad.toList ∨
        t1IsD1Turn outTo outInPort ((W :: int2 ++ [V])[idx]) ((W :: int2 ++ [V])[idx + 1]) ((W :: int2 ++ [V])[idx + 2])) →
      (∃ u ∈ int1 ++ int2, u ∉ bad.toList) → False) :
    False := by
  let DirEdge := t1DirEdge outTo
  let edgePort := t1EdgePort outTo
  let isD1Turn := t1IsD1Turn outTo outInPort
  have hedgePort_eq : ∀ {u v : HexSet} {p : Fin 3}, outTo u p = v → edgePort u v = p :=
    fun hp => t1EdgePort_eq hout_inj hp
  obtain ⟨T, hTmax⟩ := exists_maximal_d1Tree outTo outInPort X
  -- Every vertex u in T.nodes has >= 2 allowed out-ports
  have hall_two_outs : ∀ u ∈ T.nodes, ∃ p1 p2 : Fin 3, p1 ≠ p2 ∧ T.allowedOut u p1 ∧ T.allowedOut u p2 := by
    intro u _
    by_cases huX : u = X
    · exact ⟨0, 1, by decide, Or.inl huX, Or.inl huX⟩
    · exact ⟨T.inP u, T.inP u + 1, fin3_ne_succ (T.inP u),
        Or.inr (portIn_d1_a (T.inP u)), Or.inr (portIn_d1_b (T.inP u))⟩
  -- Helper: along any tree path P = a :: mid (from D1Tree.exists_treePath), every step is a DirEdge
  -- and every internal vertex has isD1Turn!
  have htree_chain_d1 : ∀ {a b : HexSet} (hb : b ∈ T.nodes) (ha : a ∈ T.rootPath b)
      (mid : List HexSet)
      (hch : (a :: mid).IsChain (fun x y => y ∈ T.nodes ∧ y ≠ X ∧ T.par y = x)),
      (a :: mid).IsChain DirEdge ∧
      ∀ idx (h : idx + 2 < (a :: mid).length),
        isD1Turn ((a :: mid)[idx]) ((a :: mid)[idx + 1]) ((a :: mid)[idx + 2]) := by
    intro a b hb ha mid hch
    refine ⟨hch.imp (fun x y ⟨hy, hyX, hpar⟩ => ⟨T.parP y, by rw [← hpar]; exact (T.hpar_edge y hy hyX).1⟩), ?_⟩
    intro idx hidx
    have h1 := (List.isChain_iff_getElem.mp hch) idx (by omega)
    have h2 := (List.isChain_iff_getElem.mp hch) (idx + 1) (by omega)
    obtain ⟨hy1, hy1X, hpar1⟩ := h1
    obtain ⟨hy2, hy2X, hpar2⟩ := h2
    have hp1 : t1EdgePort outTo ((a :: mid)[idx]) ((a :: mid)[idx + 1]) = T.parP ((a :: mid)[idx + 1]) :=
      hedgePort_eq (by rw [← hpar1]; exact (T.hpar_edge _ hy1 hy1X).1)
    have hp2 : t1EdgePort outTo ((a :: mid)[idx + 1]) ((a :: mid)[idx + 2]) = T.parP ((a :: mid)[idx + 2]) :=
      hedgePort_eq (by rw [← hpar2]; exact (T.hpar_edge _ hy2 hy2X).1)
    have hin1 : outInPort ((a :: mid)[idx]) (t1EdgePort outTo ((a :: mid)[idx]) ((a :: mid)[idx + 1])) =
        T.inP ((a :: mid)[idx + 1]) := by
      rw [hp1, ← hpar1]; exact (T.hpar_edge _ hy1 hy1X).2.1
    simp only [isD1Turn, t1IsD1Turn, hin1, hp2]
    have hd := (T.hpar_edge _ hy2 hy2X).2.2 (by rwa [hpar2])
    rwa [hpar2] at hd
  -- Also: if u in T.nodes \ {X} has allowed out-port p to v, then isD1Turn (T.par u) u v holds!
  have hallow_d1Turn : ∀ {u : HexSet} (hu : u ∈ T.nodes) (huX : u ≠ X) (p : Fin 3)
      (hallow : T.allowedOut u p),
      isD1Turn (T.par u) u (outTo u p) := by
    intro u hu huX p hallow
    have hp1 : t1EdgePort outTo (T.par u) u = T.parP u := hedgePort_eq (T.hpar_edge u hu huX).1
    have hp2 : t1EdgePort outTo u (outTo u p) = p := hedgePort_eq rfl
    simp only [isD1Turn, t1IsD1Turn, hp1, hp2, (T.hpar_edge u hu huX).2.1]
    exact hallow.resolve_left huX
  -- Helper: dropLast of (a :: mid) when getLast = b
  have split_tree_path : ∀ {a b : HexSet}, b ∈ T.nodes → a ∈ T.rootPath b → a ≠ b →
      ∃ inner : List HexSet,
        (a :: inner ++ [b]).length = T.depth b - T.depth a + 1 ∧
        (a :: inner ++ [b]).Nodup ∧
        (∀ v ∈ inner, v ∈ T.nodes ∧ T.depth a < T.depth v ∧ T.depth v < T.depth b) ∧
        (a :: inner ++ [b]).IsChain (fun x y => y ∈ T.nodes ∧ y ≠ X ∧ T.par y = x) ∧
        (∀ v ∈ a :: inner ++ [b], v ∈ T.rootPath b) := by
    intro a b hb ha hab
    obtain ⟨mid, hlast, hlen, hnd, hmem, hgt, hch, hsub⟩ := T.exists_treePath hb ha
    cases mid with
    | nil =>
      have : a = b := hlast (List.cons_ne_nil a [])
      exact absurd this hab
    | cons m ms =>
      have hne_m : m :: ms ≠ [] := List.cons_ne_nil m ms
      have hlast_m : (m :: ms).getLast hne_m = b := by
        have := hlast (List.cons_ne_nil a (m :: ms))
        rwa [List.getLast_cons hne_m] at this
      let inner := (m :: ms).dropLast
      have heq_p : a :: inner ++ [b] = a :: (m :: ms) := by
        rw [List.cons_append, ← hlast_m, List.dropLast_append_getLast hne_m]
      refine ⟨inner, by rw [heq_p]; exact hlen, by rw [heq_p]; exact hnd, ?_, by rw [heq_p]; exact hch,
        by intro v hv; rw [heq_p] at hv; exact hsub v hv⟩
      intro v hv
      have hvm : v ∈ m :: ms := List.dropLast_subset _ hv
      have hv_all := hmem v (List.mem_cons_of_mem a hvm)
      have hv_gt := hgt v hvm
      have hv_neb : v ≠ b := by
        intro heq; subst heq
        have hnd_m : (inner ++ [v]).Nodup := by
          rw [← hlast_m, List.dropLast_append_getLast hne_m]
          exact (List.nodup_cons.mp hnd).2
        exact (List.nodup_append.mp hnd_m).2.2 v hv v List.mem_cons_self rfl
      have hv_lt : T.depth v < T.depth b := by
        by_contra hge
        have hdeq : T.depth v = T.depth b := by omega
        -- In a rootPath, every vertex has distinct depth! Wait: b is the unique vertex of depth T.depth b in rootPath b!
        have hvm_rp : v ∈ T.rootPath b := hsub v (List.mem_cons_of_mem a hvm)
        have hbp : T.rootPath b = T.ancPath (T.depth (T.par b)) (T.par b) ++ [b] := by
          have hbX : b ≠ X := fun h => by rw [h, T.hdepthX] at hv_all; omega
          have hdp : T.depth b = T.depth (T.par b) + 1 := T.hdepth_par b hb hbX
          simp only [D1Tree.rootPath, hdp, D1Tree.ancPath]
        rw [hbp, List.mem_append, List.mem_singleton] at hvm_rp
        rcases hvm_rp with h1 | h2
        · have hbX : b ≠ X := fun h => by rw [h, T.hdepthX] at hv_all; omega
          have hpm := T.hpar_mem b hb hbX
          have hdp := T.hdepth_par b hb hbX
          have := ((T.ancPath_props (T.depth (T.par b)) (T.par b) hpm rfl).2.2.2.1 v h1).2
          omega
        · exact hv_neb h2
      exact ⟨hv_all.1, hv_gt, hv_lt⟩
  -- Helper: two ancestors of the same node u are comparable by depth!
  have anc_comparable : ∀ {u a b : HexSet}, u ∈ T.nodes → a ∈ T.rootPath u → b ∈ T.rootPath u →
      (T.depth a ≤ T.depth b → a ∈ T.rootPath b) ∧ (T.depth a = T.depth b → a = b) := by
    intro u a b hu ha hb
    have hrec : ∀ n u, u ∈ T.nodes → T.depth u = n → a ∈ T.ancPath n u → b ∈ T.ancPath n u →
        (T.depth a ≤ T.depth b → a ∈ T.rootPath b) ∧ (T.depth a = T.depth b → a = b) := by
      intro n
      induction n with
      | zero =>
        intro u _ hd0 ha0 hb0
        simp only [D1Tree.ancPath, List.mem_singleton] at ha0 hb0
        subst ha0; subst hb0
        exact ⟨fun _ => by simp [D1Tree.rootPath, hd0, D1Tree.ancPath], fun _ => rfl⟩
      | succ m ih =>
        intro u hu hdm ham hbm
        have huX : u ≠ X := fun h => by rw [h, T.hdepthX] at hdm; omega
        have hpu_m : T.par u ∈ T.nodes := T.hpar_mem u hu huX
        have hpu_d : T.depth (T.par u) = m := by have := T.hdepth_par u hu huX; omega
        simp only [D1Tree.ancPath, List.mem_append, List.mem_singleton] at ham hbm
        rcases ham with ha1 | ha_eq <;> rcases hbm with hb1 | hb_eq
        · exact ih (T.par u) hpu_m hpu_d ha1 hb1
        · subst hb_eq
          have had := ((T.ancPath_props m (T.par b) hpu_m hpu_d).2.2.2.1 a ha1).2
          refine ⟨fun _ => ?_, fun h => by omega⟩
          simp only [D1Tree.rootPath, hdm, D1Tree.ancPath, List.mem_append]
          exact Or.inl ha1
        · subst ha_eq
          have hbd := ((T.ancPath_props m (T.par a) hpu_m hpu_d).2.2.2.1 b hb1).2
          exact ⟨fun h => by omega, fun h => by omega⟩
        · subst ha_eq; subst hb_eq
          exact ⟨fun _ => by simp [D1Tree.rootPath, hdm, D1Tree.ancPath], fun _ => rfl⟩
    exact hrec (T.depth u) u hu rfl ha hb
  -- Helpers for building DirEdge + isD1Turn paths from tree paths
  have prepend_edge_chain_d1 : ∀ {x a b : HexSet} (inner : List HexSet),
      DirEdge x a →
      (a :: inner ++ [b]).IsChain (fun u v => v ∈ T.nodes ∧ v ≠ X ∧ T.par v = u) →
      a ∈ T.rootPath b → b ∈ T.nodes →
      (x :: (a :: inner) ++ [b]).IsChain DirEdge ∧
      ∀ idx (h : idx + 2 < (x :: (a :: inner) ++ [b]).length),
        ((x :: (a :: inner) ++ [b])[idx + 1] : HexSet) ∈ (some a : Option HexSet).toList ∨
        isD1Turn ((x :: (a :: inner) ++ [b])[idx]) ((x :: (a :: inner) ++ [b])[idx + 1])
          ((x :: (a :: inner) ++ [b])[idx + 2]) := by
    intro x a b inner hxa hch ha hb
    obtain ⟨hdir, hd1⟩ := htree_chain_d1 hb ha (inner ++ [b]) (by simpa [List.cons_append] using hch)
    refine ⟨?_, ?_⟩
    · rw [show x :: (a :: inner) ++ [b] = x :: (a :: (inner ++ [b])) from by simp [List.cons_append]]
      exact List.isChain_cons_cons.mpr ⟨hxa, hdir⟩
    · intro idx hidx
      cases idx with
      | zero => exact Or.inl (by simp)
      | succ m =>
        right
        have hm : m + 2 < (a :: (inner ++ [b])).length := by simp at hidx ⊢; omega
        simpa [List.cons_append] using hd1 m hm

  have prepend_two_edges_chain_d1 : ∀ {x y a b : HexSet} (inner : List HexSet),
      DirEdge x y → DirEdge y a → isD1Turn x y a →
      (a :: inner ++ [b]).IsChain (fun u v => v ∈ T.nodes ∧ v ≠ X ∧ T.par v = u) →
      a ∈ T.rootPath b → b ∈ T.nodes →
      (x :: (y :: a :: inner) ++ [b]).IsChain DirEdge ∧
      ∀ idx (h : idx + 2 < (x :: (y :: a :: inner) ++ [b]).length),
        ((x :: (y :: a :: inner) ++ [b])[idx + 1] : HexSet) ∈ (some a : Option HexSet).toList ∨
        isD1Turn ((x :: (y :: a :: inner) ++ [b])[idx]) ((x :: (y :: a :: inner) ++ [b])[idx + 1])
          ((x :: (y :: a :: inner) ++ [b])[idx + 2]) := by
    intro x y a b inner hxy hya hd1_xya hch ha hb
    obtain ⟨hdir, hd1⟩ := htree_chain_d1 hb ha (inner ++ [b]) (by simpa [List.cons_append] using hch)
    refine ⟨?_, ?_⟩
    · rw [show x :: (y :: a :: inner) ++ [b] = x :: y :: (a :: (inner ++ [b])) from by simp [List.cons_append]]
      exact List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hya, hdir⟩⟩
    · intro idx hidx
      cases idx with
      | zero => exact Or.inr (by simpa [List.cons_append] using hd1_xya)
      | succ m =>
        cases m with
        | zero => exact Or.inl (by simp)
        | succ r =>
          right
          have hr : r + 2 < (a :: (inner ++ [b])).length := by simp at hidx ⊢; omega
          simpa [List.cons_append] using hd1 r hr

  have append_allow_chain_d1 : ∀ {a b : HexSet} (inner : List HexSet) (p : Fin 3),
      b ∈ T.nodes → a ∈ T.rootPath b → a ≠ b → T.allowedOut b p →
      (a :: inner ++ [b]).IsChain (fun u v => v ∈ T.nodes ∧ v ≠ X ∧ T.par v = u) →
      (a :: (inner ++ [b]) ++ [outTo b p]).IsChain DirEdge ∧
      ∀ idx (h : idx + 2 < (a :: (inner ++ [b]) ++ [outTo b p]).length),
        isD1Turn ((a :: (inner ++ [b]) ++ [outTo b p])[idx])
          ((a :: (inner ++ [b]) ++ [outTo b p])[idx + 1])
          ((a :: (inner ++ [b]) ++ [outTo b p])[idx + 2]) := by
    intro a b inner p hb ha hab hallow hch
    have heq_list : a :: (inner ++ [b]) ++ [outTo b p] = (a :: inner ++ [b]) ++ [outTo b p] := by
      simp [List.cons_append, List.append_assoc]
    obtain ⟨hdir, hd1⟩ := htree_chain_d1 hb ha (inner ++ [b]) (by simpa [List.cons_append] using hch)
    have hdir' : (a :: inner ++ [b]).IsChain DirEdge := by simpa [List.cons_append] using hdir
    have hne_p : a :: inner ++ [b] ≠ [] := List.cons_ne_nil _ _
    have hlast_p : (a :: inner ++ [b]).getLast hne_p = b := by simp [List.cons_append]
    refine ⟨?_, ?_⟩
    · rw [heq_list, List.isChain_append]
      refine ⟨hdir', List.isChain_singleton _, fun x hx y hy => ?_⟩
      have hx' : x = b := by
        have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hne_p))
        rw [this, hlast_p]
      have hy' : y = outTo b p := Option.some.inj (by simpa using hy.symm)
      rw [hx', hy']
      exact ⟨p, rfl⟩
    · intro idx hidx
      have hget_eq : ∀ (k : ℕ) (hk : k < (a :: (inner ++ [b]) ++ [outTo b p]).length),
          (a :: (inner ++ [b]) ++ [outTo b p])[k] = ((a :: inner ++ [b]) ++ [outTo b p])[k]'(heq_list ▸ hk) := by
        intro k hk; simp [heq_list]
      rw [hget_eq idx (by omega), hget_eq (idx + 1) (by omega), hget_eq (idx + 2) hidx]
      have hidx' : idx + 2 < ((a :: inner ++ [b]) ++ [outTo b p]).length := heq_list ▸ hidx
      have hlen_p : (a :: inner ++ [b]).length = inner.length + 2 := by simp
      by_cases hlt : idx + 2 < (a :: inner ++ [b]).length
      · have h0 : ((a :: inner ++ [b]) ++ [outTo b p])[idx]'(by omega) = (a :: inner ++ [b])[idx]'(by omega) :=
          List.getElem_append_left (by omega)
        have h1 : ((a :: inner ++ [b]) ++ [outTo b p])[idx + 1]'(by omega) = (a :: inner ++ [b])[idx + 1]'(by omega) :=
          List.getElem_append_left (by omega)
        have h2 : ((a :: inner ++ [b]) ++ [outTo b p])[idx + 2]'(by omega) = (a :: inner ++ [b])[idx + 2]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [h0, h1, h2]
        have hd1' := hd1 idx (by simpa [List.cons_append] using hlt)
        have hidx2 : idx + 2 = (idx + 1) + 1 := rfl
        simp only [List.cons_append, hidx2, List.getElem_cons_succ] at hd1' ⊢
        exact hd1'
      · have hidx_eq : idx = inner.length := by simp at hidx' hlt; omega
        have hstep := (List.isChain_iff_getElem.mp hch) inner.length (by simp)
        have hb_get : (a :: inner ++ [b])[inner.length + 1]'(by simp) = b := by
          simp [List.cons_append]
        rw [hb_get] at hstep
        obtain ⟨_, hbX, hpar_eq⟩ := hstep
        have h0 : ((a :: inner ++ [b]) ++ [outTo b p])[idx]'(by omega) = T.par b := by
          rw [List.getElem_append_left (by omega)]
          simpa [hidx_eq] using hpar_eq.symm
        have h1 : ((a :: inner ++ [b]) ++ [outTo b p])[idx + 1]'(by omega) = b := by
          rw [List.getElem_append_left (by omega)]
          simp [hidx_eq, List.cons_append]
        have h2 : ((a :: inner ++ [b]) ++ [outTo b p])[idx + 2]'(by omega) = outTo b p := by
          rw [List.getElem_append_right (by omega)]
          simp [hidx_eq]
        rw [h0, h1, h2]
        exact hallow_d1Turn hb hbX p hallow

  -- Helper: X is in every node's rootPath
  have hX_in_rootPath : ∀ {u : HexSet}, u ∈ T.nodes → X ∈ T.rootPath u := by
    intro u hu
    have hprops := T.ancPath_props (T.depth u) u hu rfl
    have hne : T.rootPath u ≠ [] := List.ne_nil_of_length_pos (by simp only [D1Tree.rootPath, hprops.1]; omega)
    have hhd : (T.rootPath u).head hne = X := hprops.2.1 hne
    have hmem : (T.rootPath u).head hne ∈ T.rootPath u := List.head_mem hne
    rwa [hhd] at hmem
  have hself_in_rootPath : ∀ {u : HexSet}, u ∈ T.nodes → u ∈ T.rootPath u := by
    intro u hu
    have hprops := T.ancPath_props (T.depth u) u hu rfl
    have hne : T.rootPath u ≠ [] := List.ne_nil_of_length_pos (by simp only [D1Tree.rootPath, hprops.1]; omega)
    have hlast : (T.rootPath u).getLast hne = u := hprops.2.2.1 hne
    have hmem : (T.rootPath u).getLast hne ∈ T.rootPath u := List.getLast_mem hne
    rwa [hlast] at hmem

  let children (w : HexSet) : Finset HexSet := T.nodes.filter (fun c => c ≠ X ∧ T.par c = w)

  -- Step 5A: Every allowed out-edge u -> v is either a tree-child edge or a back-edge (v ∈ T.rootPath u)!
  have non_tree_is_anc : ∀ {u : HexSet}, u ∈ T.nodes → ∀ (p : Fin 3), T.allowedOut u p →
      outTo u p ∈ children u ∨ outTo u p ∈ T.rootPath u := by
    intro u hu p hallow
    let v := outTo u p
    have hv : v ∈ T.nodes := hTmax u hu p hallow
    have huv : u ≠ v := (hout_ne u p).symm
    by_cases hv_ch : v ∈ children u
    · exact Or.inl hv_ch
    · right
      by_contra hv_not_anc
      have hvX : v ≠ X := fun h => hv_not_anc (h ▸ hX_in_rootPath hu)
      have hpar_ne : T.par v ≠ u := fun h => hv_ch (Finset.mem_filter.mpr ⟨hv, hvX, h⟩)
      by_cases hu_anc_v : u ∈ T.rootPath v
      · -- Case 5A.1: Forward edge u -> v!
        obtain ⟨inner, _, hnd, _, hch, _⟩ := split_tree_path hv hu_anc_v huv
        have hinner_ne : inner ≠ [] := by
          intro hnil; rw [hnil] at hch
          have := (List.isChain_cons_cons.mp hch).1
          exact hpar_ne this.2.2
        obtain ⟨hdir, hd1⟩ := htree_chain_d1 hv hu_anc_v (inner ++ [v]) (by simpa [List.cons_append] using hch)
        have hnd2 : (u :: v :: ([] ++ inner)).Nodup := by
          have hperm : List.Perm (u :: v :: inner) (u :: inner ++ [v]) := by
            refine List.Perm.cons u ?_
            exact (List.perm_append_singleton v inner).symm
          exact hperm.nodup_iff.mpr hnd
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil inner hinner_ne
        exact kill u v [] inner none hnd2
          (by simp; exact ⟨p, rfl⟩)
          (by simpa [List.cons_append] using hdir)
          (fun idx h => by simp at h)
          (fun idx h => Or.inr (by
            have h1 := hd1 idx (by simpa [List.cons_append] using h)
            have hidx2 : idx + 2 = (idx + 1) + 1 := rfl
            simp only [List.cons_append, hidx2, List.getElem_cons_succ] at h1 ⊢
            exact h1))
          ⟨x, by simpa using hx, by simp⟩
      · -- Case 5A.2: Cross edge u -> v via LCA W!
        let common : Finset HexSet := T.nodes.filter (fun w => w ∈ T.rootPath u ∧ w ∈ T.rootPath v)
        have hX_comm : X ∈ common := Finset.mem_filter.mpr ⟨T.hX, hX_in_rootPath hu, hX_in_rootPath hv⟩
        obtain ⟨W, hW_comm, hW_max⟩ := Finset.exists_max_image common T.depth ⟨X, hX_comm⟩
        have hW_mem : W ∈ T.nodes := (Finset.mem_filter.mp hW_comm).1
        have hW_u : W ∈ T.rootPath u := (Finset.mem_filter.mp hW_comm).2.1
        have hW_v : W ∈ T.rootPath v := (Finset.mem_filter.mp hW_comm).2.2
        have hWu : W ≠ u := fun h => hu_anc_v (h ▸ hW_v)
        have hWv : W ≠ v := fun h => hv_not_anc (by show v ∈ T.rootPath u; rw [← h]; exact hW_u)
        obtain ⟨innerU, _, hndU, hmemU, hchU, hsubU⟩ := split_tree_path hu hW_u hWu
        obtain ⟨innerV, _, hndV, hmemV, hchV, hsubV⟩ := split_tree_path hv hW_v hWv
        obtain ⟨hdirV, hd1V⟩ := htree_chain_d1 hv hW_v (innerV ++ [v]) (by simpa [List.cons_append] using hchV)
        obtain ⟨hdirU, hd1U⟩ := append_allow_chain_d1 innerU p hu hW_u hWu hallow hchU
        -- Nodup of W :: v :: (innerV ++ (innerU ++ [u]))
        have hnd_all : (W :: v :: (innerV ++ (innerU ++ [u]))).Nodup := by
          have hnd_iV : innerV.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hndV).2).1
          have hnd_iUu : (innerU ++ [u]).Nodup := (List.nodup_cons.mp hndU).2
          have hmem_iUu_prop : ∀ y ∈ innerU ++ [u], y ∈ T.nodes ∧ T.depth W < T.depth y ∧ y ∈ T.rootPath u := by
            intro y hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy1 | hy_eq
            · exact ⟨(hmemU y hy1).1, (hmemU y hy1).2.1,
                hsubU y (List.mem_cons_of_mem W (List.mem_append_left [u] hy1))⟩
            · subst y
              have hdu : T.depth W < T.depth u := by
                have := (T.ancPath_props (T.depth u) u hu rfl).2.2.2.1 W hW_u
                have hne_d : T.depth W ≠ T.depth u := fun hd =>
                  hWu ((anc_comparable hu hW_u (hself_in_rootPath hu)).2 hd)
                omega
              exact ⟨hu, hdu, hself_in_rootPath hu⟩
          have hdisj_UV : ∀ x ∈ innerV, ∀ y ∈ innerU ++ [u], x ≠ y := by
            intro x hx y hy hxy; subst hxy
            have hx_comm : x ∈ common := Finset.mem_filter.mpr
              ⟨(hmemV x hx).1, (hmem_iUu_prop x hy).2.2,
                hsubV x (List.mem_cons_of_mem W (List.mem_append_left [v] hx))⟩
            have hle := hW_max x hx_comm
            have hlt := (hmemV x hx).2.1
            omega
          have hnd_app : (innerV ++ (innerU ++ [u])).Nodup :=
            List.nodup_append.mpr ⟨hnd_iV, hnd_iUu, hdisj_UV⟩
          have hv_not_app : v ∉ innerV ++ (innerU ++ [u]) := by
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · have := (hmemV v h1).2.2; omega
            · exact hv_not_anc (hmem_iUu_prop v h2).2.2
          have hW_not : W ∉ v :: (innerV ++ (innerU ++ [u])) := by
            intro hm
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hWv h1
            · rcases List.mem_append.mp h2 with h2a | h2b
              · have := (hmemV W h2a).2.1; omega
              · have := (hmem_iUu_prop W h2b).2.1; omega
          exact List.nodup_cons.mpr ⟨hW_not, List.nodup_cons.mpr ⟨hv_not_app, hnd_app⟩⟩
        exact kill W v innerV (innerU ++ [u]) none hnd_all
          (by simpa [List.cons_append] using hdirV)
          hdirU
          (fun idx h => by
            have h1 := hd1V idx (by simpa [List.cons_append] using h)
            have hidx2 : idx + 2 = (idx + 1) + 1 := rfl
            simp only [List.cons_append, hidx2, List.getElem_cons_succ] at h1 ⊢
            exact h1)
          (fun idx h => Or.inr (hd1U idx h))
          ⟨u, by simp, by simp⟩

  -- Step 5B: Root X has >= 2 children, and every leaf L has two back-edges to consecutive ancestors A1 = T.par B1!
  have hX_children : 2 ≤ (children X).card := by
    obtain ⟨p1, p2, hp12, ha1, ha2⟩ := hall_two_outs X T.hX
    have hne12 : outTo X p1 ≠ outTo X p2 := fun h => hp12 (hout_inj X p1 p2 h)
    have hmem_ch : ∀ p, T.allowedOut X p → outTo X p ∈ children X := by
      intro p ha
      rcases non_tree_is_anc T.hX p ha with hch | hanc
      · exact hch
      · simp only [D1Tree.rootPath, T.hdepthX, D1Tree.ancPath, List.mem_singleton] at hanc
        exact absurd hanc (hout_ne X p)
    have hsub : ({outTo X p1, outTo X p2} : Finset HexSet) ⊆ children X := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem_ch p1 ha1
      · exact hmem_ch p2 ha2
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hne12] at hcard

  have hleaf_backs : ∀ L ∈ T.nodes, children L = ∅ →
      ∃ (pA pB : Fin 3) (A1 B1 : HexSet),
        L ≠ X ∧
        T.allowedOut L pA ∧ outTo L pA = A1 ∧
        T.allowedOut L pB ∧ outTo L pB = B1 ∧
        A1 ∈ T.rootPath (T.par L) ∧ B1 ∈ T.rootPath (T.par L) ∧
        B1 ≠ T.par L ∧ B1 ≠ X ∧ T.par B1 = A1 ∧ T.depth A1 < T.depth B1 ∧ T.depth B1 < T.depth (T.par L) := by
    intro L hL hL_leaf
    have hLX : L ≠ X := fun h => by subst h; rw [hL_leaf] at hX_children; simp at hX_children
    have hpar_mem : T.par L ∈ T.nodes := T.hpar_mem L hL hLX
    have hpar_d : T.depth L = T.depth (T.par L) + 1 := T.hdepth_par L hL hLX
    obtain ⟨p1, p2, hp12, ha1, ha2⟩ := hall_two_outs L hL
    have hback : ∀ p, T.allowedOut L p →
        outTo L p ∈ T.rootPath (T.par L) ∧ outTo L p ≠ T.par L ∧ T.depth (outTo L p) < T.depth (T.par L) := by
      intro p ha
      have hanc : outTo L p ∈ T.rootPath L := by
        rcases non_tree_is_anc hL p ha with hch | hanc
        · rw [hL_leaf] at hch; simp at hch
        · exact hanc
      have hne_par : outTo L p ≠ T.par L := by
        intro heq
        have hpe := (T.hpar_edge L hL hLX).1
        exact hout_no_two_cycle (T.par L) (T.parP L) p (by rw [hpe]; exact heq)
      have hrp : T.rootPath L = T.rootPath (T.par L) ++ [L] := by
        simp only [D1Tree.rootPath, hpar_d, D1Tree.ancPath]
      rw [hrp, List.mem_append, List.mem_singleton] at hanc
      have hanc_par : outTo L p ∈ T.rootPath (T.par L) := hanc.resolve_right (hout_ne L p)
      have hle := ((T.ancPath_props (T.depth (T.par L)) (T.par L) hpar_mem rfl).2.2.2.1 _ hanc_par).2
      have hne_d : T.depth (outTo L p) ≠ T.depth (T.par L) := fun hd =>
        hne_par ((anc_comparable hpar_mem hanc_par (hself_in_rootPath hpar_mem)).2 hd)
      exact ⟨hanc_par, hne_par, by omega⟩
    obtain ⟨h1_rp, h1_nep, h1_lt⟩ := hback p1 ha1
    obtain ⟨h2_rp, h2_nep, h2_lt⟩ := hback p2 ha2
    have hne12 : outTo L p1 ≠ outTo L p2 := fun h => hp12 (hout_inj L p1 p2 h)
    have hd_ne : T.depth (outTo L p1) ≠ T.depth (outTo L p2) := fun hd =>
      hne12 ((anc_comparable hpar_mem h1_rp h2_rp).2 hd)
    -- Order (pA, A1) and (pB, B1) so depth A1 < depth B1
    have hex_ord : ∃ (pA pB : Fin 3) (A1 B1 : HexSet),
        T.allowedOut L pA ∧ outTo L pA = A1 ∧
        T.allowedOut L pB ∧ outTo L pB = B1 ∧
        A1 ∈ T.rootPath (T.par L) ∧ B1 ∈ T.rootPath (T.par L) ∧
        B1 ≠ T.par L ∧ T.depth A1 < T.depth B1 ∧ T.depth B1 < T.depth (T.par L) := by
      by_cases hlt : T.depth (outTo L p1) < T.depth (outTo L p2)
      · exact ⟨p1, p2, outTo L p1, outTo L p2, ha1, rfl, ha2, rfl, h1_rp, h2_rp, h2_nep, hlt, h2_lt⟩
      · exact ⟨p2, p1, outTo L p2, outTo L p1, ha2, rfl, ha1, rfl, h2_rp, h1_rp, h1_nep, by omega, h1_lt⟩
    obtain ⟨pA, pB, A1, B1, haA, hA_eq, haB, hB_eq, hA_rp, hB_rp, hB_nep, hAB_lt, hB_lt⟩ := hex_ord
    have hB1_mem : B1 ∈ T.nodes := ((T.ancPath_props (T.depth (T.par L)) (T.par L) hpar_mem rfl).2.2.2.1 B1 hB_rp).1
    have hA1_ancB1 : A1 ∈ T.rootPath B1 := (anc_comparable hpar_mem hA_rp hB_rp).1 (by omega)
    have hA1_ne_B1 : A1 ≠ B1 := fun h => by rw [h] at hAB_lt; omega
    have hB1_neX : B1 ≠ X := fun h => by rw [h, T.hdepthX] at hAB_lt; omega
    -- Prove T.par B1 = A1!
    have hparB1 : T.par B1 = A1 := by
      by_contra hpar_ne
      obtain ⟨midAB, _, hndAB, hmemAB, hchAB, _⟩ := split_tree_path hB1_mem hA1_ancB1 hA1_ne_B1
      have hmid_ne : midAB ≠ [] := by
        intro hnil; rw [hnil] at hchAB
        exact hpar_ne (List.isChain_cons_cons.mp hchAB).1.2.2
      obtain ⟨hdir2, hd1_2⟩ := prepend_edge_chain_d1 midAB ⟨pA, hA_eq⟩ hchAB hA1_ancB1 hB1_mem
      have hnd_all : (L :: B1 :: ([] ++ (A1 :: midAB))).Nodup := by
        have hnd_tail : (A1 :: midAB).Nodup := (List.nodup_append.mp hndAB).1
        have hB1_not : B1 ∉ A1 :: midAB := by
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | h1
          · exact hA1_ne_B1 rfl
          · have := (hmemAB B1 h1).2.2; omega
        have hL_not : L ∉ B1 :: A1 :: midAB := by
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | h1
          · omega
          · omega
          · have := (hmemAB L h1).2.2; omega
        exact List.nodup_cons.mpr ⟨hL_not, List.nodup_cons.mpr ⟨hB1_not, hnd_tail⟩⟩
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil midAB hmid_ne
      have hu_neA1 : u ≠ A1 := fun h => by have := (hmemAB u hu).2.1; rw [h] at this; omega
      exact kill L B1 [] (A1 :: midAB) (some A1) hnd_all
        (by simp; exact ⟨pB, hB_eq⟩)
        hdir2
        (fun idx h => by simp at h)
        hd1_2
        ⟨u, by simp [hu], by simpa using hu_neA1⟩
    exact ⟨pA, pB, A1, B1, hLX, haA, hA_eq, haB, hB_eq, hA_rp, hB_rp, hB_nep, hB1_neX, hparB1, hAB_lt, hB_lt⟩

  -- Step 5C: Deepest branching vertex W yields a contradiction in every case!
  let Branch : Finset HexSet := T.nodes.filter (fun w => 2 ≤ (children w).card)
  have hX_branch : X ∈ Branch := Finset.mem_filter.mpr ⟨T.hX, hX_children⟩
  obtain ⟨W, hW_branch, hW_max⟩ := Finset.exists_max_image Branch T.depth ⟨X, hX_branch⟩
  have hW_mem : W ∈ T.nodes := (Finset.mem_filter.mp hW_branch).1
  have hW_ch2 : 2 ≤ (children W).card := (Finset.mem_filter.mp hW_branch).2
  have hdeep_le1 : ∀ v ∈ T.nodes, T.depth W < T.depth v → (children v).card ≤ 1 := by
    intro v hv hlt
    by_contra hgt
    have hv_b : v ∈ Branch := Finset.mem_filter.mpr ⟨hv, by omega⟩
    have := hW_max v hv_b
    omega
  -- Helper: from any u in T.nodes with depth W < depth u, descend to a leaf L with depth u <= depth L
  have descend_to_leaf : ∀ u ∈ T.nodes, T.depth W < T.depth u →
      ∃ L ∈ T.nodes, children L = ∅ ∧ T.depth u ≤ T.depth L := by
    have hrec : ∀ k u, u ∈ T.nodes → T.depth W < T.depth u → T.nodes.card - T.depth u ≤ k →
        ∃ L ∈ T.nodes, children L = ∅ ∧ T.depth u ≤ T.depth L := by
      intro k
      induction k with
      | zero =>
        intro u hu _ hle
        -- Every node has depth u < T.nodes.card (rootPath u has length depth u + 1 and Nodup subset of T.nodes)
        have hlen_rp : (T.rootPath u).length = T.depth u + 1 := (T.ancPath_props (T.depth u) u hu rfl).1
        have hnd_rp : (T.rootPath u).Nodup := (T.ancPath_props (T.depth u) u hu rfl).2.2.2.2.1
        have hsub_rp : (T.rootPath u).toFinset ⊆ T.nodes := fun x hx =>
          ((T.ancPath_props (T.depth u) u hu rfl).2.2.2.1 x (List.mem_toFinset.mp hx)).1
        have hcard_rp : T.depth u + 1 ≤ T.nodes.card := by
          rw [← hlen_rp, ← List.toFinset_card_of_nodup hnd_rp]
          exact Finset.card_le_card hsub_rp
        omega
      | succ m ih =>
        intro u hu hgt hle
        by_cases hleaf : children u = ∅
        · exact ⟨u, hu, hleaf, le_rfl⟩
        · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hleaf
          have hc_mem : c ∈ T.nodes := (Finset.mem_filter.mp hc).1
          have hc_neX : c ≠ X := (Finset.mem_filter.mp hc).2.1
          have hc_par : T.par c = u := (Finset.mem_filter.mp hc).2.2
          have hc_d : T.depth c = T.depth u + 1 := by rw [T.hdepth_par c hc_mem hc_neX, hc_par]
          obtain ⟨L, hL_mem, hL_leaf, hL_le⟩ := ih c hc_mem (by omega) (by omega)
          exact ⟨L, hL_mem, hL_leaf, by omega⟩
    intro u hu hgt
    exact hrec T.nodes.card u hu hgt (by omega)

  by_cases hcase1 : ∃ c ∈ children W, (children c).Nonempty
  · -- Case 1: W has a non-leaf child c; descend from a grandchild c' to a leaf L with depth W < depth (T.par L)!
    obtain ⟨c, hc_ch, c', hc'_ch⟩ := hcase1
    have hc_mem : c ∈ T.nodes := (Finset.mem_filter.mp hc_ch).1
    have hc_neX : c ≠ X := (Finset.mem_filter.mp hc_ch).2.1
    have hc_par : T.par c = W := (Finset.mem_filter.mp hc_ch).2.2
    have hc_d : T.depth c = T.depth W + 1 := by rw [T.hdepth_par c hc_mem hc_neX, hc_par]
    have hc'_mem : c' ∈ T.nodes := (Finset.mem_filter.mp hc'_ch).1
    have hc'_neX : c' ≠ X := (Finset.mem_filter.mp hc'_ch).2.1
    have hc'_par : T.par c' = c := (Finset.mem_filter.mp hc'_ch).2.2
    have hc'_d : T.depth c' = T.depth W + 2 := by rw [T.hdepth_par c' hc'_mem hc'_neX, hc'_par, hc_d]
    obtain ⟨L, hL_mem, hL_leaf, hL_ge⟩ := descend_to_leaf c' hc'_mem (by omega)
    obtain ⟨pA, pB, A1, B1, hLX, haA, hA_eq, haB, hB_eq, hA_rp, hB_rp, hB_nep, hB1_neX, hparB1, hAB_lt, hB_lt⟩ :=
      hleaf_backs L hL_mem hL_leaf
    let par := T.par L
    have hpar_d_eq : T.depth par = T.depth (T.par L) := rfl
    have hpar_mem : par ∈ T.nodes := T.hpar_mem L hL_mem hLX
    have hL_d : T.depth L = T.depth par + 1 := T.hdepth_par L hL_mem hLX
    have hpar_gtW : T.depth W < T.depth par := by omega
    have hpar_ch1 : (children par).card ≤ 1 := hdeep_le1 par hpar_mem hpar_gtW
    have hL_in_ch : L ∈ children par := Finset.mem_filter.mpr ⟨hL_mem, hLX, rfl⟩
    -- par has an allowed out-edge to some W2 != L, which must be a back-edge W2 ∈ T.rootPath par!
    obtain ⟨q1, q2, hq12, hqa1, hqa2⟩ := hall_two_outs par hpar_mem
    have hex_W2 : ∃ q : Fin 3, T.allowedOut par q ∧ outTo par q ≠ L := by
      by_cases h1 : outTo par q1 = L
      · exact ⟨q2, hqa2, fun h2 => hq12 (hout_inj par q1 q2 (h1.trans h2.symm))⟩
      · exact ⟨q1, hqa1, h1⟩
    obtain ⟨qW, hqW_allow, hW2_neL⟩ := hex_W2
    let W2 := outTo par qW
    have hW2_rp : W2 ∈ T.rootPath par := by
      rcases non_tree_is_anc hpar_mem qW hqW_allow with hch | hanc
      · have hEq := Finset.card_le_one.mp hpar_ch1 _ hch _ hL_in_ch
        exact absurd hEq hW2_neL
      · exact hanc
    have hW2_nepar : W2 ≠ par := hout_ne par qW
    have hW2_mem : W2 ∈ T.nodes := ((T.ancPath_props (T.depth par) par hpar_mem rfl).2.2.2.1 W2 hW2_rp).1
    have hW2_lt : T.depth W2 < T.depth par := by
      have hle := ((T.ancPath_props (T.depth par) par hpar_mem rfl).2.2.2.1 W2 hW2_rp).2
      have hne_d : T.depth W2 ≠ T.depth par := fun hd =>
        hW2_nepar ((anc_comparable hpar_mem hW2_rp (hself_in_rootPath hpar_mem)).2 hd)
      omega
    have hB1_mem : B1 ∈ T.nodes := ((T.ancPath_props (T.depth par) par hpar_mem rfl).2.2.2.1 B1 hB_rp).1
    have hdir_parL : DirEdge par L := ⟨T.parP L, (T.hpar_edge L hL_mem hLX).1⟩
    have hd1_parLB1 : isD1Turn par L B1 := by
      have := hallow_d1Turn hL_mem hLX pB haB; rwa [hB_eq] at this
    have hd1_parLA1 : isD1Turn par L A1 := by
      have := hallow_d1Turn hL_mem hLX pA haA; rwa [hA_eq] at this
    by_cases h1 : T.depth W2 < T.depth B1
    · -- Subcase 1a: depth W2 < depth B1! Path 1: par -> L -> B1; Path 2: par -> W2 :: midWB ++ [B1]
      have hW2_ancB1 : W2 ∈ T.rootPath B1 := (anc_comparable hpar_mem hW2_rp hB_rp).1 (by omega)
      have hW2_neB1 : W2 ≠ B1 := fun h => by have := congrArg T.depth h; omega
      obtain ⟨midWB, _, hndWB, hmemWB, hchWB, _⟩ := split_tree_path hB1_mem hW2_ancB1 hW2_neB1
      obtain ⟨hdir2, hd1_2⟩ := prepend_edge_chain_d1 midWB ⟨qW, rfl⟩ hchWB hW2_ancB1 hB1_mem
      have hnd_all : (par :: B1 :: ([L] ++ (W2 :: midWB))).Nodup := by
        have hnd_tail : (W2 :: midWB).Nodup := (List.nodup_append.mp hndWB).1
        have hL_not : L ∉ W2 :: midWB := by
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with heq | hx
          · have := congrArg T.depth heq; omega
          · have := (hmemWB L hx).2.2; omega
        have hB1_not : B1 ∉ L :: W2 :: midWB := by
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with heq | heq | hx
          · have := congrArg T.depth heq; omega
          · have := congrArg T.depth heq; omega
          · have := (hmemWB B1 hx).2.2; omega
        have hpar_not : par ∉ B1 :: L :: W2 :: midWB := by
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with heq | heq | heq | hx
          · have := congrArg T.depth heq; omega
          · have := congrArg T.depth heq; omega
          · have := congrArg T.depth heq; omega
          · have := (hmemWB par hx).2.2; omega
        exact List.nodup_cons.mpr ⟨hpar_not, List.nodup_cons.mpr ⟨hB1_not, List.nodup_cons.mpr ⟨hL_not, hnd_tail⟩⟩⟩
      exact kill par B1 [L] (W2 :: midWB) (some W2) hnd_all
        (List.isChain_cons_cons.mpr ⟨hdir_parL, List.isChain_cons_cons.mpr ⟨⟨pB, hB_eq⟩, List.isChain_singleton _⟩⟩)
        hdir2
        (fun idx h => by
          have h0 : idx = 0 := by simp at h; omega
          subst h0; exact hd1_parLB1)
        hd1_2
        ⟨L, by simp, by simp; intro h; have := congrArg T.depth h; omega⟩
    · by_cases h2 : T.depth W2 = T.depth B1
      · -- Subcase 1b: W2 = B1! Path 1: par -> B1; Path 2: par -> L -> A1 -> B1 (bad = some A1)
        have hW2_eq : W2 = B1 := (anc_comparable hpar_mem hW2_rp hB_rp).2 h2
        have hdir_parB1 : DirEdge par B1 := ⟨qW, hW2_eq⟩
        have hdir_A1B1 : DirEdge A1 B1 := ⟨T.parP B1, by rw [← hparB1]; exact (T.hpar_edge B1 hB1_mem hB1_neX).1⟩
        have hnd_all : (par :: B1 :: ([] ++ [L, A1])).Nodup := by
          simp only [List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => by have := congrArg T.depth h; omega, fun h => by have := congrArg T.depth h; omega,
            fun h => by have := congrArg T.depth h; omega⟩,
            ⟨fun h => by have := congrArg T.depth h; omega, fun h => by have := congrArg T.depth h; omega⟩,
            fun h => by have := congrArg T.depth h; omega⟩
        exact kill par B1 [] [L, A1] (some A1) hnd_all
          (List.isChain_cons_cons.mpr ⟨hdir_parB1, List.isChain_singleton _⟩)
          (List.isChain_cons_cons.mpr ⟨hdir_parL, List.isChain_cons_cons.mpr ⟨⟨pA, hA_eq⟩,
            List.isChain_cons_cons.mpr ⟨hdir_A1B1, List.isChain_singleton _⟩⟩⟩)
          (fun idx h => by simp at h)
          (fun idx h => by
            have h01 : idx = 0 ∨ idx = 1 := by simp at h; omega
            rcases h01 with rfl | rfl
            · exact Or.inr hd1_parLA1
            · exact Or.inl (by simp))
          ⟨L, by simp, by simp; intro h; have := congrArg T.depth h; omega⟩
      · -- Subcase 1c: depth B1 < depth W2! Path 1: par -> W2; Path 2: par -> L -> B1 :: midBW ++ [W2] (bad = some B1)
        have hB1_ancW2 : B1 ∈ T.rootPath W2 := (anc_comparable hpar_mem hB_rp hW2_rp).1 (by omega)
        have hB1_neW2 : B1 ≠ W2 := fun h => by have := congrArg T.depth h; omega
        obtain ⟨midBW, _, hndBW, hmemBW, hchBW, _⟩ := split_tree_path hW2_mem hB1_ancW2 hB1_neW2
        obtain ⟨hdir2, hd1_2⟩ := prepend_two_edges_chain_d1 midBW hdir_parL ⟨pB, hB_eq⟩ hd1_parLB1 hchBW hB1_ancW2 hW2_mem
        have hnd_all : (par :: W2 :: ([] ++ (L :: B1 :: midBW))).Nodup := by
          have hnd_tail : (B1 :: midBW).Nodup := (List.nodup_append.mp hndBW).1
          have hL_not : L ∉ B1 :: midBW := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | hx
            · have := congrArg T.depth heq; omega
            · have := (hmemBW L hx).2.2; omega
          have hW2_not : W2 ∉ L :: B1 :: midBW := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | heq | hx
            · have := congrArg T.depth heq; omega
            · exact hB1_neW2 heq.symm
            · have := (hmemBW W2 hx).2.2; omega
          have hpar_not : par ∉ W2 :: L :: B1 :: midBW := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | heq | heq | hx
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · have := (hmemBW par hx).2.2; omega
          exact List.nodup_cons.mpr ⟨hpar_not, List.nodup_cons.mpr ⟨hW2_not, List.nodup_cons.mpr ⟨hL_not, hnd_tail⟩⟩⟩
        exact kill par W2 [] (L :: B1 :: midBW) (some B1) hnd_all
          (List.isChain_cons_cons.mpr ⟨⟨qW, rfl⟩, List.isChain_singleton _⟩)
          hdir2
          (fun idx h => by simp at h)
          hd1_2
          ⟨L, by simp, by simp; intro h; have := congrArg T.depth h; omega⟩
  · -- Case 2: Every child of W is a leaf! Pick two distinct leaf-children L1, L2 of W!
    push Not at hcase1
    obtain ⟨L1, hL1_ch, L2, hL2_ch, hL12⟩ := Finset.one_lt_card.mp (by omega : 1 < (children W).card)
    have hL1_mem : L1 ∈ T.nodes := (Finset.mem_filter.mp hL1_ch).1
    have hL1_neX : L1 ≠ X := (Finset.mem_filter.mp hL1_ch).2.1
    have hL1_par : T.par L1 = W := (Finset.mem_filter.mp hL1_ch).2.2
    have hL2_mem : L2 ∈ T.nodes := (Finset.mem_filter.mp hL2_ch).1
    have hL2_neX : L2 ≠ X := (Finset.mem_filter.mp hL2_ch).2.1
    have hL2_par : T.par L2 = W := (Finset.mem_filter.mp hL2_ch).2.2
    have hL1_leaf : children L1 = ∅ := hcase1 L1 hL1_ch
    have hL2_leaf : children L2 = ∅ := hcase1 L2 hL2_ch
    obtain ⟨_, pB1, _, B1, _, _, _, haB1, hB1_eq, _, hB1_rp, _, _, _, _, hB1_lt⟩ :=
      hleaf_backs L1 hL1_mem hL1_leaf
    obtain ⟨_, pB2, _, B2, _, _, _, haB2, hB2_eq, _, hB2_rp, _, _, _, _, hB2_lt⟩ :=
      hleaf_backs L2 hL2_mem hL2_leaf
    rw [hL1_par] at hB1_rp hB1_lt
    rw [hL2_par] at hB2_rp hB2_lt
    -- Symmetric helper: given two distinct leaf-children La, Lb of W with Ba, Bb ∈ T.rootPath W and depth Ba <= depth Bb
    have two_leaf_kill : ∀ (La Lb : HexSet) (pBa pBb : Fin 3) (Ba Bb : HexSet),
        La ∈ T.nodes → La ≠ X → T.par La = W →
        Lb ∈ T.nodes → Lb ≠ X → T.par Lb = W →
        La ≠ Lb →
        T.allowedOut La pBa → outTo La pBa = Ba → Ba ∈ T.rootPath W → T.depth Ba < T.depth W →
        T.allowedOut Lb pBb → outTo Lb pBb = Bb → Bb ∈ T.rootPath W → T.depth Bb < T.depth W →
        T.depth Ba ≤ T.depth Bb → False := by
      intro La Lb pBa pBb Ba Bb hLa_m hLaX hLa_p hLb_m hLbX hLb_p hLab
        hBa_a hBa_e hBa_rp hBa_lt hBb_a hBb_e hBb_rp hBb_lt hle
      have hLa_d : T.depth La = T.depth W + 1 := by rw [T.hdepth_par La hLa_m hLaX, hLa_p]
      have hLb_d : T.depth Lb = T.depth W + 1 := by rw [T.hdepth_par Lb hLb_m hLbX, hLb_p]
      have hdir_WLa : DirEdge W La := ⟨T.parP La, by rw [← hLa_p]; exact (T.hpar_edge La hLa_m hLaX).1⟩
      have hdir_WLb : DirEdge W Lb := ⟨T.parP Lb, by rw [← hLb_p]; exact (T.hpar_edge Lb hLb_m hLbX).1⟩
      have hd1_a : isD1Turn W La Ba := by
        have := hallow_d1Turn hLa_m hLaX pBa hBa_a; rwa [hLa_p, hBa_e] at this
      have hd1_b : isD1Turn W Lb Bb := by
        have := hallow_d1Turn hLb_m hLbX pBb hBb_a; rwa [hLb_p, hBb_e] at this
      by_cases heq_d : T.depth Ba = T.depth Bb
      · -- Subcase 2a: Ba = Bb! Path 1: W -> La -> Ba; Path 2: W -> Lb -> Ba
        have hBab : Ba = Bb := (anc_comparable hW_mem hBa_rp hBb_rp).2 heq_d
        have hnd_all : (W :: Ba :: ([La] ++ [Lb])).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => by have := congrArg T.depth h; omega, fun h => by have := congrArg T.depth h; omega,
            fun h => by have := congrArg T.depth h; omega⟩,
            ⟨fun h => by have := congrArg T.depth h; omega, fun h => by have := congrArg T.depth h; omega⟩, hLab⟩
        exact kill W Ba [La] [Lb] none hnd_all
          (List.isChain_cons_cons.mpr ⟨hdir_WLa, List.isChain_cons_cons.mpr ⟨⟨pBa, hBa_e⟩, List.isChain_singleton _⟩⟩)
          (List.isChain_cons_cons.mpr ⟨hdir_WLb, List.isChain_cons_cons.mpr ⟨⟨pBb, hBb_e.trans hBab.symm⟩, List.isChain_singleton _⟩⟩)
          (fun idx h => by
            have h0 : idx = 0 := by simp at h; omega
            subst h0; exact hd1_a)
          (fun idx h => Or.inr (by
            have h0 : idx = 0 := by simp at h; omega
            subst h0; rwa [hBab]))
          ⟨La, by simp, by simp⟩
      · -- Subcase 2b: depth Ba < depth Bb! Path 1: W -> Lb -> Bb; Path 2: W -> La -> Ba :: midAB ++ [Bb]
        have hBb_mem : Bb ∈ T.nodes := ((T.ancPath_props (T.depth W) W hW_mem rfl).2.2.2.1 Bb hBb_rp).1
        have hBa_ancBb : Ba ∈ T.rootPath Bb := (anc_comparable hW_mem hBa_rp hBb_rp).1 hle
        have hBa_neBb : Ba ≠ Bb := fun h => heq_d (congrArg T.depth h)
        obtain ⟨midAB, _, hndAB, hmemAB, hchAB, _⟩ := split_tree_path hBb_mem hBa_ancBb hBa_neBb
        obtain ⟨hdir2, hd1_2⟩ := prepend_two_edges_chain_d1 midAB hdir_WLa ⟨pBa, hBa_e⟩ hd1_a hchAB hBa_ancBb hBb_mem
        have hnd_all : (W :: Bb :: ([Lb] ++ (La :: Ba :: midAB))).Nodup := by
          have hnd_tail : (Ba :: midAB).Nodup := (List.nodup_append.mp hndAB).1
          have hLa_not : La ∉ Ba :: midAB := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | hx
            · have := congrArg T.depth heq; omega
            · have := (hmemAB La hx).2.2; omega
          have hLb_not : Lb ∉ La :: Ba :: midAB := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | heq | hx
            · exact hLab heq.symm
            · have := congrArg T.depth heq; omega
            · have := (hmemAB Lb hx).2.2; omega
          have hBb_not : Bb ∉ Lb :: La :: Ba :: midAB := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | heq | heq | hx
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · exact hBa_neBb heq.symm
            · have := (hmemAB Bb hx).2.2; omega
          have hW_not : W ∉ Bb :: Lb :: La :: Ba :: midAB := by
            intro hm; simp only [List.mem_cons] at hm
            rcases hm with heq | heq | heq | heq | hx
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · have := congrArg T.depth heq; omega
            · have := (hmemAB W hx).2.2; omega
          exact List.nodup_cons.mpr ⟨hW_not, List.nodup_cons.mpr ⟨hBb_not,
            List.nodup_cons.mpr ⟨hLb_not, List.nodup_cons.mpr ⟨hLa_not, hnd_tail⟩⟩⟩⟩
        exact kill W Bb [Lb] (La :: Ba :: midAB) (some Ba) hnd_all
          (List.isChain_cons_cons.mpr ⟨hdir_WLb, List.isChain_cons_cons.mpr ⟨⟨pBb, hBb_e⟩, List.isChain_singleton _⟩⟩)
          hdir2
          (fun idx h => by
            have h0 : idx = 0 := by simp at h; omega
            subst h0; exact hd1_b)
          hd1_2
          ⟨Lb, by simp, by simp; intro h; have := congrArg T.depth h; omega⟩
    by_cases hle : T.depth B1 ≤ T.depth B2
    · exact two_leaf_kill L1 L2 pB1 pB2 B1 B2 hL1_mem hL1_neX hL1_par hL2_mem hL2_neX hL2_par
        hL12 haB1 hB1_eq hB1_rp hB1_lt haB2 hB2_eq hB2_rp hB2_lt hle
    · exact two_leaf_kill L2 L1 pB2 pB1 B2 B1 hL2_mem hL2_neX hL2_par hL1_mem hL1_neX hL1_par
        hL12.symm haB2 hB2_eq hB2_rp hB2_lt haB1 hB1_eq hB1_rp hB1_lt (by omega)


private lemma case_t1 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (hnc4 : ¬ cycleGraph 4 ⊑ G)
    (hnc8 : ¬ cycleGraph 8 ⊑ G)
    (hcov : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (hneV : Nonempty V)
    (ht1 : ∀ v : V, (hexPairs G v).card = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
  -- Step 1: Any two 6-cycles sharing a vertex have the same vertex set
  have hex_unique_of_mem : ∀ (c1 c2 : (cycleGraph 6).Copy G) {v : V},
      v ∈ hexVerts c1 → v ∈ hexVerts c2 → hexVerts c1 = hexVerts c2 := by
    intro c1 c2 v hv1 hv2
    have pair_in (c : (cycleGraph 6).Copy G) (hv : v ∈ hexVerts c) :
        ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧
          u ∈ hexVerts c ∧ w ∈ hexVerts c ∧ ({u, w} : Finset V) ∈ hexPairs G v := by
      obtain ⟨i, rfl⟩ := mem_hexVerts_iff.mp hv
      let u := c (i + 5); let w := c (i + 1)
      have huw : u ≠ w := fun h => (fin6_ne_step i).symm (c.injective h)
      have hvu : G.Adj (c i) u := copy6_adj_prev c i
      have hvw : G.Adj (c i) w := copy6_adj_next c i
      have h52_all : ∀ k : Fin 6, k + 5 + 2 = k + 1 := by decide
      have hih : InHex G (c i) u w := ⟨huw, hvu, hvw, copy6Shift c (i + 5), by simp [copy6Shift_apply, u],
        by simp [copy6Shift_apply, fin6_add5_add1],
        by simp [copy6Shift_apply, h52_all i, w]⟩
      refine ⟨u, w, huw, hvu, hvw, mem_hexVerts_iff.mpr ⟨i + 5, rfl⟩,
        mem_hexVerts_iff.mpr ⟨i + 1, rfl⟩, ?_⟩
      simp only [hexPairs, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair huw⟩, u, w, rfl, hih⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨u1, w1, huw1, hvu1, hvw1, hu1m, hw1m, hp1⟩ := pair_in c1 hv1
    obtain ⟨u2, w2, _, _, _, hu2m, hw2m, hp2⟩ := pair_in c2 hv2
    have hpeq : ({u1, w1} : Finset V) = {u2, w2} :=
      Finset.card_le_one.mp (by rw [ht1 v]) _ hp1 _ hp2
    have hu1_in2 : u1 ∈ hexVerts c2 := by
      have : u1 ∈ ({u2, w2} : Finset V) := hpeq ▸ Finset.mem_insert_self u1 {w1}
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hw1_in2 : w1 ∈ hexVerts c2 := by
      have : w1 ∈ ({u2, w2} : Finset V) := hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    exact hexVerts_eq_of_shared_triple hdeg hvt hcollar c1 c2 huw1
      hv1 hu1m hw1m hv2 hu1_in2 hw1_in2 hvu1 hvw1
  -- Step 2: Disjoint hexagon set HexSet, canonical color-aligned copy hCopy, and quotient outTo/outInPort
  let HexSet := {S : Finset V // ∃ c : (cycleGraph 6).Copy G, hexVerts c = S}
  have hHex_disj : ∀ H1 H2 : HexSet, H1 ≠ H2 → Disjoint H1.val H2.val := by
    intro H1 H2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨c1, hc1⟩ := H1.property
    obtain ⟨c2, hc2⟩ := H2.property
    exact hne (Subtype.ext (hc1.symm.trans ((hex_unique_of_mem c1 c2 (hc1.symm ▸ hv1) (hc2.symm ▸ hv2)).trans hc2)))
  have hex_aligned_copy : ∀ H : HexSet,
      ∃ c : (cycleGraph 6).Copy G, hexVerts c = H.val ∧ col (c 0) = false := by
    intro H
    obtain ⟨c, hc⟩ := H.property
    by_cases h0 : col (c 0) = false
    · exact ⟨c, hc, h0⟩
    · refine ⟨copy6Shift c 1, ?_, ?_⟩
      · rw [← hc]; ext x; simp only [mem_hexVerts_iff, copy6Shift_apply]
        exact ⟨fun ⟨k, hk⟩ => ⟨1 + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - 1, by simpa using hk⟩⟩
      · have hne : col (c 1) = !(col (c 0)) := col_ne_of_adj hcol (copy6_adj_next c 0).symm
        simp only [copy6Shift_apply, add_zero]
        rw [hne]; cases hc0 : col (c 0)
        · exact absurd hc0 h0
        · rfl
  let hCopy : HexSet → (cycleGraph 6).Copy G := fun H => Classical.choose (hex_aligned_copy H)
  have hhCopy_verts : ∀ H, hexVerts (hCopy H) = H.val := fun H => (Classical.choose_spec (hex_aligned_copy H)).1
  have hhCopy_col0 : ∀ H, col (hCopy H 0) = false := fun H => (Classical.choose_spec (hex_aligned_copy H)).2
  have hhCopy_col : ∀ (H : HexSet) (i : Fin 6), col (hCopy H i) = decide (i.val % 2 = 1) := by
    intro H i
    have h0 := hhCopy_col0 H
    have h1 : col (hCopy H 1) = true := by
      have h := col_ne_of_adj hcol (copy6_adj_next (hCopy H) 0).symm
      change col (hCopy H 1) = !(col (hCopy H 0)) at h; rw [h, h0]; rfl
    have h2 : col (hCopy H 2) = false := by
      have h := col_ne_of_adj hcol (copy6_adj_next (hCopy H) 1).symm
      change col (hCopy H 2) = !(col (hCopy H 1)) at h; rw [h, h1]; rfl
    have h3 : col (hCopy H 3) = true := by
      have h := col_ne_of_adj hcol (copy6_adj_next (hCopy H) 2).symm
      change col (hCopy H 3) = !(col (hCopy H 2)) at h; rw [h, h2]; rfl
    have h4 : col (hCopy H 4) = false := by
      have h := col_ne_of_adj hcol (copy6_adj_next (hCopy H) 3).symm
      change col (hCopy H 4) = !(col (hCopy H 3)) at h; rw [h, h3]; rfl
    have h5 : col (hCopy H 5) = true := by
      have h := col_ne_of_adj hcol (copy6_adj_next (hCopy H) 4).symm
      change col (hCopy H 5) = !(col (hCopy H 4)) at h; rw [h, h4]; rfl
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  -- Unique hexagon owner hexOf v
  have hex_owner : ∀ v : V, ∃ H : HexSet, v ∈ H.val := by
    intro v; obtain ⟨c, hc0⟩ := hcov v
    exact ⟨⟨hexVerts c, c, rfl⟩, mem_hexVerts_iff.mpr ⟨0, hc0⟩⟩
  let hexOf : V → HexSet := fun v => Classical.choose (hex_owner v)
  have hhexOf_mem : ∀ v, v ∈ (hexOf v).val := fun v => Classical.choose_spec (hex_owner v)
  have hhexOf_eq : ∀ {v : V} {H : HexSet}, v ∈ H.val → hexOf v = H := by
    intro v H hv
    by_contra hne
    exact Finset.disjoint_left.mp (hHex_disj (hexOf v) H hne) (hhexOf_mem v) hv
  -- Unique external neighbor of hCopy H i
  have hex_ext : ∀ (H : HexSet) (i : Fin 6),
      ∃ u : V, G.Adj (hCopy H i) u ∧ u ∉ H.val ∧
        ∀ x : V, G.Adj (hCopy H i) x → x ∉ H.val → x = u := by
    intro H i
    obtain ⟨w, hdisj, hadj, _, _, _⟩ := hcollar (hCopy H)
    refine ⟨w i, hadj i, ?_, ?_⟩
    · rw [← hhCopy_verts H, mem_hexVerts_iff]; rintro ⟨j, hj⟩; exact hdisj j i hj
    · intro x hx hxnot
      rcases hex_nbrs hdeg (hCopy H) w hdisj hadj i x hx with rfl | rfl | rfl
      · exact absurd (hhCopy_verts H ▸ mem_hexVerts_iff.mpr ⟨i + 1, rfl⟩) hxnot
      · exact absurd (hhCopy_verts H ▸ mem_hexVerts_iff.mpr ⟨i + 5, rfl⟩) hxnot
      · rfl
  -- External neighbor of out-port p of H lies at a unique in-port q of outTo H p
  have hex_out_spec : ∀ (H : HexSet) (p : Fin 3),
      ∃ (H' : HexSet) (q : Fin 3), H' ≠ H ∧ G.Adj (hCopy H (portOut p)) (hCopy H' (portIn q)) := by
    intro H p
    obtain ⟨u, hadj, hunot, _⟩ := hex_ext H (portOut p)
    let H' := hexOf u
    have hH'ne : H' ≠ H := fun heq => hunot (heq ▸ hhexOf_mem u)
    obtain ⟨j, hj⟩ := mem_hexVerts_iff.mp ((hhCopy_verts H').symm ▸ hhexOf_mem u)
    have hcu : col u = true := by
      have h1 := col_ne_of_adj hcol hadj.symm
      rw [hhCopy_col H (portOut p), portOut_even p] at h1
      simpa using h1
    have hj_odd : j.val % 2 = 1 := by
      have h2 := hhCopy_col H' j
      rw [hj, hcu] at h2
      simpa using h2.symm
    obtain ⟨q, hq⟩ := fin6_odd_exists j hj_odd
    exact ⟨H', q, hH'ne, by rwa [hq, hj]⟩
  let outTo : HexSet → Fin 3 → HexSet := fun H p => Classical.choose (hex_out_spec H p)
  let outInPort : HexSet → Fin 3 → Fin 3 := fun H p => Classical.choose (Classical.choose_spec (hex_out_spec H p))
  have hout_ne : ∀ H p, outTo H p ≠ H :=
    fun H p => (Classical.choose_spec (Classical.choose_spec (hex_out_spec H p))).1
  have hout_adj : ∀ H p, G.Adj (hCopy H (portOut p)) (hCopy (outTo H p) (portIn (outInPort H p))) :=
    fun H p => (Classical.choose_spec (Classical.choose_spec (hex_out_spec H p))).2
  -- Step 3: Simplicity of the hexagon quotient (at most ONE edge between any two distinct hexagons!)
  have hex_edge_unique : ∀ {H1 H2 : HexSet}, H1 ≠ H2 →
      ∀ {i1 i2 j1 j2 : Fin 6},
        G.Adj (hCopy H1 i1) (hCopy H2 j1) → G.Adj (hCopy H1 i2) (hCopy H2 j2) →
        i1 = i2 ∧ j1 = j2 := by
    intro H1 H2 hne i1 i2 j1 j2 e1 e2
    have hdisj : Disjoint H1.val H2.val := hHex_disj H1 H2 hne
    have hne_ext (H A : HexSet) (hHA : H ≠ A) (i j j' : Fin 6)
        (h1 : G.Adj (hCopy H i) (hCopy A j)) (h2 : G.Adj (hCopy H i) (hCopy A j')) : j = j' := by
      obtain ⟨u, _, _, huniq⟩ := hex_ext H i
      have hj1 : hCopy A j ∉ H.val := fun hm =>
        Finset.disjoint_left.mp (hHex_disj H A hHA) hm (hhCopy_verts A ▸ mem_hexVerts_iff.mpr ⟨j, rfl⟩)
      have hj2 : hCopy A j' ∉ H.val := fun hm =>
        Finset.disjoint_left.mp (hHex_disj H A hHA) hm (hhCopy_verts A ▸ mem_hexVerts_iff.mpr ⟨j', rfl⟩)
      exact (hCopy A).injective ((huniq _ h1 hj1).trans (huniq _ h2 hj2).symm)
    by_cases hi : i1 = i2
    · subst hi; exact ⟨rfl, hne_ext H1 H2 hne i1 j1 j2 e1 e2⟩
    · exfalso
      have hj : j1 ≠ j2 := fun h => hi (hne_ext H2 H1 hne.symm j1 i1 i2 e1.symm (h ▸ e2.symm))
      -- Helper to splice two arcs across H1 and H2 into a simple cycle!
      have splice (b1 b2 : Bool) :
          cycleGraph ((hexArc i1 i2 b1).length + (hexArc j2 j1 b2).length) ⊑ G := by
        let l1 := (hexArc i1 i2 b1).map (hCopy H1)
        let l2 := (hexArc j2 j1 b2).map (hCopy H2)
        have hne1 : hexArc i1 i2 b1 ≠ [] := hexArc_ne_nil i1 i2 b1 hi
        have hne2 : hexArc j2 j1 b2 ≠ [] := hexArc_ne_nil j2 j1 b2 (Ne.symm hj)
        have hl1_ne : l1 ≠ [] := by simp [l1, hne1]
        have hl2_ne : l2 ≠ [] := by simp [l2, hne2]
        have hnd1 : l1.Nodup := (hexArc_nodup i1 i2 b1 hi).map (hCopy H1).injective
        have hnd2 : l2.Nodup := (hexArc_nodup j2 j1 b2 (Ne.symm hj)).map (hCopy H2).injective
        have hnd12 : (l1 ++ l2).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd1, hnd2, fun x hx y hy hxy => ?_⟩
          subst hxy
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, _, hb⟩
          have h1 : hCopy H1 a ∈ H1.val := hhCopy_verts H1 ▸ mem_hexVerts_iff.mpr ⟨a, rfl⟩
          have h2 : hCopy H1 a ∈ H2.val := hhCopy_verts H2 ▸ mem_hexVerts_iff.mpr ⟨b, hb⟩
          exact Finset.disjoint_left.mp hdisj h1 h2
        have hch1 : l1.IsChain G.Adj := isChain_map (hCopy H1) (fun _ _ h => (hCopy H1).toHom.map_rel' h) (hexArc_chain i1 i2 b1 hi)
        have hch2 : l2.IsChain G.Adj := isChain_map (hCopy H2) (fun _ _ h => (hCopy H2).toHom.map_rel' h) (hexArc_chain j2 j1 b2 (Ne.symm hj))
        have hch12 : (l1 ++ l2).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hch1, hch2, fun x hx y hy => ?_⟩
          have hx' : x = hCopy H1 i2 := by
            have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hl1_ne))
            rw [this]; simp [l1, List.getLast_map, hexArc_last i1 i2 b1 hne1 hi]
          have hy' : y = hCopy H2 j2 := by
            have := Option.some.inj (hy.symm.trans (List.head?_eq_some_head hl2_ne))
            rw [this]; simp [l2, List.head_map, hexArc_head j2 j1 b2 hne2 (Ne.symm hj)]
          rw [hx', hy']; exact e2
        have hlen3 : 3 ≤ (l1 ++ l2).length := by
          have ha : 2 ≤ (hexArc i1 i2 b1).length := by
            cases b1
            · rw [hexArc_len_false i1 i2 hi]; rcases dist6_cases i1 i2 hi with h | h | h <;> omega
            · rw [hexArc_len_true i1 i2 hi]; rcases dist6_cases i1 i2 hi with h | h | h <;> omega
          have hb : 2 ≤ (hexArc j2 j1 b2).length := by
            cases b2
            · rw [hexArc_len_false j2 j1 (Ne.symm hj)]; rcases dist6_cases j2 j1 (Ne.symm hj) with h | h | h <;> omega
            · rw [hexArc_len_true j2 j1 (Ne.symm hj)]; rcases dist6_cases j2 j1 (Ne.symm hj) with h | h | h <;> omega
          simp [l1, l2]; omega
        have hclose : ∀ h : l1 ++ l2 ≠ [], G.Adj ((l1 ++ l2).getLast h) ((l1 ++ l2).head h) := by
          intro _
          rw [List.getLast_append_of_ne_nil _ hl2_ne, List.head_append_of_ne_nil hl1_ne]
          simp [l1, l2, List.getLast_map, List.head_map, hexArc_last j2 j1 b2 hne2 (Ne.symm hj),
            hexArc_head i1 i2 b1 hne1 hi]
          exact e1.symm
        have hcyc := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (l1 ++ l2) hlen3 hnd12 hch12 hclose
        have hlen_eq : (l1 ++ l2).length = (hexArc i1 i2 b1).length + (hexArc j2 j1 b2).length := by simp [l1, l2]
        rwa [hlen_eq] at hcyc
      -- Same splice when length = 6 produces a 6-cycle meeting both H1 and H2 -> contradicts ht1!
      have splice6 (hlen6 : (hexArc i1 i2 false).length + (hexArc j2 j1 false).length = 6) : False := by
        let l1 := (hexArc i1 i2 false).map (hCopy H1)
        let l2 := (hexArc j2 j1 false).map (hCopy H2)
        have hne1 : hexArc i1 i2 false ≠ [] := hexArc_ne_nil i1 i2 false hi
        have hne2 : hexArc j2 j1 false ≠ [] := hexArc_ne_nil j2 j1 false (Ne.symm hj)
        have hl1_ne : l1 ≠ [] := by simp [l1, hne1]
        have hl2_ne : l2 ≠ [] := by simp [l2, hne2]
        have hnd12 : (l1 ++ l2).Nodup := by
          rw [List.nodup_append]
          refine ⟨(hexArc_nodup i1 i2 false hi).map (hCopy H1).injective,
            (hexArc_nodup j2 j1 false (Ne.symm hj)).map (hCopy H2).injective, fun x hx y hy hxy => ?_⟩
          subst hxy
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (hhCopy_verts H1 ▸ mem_hexVerts_iff.mpr ⟨a, rfl⟩)
            (hhCopy_verts H2 ▸ mem_hexVerts_iff.mpr ⟨b, hb⟩)
        have hch12 : (l1 ++ l2).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨isChain_map (hCopy H1) (fun _ _ h => (hCopy H1).toHom.map_rel' h) (hexArc_chain i1 i2 false hi),
            isChain_map (hCopy H2) (fun _ _ h => (hCopy H2).toHom.map_rel' h) (hexArc_chain j2 j1 false (Ne.symm hj)),
            fun x hx y hy => ?_⟩
          have hx' : x = hCopy H1 i2 := by
            have := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast hl1_ne))
            rw [this]; simp [l1, List.getLast_map, hexArc_last i1 i2 false hne1 hi]
          have hy' : y = hCopy H2 j2 := by
            have := Option.some.inj (hy.symm.trans (List.head?_eq_some_head hl2_ne))
            rw [this]; simp [l2, List.head_map, hexArc_head j2 j1 false hne2 (Ne.symm hj)]
          rw [hx', hy']; exact e2
        have hlen_eq : (l1 ++ l2).length = 6 := by simpa [l1, l2] using hlen6
        have hclose : ∀ h : l1 ++ l2 ≠ [], G.Adj ((l1 ++ l2).getLast h) ((l1 ++ l2).head h) := by
          intro _
          rw [List.getLast_append_of_ne_nil _ hl2_ne, List.head_append_of_ne_nil hl1_ne]
          simp [l1, l2, List.getLast_map, List.head_map, hexArc_last j2 j1 false hne2 (Ne.symm hj),
            hexArc_head i1 i2 false hne1 hi]
          exact e1.symm
        -- Build explicit (cycleGraph 6).Copy G from l1 ++ l2
        let f6 : Fin 6 → V := fun r => (l1 ++ l2)[r.val]'(by omega)
        have hf6_inj : Function.Injective f6 := fun a b hab => by
          have hfin := (List.nodup_iff_injective_getElem.mp hnd12)
            (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
          exact Fin.ext (Fin.mk.inj hfin)
        have hf6_step : ∀ r : Fin 6, G.Adj (f6 r) (f6 (r + 1)) := by
          intro r
          by_cases hr : r.val + 1 < 6
          · have hval : (r + 1).val = r.val + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt hr]
            simp only [f6, hval]
            exact (List.isChain_iff_getElem.mp hch12) r.val (by omega)
          · have hr5 : r.val = 5 := by omega
            have hval : (r + 1).val = 0 := by
              simp [Fin.val_add, hr5]
            have hne12 : l1 ++ l2 ≠ [] := List.append_ne_nil_of_left_ne_nil hl1_ne l2
            have hcl := hclose hne12
            rw [List.getLast_eq_getElem, List.head_eq_getElem] at hcl
            simpa [f6, hr5, hval, hlen_eq] using hcl
        let cNew : (cycleGraph 6).Copy G :=
          ⟨⟨f6, by
            intro r s hrs
            have hd : s = r + 1 ∨ r = s + 1 := by revert r s hrs; decide
            rcases hd with rfl | rfl
            · exact hf6_step r
            · exact (hf6_step s).symm⟩, hf6_inj⟩
        have hm1 : hCopy H1 i1 ∈ hexVerts cNew := by
          have hmem : hCopy H1 i1 ∈ l1 ++ l2 := List.mem_append_left l2 (by
            have : hCopy H1 i1 = l1.head hl1_ne := by
              simp [l1, List.head_map, hexArc_head i1 i2 false hne1 hi]
            rw [this]; exact List.head_mem hl1_ne)
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
          exact mem_hexVerts_iff.mpr ⟨⟨idx, by omega⟩, hget⟩
        have hm2 : hCopy H2 j2 ∈ hexVerts cNew := by
          have hmem : hCopy H2 j2 ∈ l1 ++ l2 := List.mem_append_right l1 (by
            have : hCopy H2 j2 = l2.head hl2_ne := by
              simp [l2, List.head_map, hexArc_head j2 j1 false hne2 (Ne.symm hj)]
            rw [this]; exact List.head_mem hl2_ne)
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
          exact mem_hexVerts_iff.mpr ⟨⟨idx, by omega⟩, hget⟩
        have heq1 := hex_unique_of_mem cNew (hCopy H1) hm1 (mem_hexVerts_iff.mpr ⟨i1, rfl⟩)
        have heq2 := hex_unique_of_mem cNew (hCopy H2) hm2 (mem_hexVerts_iff.mpr ⟨j2, rfl⟩)
        exact hne (Subtype.ext ((hhCopy_verts H1).symm.trans (heq1.symm.trans (heq2.trans (hhCopy_verts H2)))))
      -- Check parities and finish all 5 cases of (d1, d2)
      have hpar_dec : ∀ a b : Fin 6, decide (a.val % 2 = 1) ≠ decide (b.val % 2 = 1) → (a.val + b.val) % 2 = 1 := by
        decide
      have hp1 : (i1.val + j1.val) % 2 = 1 := by
        have hc := hcol e1
        rw [hhCopy_col H1 i1, hhCopy_col H2 j1] at hc
        exact hpar_dec i1 j1 hc
      have hp2 : (i2.val + j2.val) % 2 = 1 := by
        have hc := hcol e2
        rw [hhCopy_col H1 i2, hhCopy_col H2 j2] at hc
        exact hpar_dec i2 j2 hc
      have hpar := dist6_parity_eq i1 i2 j1 j2 hp1 hp2
      have hdsym : dist6 j2 j1 = dist6 j1 j2 := dist6_symm j2 j1
      rcases dist6_cases i1 i2 hi with hd1 | hd1 | hd1 <;>
        rcases dist6_cases j1 j2 hj with hd2 | hd2 | hd2
      · have h4 := splice false false
        rw [hexArc_len_false i1 i2 hi, hexArc_len_false j2 j1 (Ne.symm hj), hdsym, hd1, hd2] at h4
        exact hnc4 h4
      · omega
      · apply splice6
        rw [hexArc_len_false i1 i2 hi, hexArc_len_false j2 j1 (Ne.symm hj), hdsym, hd1, hd2]
      · omega
      · have h8 := splice true false
        rw [hexArc_len_true i1 i2 hi, hexArc_len_false j2 j1 (Ne.symm hj), hdsym, hd1, hd2] at h8
        exact hnc8 h8
      · omega
      · apply splice6
        rw [hexArc_len_false i1 i2 hi, hexArc_len_false j2 j1 (Ne.symm hj), hdsym, hd1, hd2]
      · omega
      · have h8 := splice false false
        rw [hexArc_len_false i1 i2 hi, hexArc_len_false j2 j1 (Ne.symm hj), hdsym, hd1, hd2] at h8
        exact hnc8 h8
  -- Simple corollaries of hex_edge_unique for outTo
  have hout_inj : ∀ H p1 p2, outTo H p1 = outTo H p2 → p1 = p2 := by
    intro H p1 p2 heq
    have h1 := hout_adj H p1
    have h2 := heq ▸ hout_adj H p2
    exact portOut_inj (hex_edge_unique (hout_ne H p1).symm h1 h2).1
  have hout_no_two_cycle : ∀ H1 p1 p2, outTo (outTo H1 p1) p2 ≠ H1 := by
    intro H1 p1 p2 heq
    have h1 := hout_adj H1 p1
    have h2 := (heq ▸ hout_adj (outTo H1 p1) p2).symm
    have h := (hex_edge_unique (hout_ne H1 p1).symm h1 h2).1
    exact portIn_out_ne (outInPort (outTo H1 p1) p2) p1 h.symm
  -- Helper: unique out-port from u to v when an edge u -> v exists
  have out_edge_unique_port : ∀ {u v : HexSet} {p1 p2 : Fin 3},
      outTo u p1 = v → outTo u p2 = v → p1 = p2 :=
    fun h1 h2 => hout_inj _ _ _ (h1.trans h2.symm)
  -- Distinct incoming hexagons hit distinct in-ports of V!
  have hinPort_inj : ∀ {u1 u2 V : HexSet}, u1 ≠ u2 → t1DirEdge outTo u1 V → t1DirEdge outTo u2 V →
      outInPort u1 (t1EdgePort outTo u1 V) ≠ outInPort u2 (t1EdgePort outTo u2 V) := by
    intro u1 u2 V hne h1 h2 heq
    have hadj1 : G.Adj (hCopy V (portIn (outInPort u1 (t1EdgePort outTo u1 V)))) (hCopy u1 (portOut (t1EdgePort outTo u1 V))) := by
      have := hout_adj u1 (t1EdgePort outTo u1 V)
      rw [t1EdgePort_spec h1] at this
      exact this.symm
    have hadj2 : G.Adj (hCopy V (portIn (outInPort u1 (t1EdgePort outTo u1 V)))) (hCopy u2 (portOut (t1EdgePort outTo u2 V))) := by
      have := hout_adj u2 (t1EdgePort outTo u2 V)
      rw [t1EdgePort_spec h2, ← heq] at this
      exact this.symm
    have hV1 : V ≠ u1 := fun h => hout_ne u1 (t1EdgePort outTo u1 V) (t1EdgePort_spec h1 |>.trans h)
    have hV2 : V ≠ u2 := fun h => hout_ne u2 (t1EdgePort outTo u2 V) (t1EdgePort_spec h2 |>.trans h)
    obtain ⟨w, _, _, huniq⟩ := hex_ext V (portIn (outInPort u1 (t1EdgePort outTo u1 V)))
    have hnot1 : hCopy u1 (portOut (t1EdgePort outTo u1 V)) ∉ V.val := fun hm =>
      Finset.disjoint_left.mp (hHex_disj V u1 hV1) hm (hhCopy_verts u1 ▸ mem_hexVerts_iff.mpr ⟨_, rfl⟩)
    have hnot2 : hCopy u2 (portOut (t1EdgePort outTo u2 V)) ∉ V.val := fun hm =>
      Finset.disjoint_left.mp (hHex_disj V u2 hV2) hm (hhCopy_verts u2 ▸ mem_hexVerts_iff.mpr ⟨_, rfl⟩)
    have heqv : hCopy u1 (portOut (t1EdgePort outTo u1 V)) = hCopy u2 (portOut (t1EdgePort outTo u2 V)) :=
      (huniq _ hadj1 hnot1).trans (huniq _ hadj2 hnot2).symm
    exact Finset.disjoint_left.mp (hHex_disj u1 u2 hne)
      (hhCopy_verts u1 ▸ mem_hexVerts_iff.mpr ⟨_, rfl⟩)
      (hhCopy_verts u2 ▸ mem_hexVerts_iff.mpr ⟨_, heqv.symm⟩)
  by_contra hno
  obtain ⟨v0⟩ := hneV
  have hHex_disj' : ∀ H1 H2 : HexSet, H1 ≠ H2 → Disjoint (hexVerts (hCopy H1)) (hexVerts (hCopy H2)) :=
    fun H1 H2 hne => by rw [hhCopy_verts H1, hhCopy_verts H2]; exact hHex_disj H1 H2 hne
  exact case_t1_tree_contradiction (hexOf v0) outTo outInPort hout_ne hout_inj hout_no_two_cycle
    (fun W V0 int1 int2 bad hnd h1 h2 hd1 hd2 hgood =>
      hno (case_t1_two_paths hCopy hHex_disj' outTo outInPort hout_adj hout_inj hinPort_inj
        W V0 int1 int2 bad hnd h1 h2 hd1 hd2 hgood))

end Erdos64HexagonVT

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1.H1 := by
  intro V G _ _ _hconn _hbr hdeg hvt hbip _hnodd hnc4 _hc6 hnc8 hcov hcollar _heven hcard _hnpow _hn2p _hninv
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have ⟨v0⟩ := hneV
  have hconst : ∀ v : V, (Erdos64HexagonVT.hexPairs G v).card = (Erdos64HexagonVT.hexPairs G v0).card := by
    intro v
    obtain ⟨g, hg⟩ := hvt v v0
    rw [← hg]
    exact (Erdos64HexagonVT.hexPairs_card_iso g v).symm
  obtain ⟨hlo, hhi⟩ := Erdos64HexagonVT.hexPairs_card_bounds hdeg hcov v0
  have hcases : (Erdos64HexagonVT.hexPairs G v0).card = 1 ∨
      (Erdos64HexagonVT.hexPairs G v0).card = 2 ∨
      (Erdos64HexagonVT.hexPairs G v0).card = 3 := by omega
  rcases hcases with ht1 | ht2 | ht3
  · exact Erdos64HexagonVT.case_t1 hdeg hvt hbip hnc4 hnc8 hcov hcollar hneV (fun v => (hconst v).trans ht1)
  · exact Erdos64HexagonVT.case_t2 hdeg hvt hbip hnc4 hcollar hneV (fun v => (hconst v).trans ht2)
  · exact Erdos64HexagonVT.case_t3 hdeg hvt hbip hnc4 hcollar hneV (fun v => (hconst v).trans ht3)
