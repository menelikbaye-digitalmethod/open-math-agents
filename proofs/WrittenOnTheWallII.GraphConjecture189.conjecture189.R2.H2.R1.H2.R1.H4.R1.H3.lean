import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

/-!
# Proof of WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H3

Vacuous exclusion: no connected graph with vertexConnectivity = 2, minDegree >= 3,
secondSmallestDegree k >= 7, and n >= max(3k + 3, 4k - 5) satisfies forall x, distEven x <= 1 + k.
-/

open SimpleGraph Finset

namespace Graph189TwoCutH3

open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2 (degree_pair)

section Basics

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def closedInd (d : ℕ) : ℕ := if d ≤ 1 then 1 else 0
private def evenInd (d : ℕ) : ℕ := if d % 2 = 0 then 1 else 0

private lemma sum_closedInd (hc : G.Connected) (x : V) :
    (∑ y : V, closedInd (G.dist x y)) = G.degree x + 1 := by
  classical
  have h1 : (∑ y : V, closedInd (G.dist x y)) = (univ.filter (fun y => G.dist x y ≤ 1)).card := by
    simp only [closedInd, Finset.card_filter]
  rw [h1]
  have he : univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1'
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h0).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h1')
    · rintro (rfl | ha)
      · simp
      · exact (dist_eq_one_iff_adj.mpr ha).le
  rw [he, card_insert_of_notMem (G.notMem_neighborFinset_self x), card_neighborFinset_eq_degree]

omit [DecidableEq V] in
private lemma sum_evenInd (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (x : V) :
    (∑ y : V, evenInd (G.dist x y)) ≤ 1 + G.secondSmallestDegree := by
  classical
  simpa only [evenInd, distEven, Finset.card_filter, Nat.even_iff] using hb x

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hstep_le (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ p.length) :
      G.dist (p.getVert r) (p.getVert s) ≤ s - r := by
    induction s with
    | zero =>
      have : r = 0 := by omega
      subst this; simp
    | succ m ih =>
      by_cases hrm : r = m + 1
      · subst hrm; simp
      · have hle : r ≤ m := by omega
        have hadj := p.adj_getVert_succ (by omega : m < p.length)
        have htri := hc.dist_triangle (u := p.getVert r) (v := p.getVert m) (w := p.getVert (m + 1))
        have h1' : G.dist (p.getVert m) (p.getVert (m + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
        have := ih hle (by omega)
        omega
  have h0i := hstep_le 0 i (Nat.zero_le _) (by omega)
  have hij' := hstep_le i j hij hj
  have hjl := hstep_le j p.length hj le_rfl
  rw [Walk.getVert_zero] at h0i
  rw [Walk.getVert_of_length_le p le_rfl] at hjl
  have t1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := b)
  have t2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := b)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma profile_tri (hc : G.Connected) (v : ℕ → V)
    (hg : ∀ i j, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j - i)
    (y : V) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j - i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j - i) ∧
    j - i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h1 := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h2 := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h3 := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h2
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h3
  rw [hg i j hij hj] at h1 h2 h3
  omega

private lemma low_bad_left (hc : G.Connected) (v : ℕ → V)
    (hg : ∀ i j, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j - i)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1) (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_tri hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedInd (G.dist a y)
  let E (i : ℕ) (y : V) := evenInd (G.dist (v i) y)
  have hpt (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_tri hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_tri hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_tri hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_tri hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_tri hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_tri hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_tri hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B, E, closedInd, evenInd]
    split_ifs <;> omega
  have hst : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) < E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B, E, closedInd, evenInd, hx0, h1, h2, h3, h5]
  have ht := Finset.sum_lt_sum (s := univ) (fun y _ => hpt y) ⟨v 0, mem_univ _, hst⟩
  dsimp only [B, E] at ht
  simp only [sum_add_distrib, sum_closedInd hc] at ht
  have he0 := sum_evenInd hb (v 0)
  have he1 := sum_evenInd hb (v 1)
  have he2 := sum_evenInd hb (v 2)
  omega

private lemma exists_bad (hc : G.Connected) (v : ℕ → V)
    (hg : ∀ i j, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j - i)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  by_contra hno
  let B (i : ℕ) (y : V) := closedInd (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenInd (G.dist (v i) y)
  have hpt (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧ G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) :=
      fun h => hno ⟨y, h⟩
    have h02 := profile_tri hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_tri hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_tri hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_tri hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_tri hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_tri hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B, E, closedInd, evenInd]
    split_ifs <;> omega
  have hst : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h02 := hg 0 2 (by decide) (by decide)
    have h23 := hg 2 3 (by decide) (by decide)
    have h25 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h23 h25
    norm_num [B, E, closedInd, evenInd, h02, h23, h25]
  have ht := Finset.sum_lt_sum (s := univ) (fun y _ => hpt y) ⟨v 2, mem_univ _, hst⟩
  dsimp only [B, E] at ht
  simp only [sum_add_distrib, sum_closedInd hc] at ht
  have he2 := sum_evenInd hb (v 2)
  have he3 := sum_evenInd hb (v 3)
  omega

private lemma five_hits_low [Nontrivial V] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (v : ℕ → V)
    (hg : ∀ i j, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j - i) :
    ∃ i ∈ ([0, 2, 3, 5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x, hnear, hx2, hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  have hxlow : G.degree x < G.secondSmallestDegree := by
    rcases hnear with hn | hn
    · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
    · let w (i : ℕ) := v (5 - i)
      have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j - i := by
        dsimp only [w]; rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]; omega
      exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5 - i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j - i := by
          dsimp only [w]; rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]; omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra hne
    have := degree_pair (G := G) y x hne
    omega
  let B (i : ℕ) (y : V) := closedInd (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenInd (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_tri hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_tri hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_tri hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_tri hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_tri hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_tri hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hd : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h30 : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B, E, I, closedInd, evenInd]; split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hd : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B, E, I, closedInd, evenInd]; split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B, E, I, closedInd, evenInd]; split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧ G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn, h2, h3⟩; exact hyx (bad y hn h2 h3).symm
    dsimp only [B, E, I, closedInd, evenInd]; split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := univ) (fun y _ => hp y)
  have hI (a : V) : (∑ y : V, I a y) = 1 := by simp [I]
  simp only [sum_add_distrib, hI] at ht
  dsimp only [B, E] at ht
  simp only [sum_closedInd hc] at ht
  have he2 := sum_evenInd hb (v 2)
  have he3 := sum_evenInd hb (v 3)
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega

private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1 + 1 ∧ d1 ≤ d0 + 1) (h12 : d1 ≤ d2 + 1 ∧ d2 ≤ d1 + 1)
    (h23 : d2 ≤ d3 + 1 ∧ d3 ≤ d2 + 1) (h34 : d3 ≤ d4 + 1 ∧ d4 ≤ d3 + 1)
    (h45 : d4 ≤ d5 + 1 ∧ d5 ≤ d4 + 1) (h05 : 5 ≤ d0 + d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3 + t) (h5 : d5 ≤ t + 1) :
    closedInd d0 + closedInd d1 + closedInd d3 + closedInd t ≤
      evenInd d2 + evenInd d3 + evenInd d4 + evenInd d5 := by
  unfold closedInd evenInd; split_ifs <;> omega

private lemma middle_not_low [Nontrivial V] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (v : ℕ → V)
    (hg : ∀ i j, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j - i)
    (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  classical
  have hhi (i : ℕ) (hi : i ≤ 5) (hne : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne' : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hne with h | h
      · have := hg i 2 h.le (by decide); rw [he, SimpleGraph.dist_self] at this; omega
      · have := hg 2 i h.le hi; rw [he, SimpleGraph.dist_self] at this; omega
    have := degree_pair (G := G) (v 2) (v i) hne'
    omega
  have hnotri (z : V) : ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
    rintro ⟨h1, h2, h3⟩
    let w (i : ℕ) := if i = 2 then z else v i
    have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
        G.dist (v i) z = if i ≤ 2 then 2 - i else i - 2 := by
      have h01 := profile_tri hc v hg z 0 1 (by decide) (by decide)
      have h03 := profile_tri hc v hg z 0 3 (by decide) (by decide)
      have h14 := profile_tri hc v hg z 1 4 (by decide) (by decide)
      have h34 := profile_tri hc v hg z 3 4 (by decide) (by decide)
      have h15 := profile_tri hc v hg z 1 5 (by decide) (by decide)
      have h35 := profile_tri hc v hg z 3 5 (by decide) (by decide)
      norm_num1 at h01 h03 h14 h34 h15 h35
      interval_cases i <;> norm_num1 <;> simp only [if_true, if_false] <;> omega
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j - i := by
      by_cases hi2 : i = 2
      · subst hi2
        by_cases hj2 : j = 2
        · subst hj2; simp
        · have h := hz j hj hj2; rw [SimpleGraph.dist_comm] at h
          simp only [w, if_pos rfl, if_neg hj2]; rw [h, if_neg (by omega)]
      · by_cases hj2 : j = 2
        · subst hj2; simpa only [w, if_pos rfl, if_neg hi2, if_pos hij] using hz i (by omega) hi2
        · simpa only [w, if_neg hi2, if_neg hj2] using hg i j hij hj
    obtain ⟨i, hi, hl⟩ := five_hits_low hc hb w hw
    have hne : v 2 ≠ w i := by
      by_cases hi2 : i = 2
      · subst hi2; simp only [w, if_pos rfl]; intro he; rw [he, SimpleGraph.dist_self] at h2; omega
      · have hi5 : i ≤ 5 := by simp at hi; omega
        simp only [w, if_neg hi2]; intro he
        rcases lt_or_gt_of_ne hi2 with h | h
        · have := hg i 2 h.le (by decide); rw [he, SimpleGraph.dist_self] at this; omega
        · have := hg 2 i h.le hi5; rw [he, SimpleGraph.dist_self] at this; omega
    have := degree_pair (G := G) (v 2) (w i) hne
    omega
  have hno_right : ¬∃ x, G.dist (v 5) x ≤ 1 ∧ G.dist (v 3) x = 3 := by
    rintro ⟨x, hx5, hx3⟩
    have hxne : v 2 ≠ x := by
      intro he; rw [← he] at hx3
      have := hg 2 3 (by decide) (by decide); rw [SimpleGraph.dist_comm] at this; omega
    have hxhi : G.secondSmallestDegree ≤ G.degree x := by
      have := degree_pair (G := G) (v 2) x hxne; omega
    let B (a y : V) := closedInd (G.dist a y)
    let E (i : ℕ) (y : V) := evenInd (G.dist (v i) y)
    have hpt (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤ E 2 y + E 3 y + E 4 y + E 5 y := by
      have h01 := profile_tri hc v hg y 0 1 (by decide) (by decide)
      have h12 := profile_tri hc v hg y 1 2 (by decide) (by decide)
      have h23 := profile_tri hc v hg y 2 3 (by decide) (by decide)
      have h34 := profile_tri hc v hg y 3 4 (by decide) (by decide)
      have h45 := profile_tri hc v hg y 4 5 (by decide) (by decide)
      have h05 := profile_tri hc v hg y 0 5 (by decide) (by decide)
      norm_num1 at h01 h12 h23 h34 h45 h05
      have ht3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
      rw [SimpleGraph.dist_comm (u := y) (v := x)] at ht3
      have ht5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
      exact right_cost _ _ _ _ _ _ _ ⟨h01.1, h01.2.1⟩ ⟨h12.1, h12.2.1⟩ ⟨h23.1, h23.2.1⟩
        ⟨h34.1, h34.2.1⟩ ⟨h45.1, h45.2.1⟩ h05.2.2 (hnotri y) (by omega) (by omega)
    have hst : B (v 0) (v 4) + B (v 1) (v 4) + B (v 3) (v 4) + B x (v 4) <
        E 2 (v 4) + E 3 (v 4) + E 4 (v 4) + E 5 (v 4) := by
      have h04 := hg 0 4 (by decide) (by decide)
      have h14 := hg 1 4 (by decide) (by decide)
      have h24 := hg 2 4 (by decide) (by decide)
      have h34 := hg 3 4 (by decide) (by decide)
      have h45 := hg 4 5 (by decide) (by decide)
      rw [SimpleGraph.dist_comm] at h45
      have htx : 2 ≤ G.dist x (v 4) := by
        have := hc.dist_triangle (u := v 3) (v := v 4) (w := x)
        rw [SimpleGraph.dist_comm (u := v 4) (v := x)] at this; omega
      dsimp only [B, E, closedInd, evenInd]
      rw [h04, h14, h24, h34, SimpleGraph.dist_self, h45]
      split_ifs <;> omega
    have ht := Finset.sum_lt_sum (s := univ) (fun y _ => hpt y) ⟨v 4, mem_univ _, hst⟩
    dsimp only [B, E] at ht
    simp only [sum_add_distrib, sum_closedInd hc] at ht
    have he2 := sum_evenInd hb (v 2)
    have he3 := sum_evenInd hb (v 3)
    have he4 := sum_evenInd hb (v 4)
    have he5 := sum_evenInd hb (v 5)
    have hs0 := hhi 0 (by decide) (by decide)
    have hs1 := hhi 1 (by decide) (by decide)
    have hs3 := hhi 3 (by decide) (by decide)
    omega
  let B (i : ℕ) (y : V) := closedInd (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenInd (G.dist (v i) y)
  have hpt (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have h02 := profile_tri hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_tri hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_tri hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_tri hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_tri hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_tri hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    have hnr : ¬(G.dist (v 5) y ≤ 1 ∧ G.dist (v 3) y = 3) := fun h => hno_right ⟨y, h⟩
    have hnl : ¬(G.dist (v 0) y ≤ 1 ∧ G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨h0, h2, h3⟩
      have hyl := low_bad_left hc v hg hb (hhi 3 (by decide) (by decide)) (hhi 5 (by decide) (by decide)) y h0 h2 h3
      have hne : v 2 ≠ y := by intro he; rw [he, SimpleGraph.dist_self] at h2; omega
      have := degree_pair (G := G) (v 2) y hne
      omega
    dsimp only [B, E, closedInd, evenInd]; split_ifs <;> omega
  have hst : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h02 := hg 0 2 (by decide) (by decide)
    have h23 := hg 2 3 (by decide) (by decide)
    have h25 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h23 h25
    norm_num [B, E, closedInd, evenInd, h02, h23, h25]
  have ht := Finset.sum_lt_sum (s := univ) (fun y _ => hpt y) ⟨v 2, mem_univ _, hst⟩
  dsimp only [B, E] at ht
  simp only [sum_add_distrib, sum_closedInd hc] at ht
  have he2 := sum_evenInd hb (v 2)
  have he3 := sum_evenInd hb (v 3)
  have hs0 := hhi 0 (by decide) (by decide)
  have hs5 := hhi 5 (by decide) (by decide)
  omega

private lemma five_endpoints [Nontrivial V] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (v i) (v j) = j - i :=
    geodesic hc p hp i j hij (by omega)
  obtain ⟨i, hi, hl⟩ := five_hits_low hc hb v hg
  have hv0 : v 0 = a := Walk.getVert_zero p
  have hv5 : v 5 = b := Walk.getVert_of_length_le p (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl (hv0 ▸ hl)
  · exact False.elim (middle_not_low hc hb v hg hl)
  · let w (j : ℕ) := v (5 - j)
    have hw (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ 5) : G.dist (w r) (w s) = s - r := by
      dsimp only [w]; rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]; omega
    exact False.elim (middle_not_low hc hb w hw (by simpa [w] using hl))
  · exact Or.inr (hv5 ▸ hl)

private lemma dist_le_five [Nontrivial V] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (a b : V) : G.dist a b ≤ 5 := by
  by_contra! hgt
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 6) : G.dist (v i) (v j) = j - i :=
    geodesic hc p hp i j hij (by omega)
  have vne (i j : ℕ) (hij : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he; have := hg i j hij.le hj; rw [he, SimpleGraph.dist_self] at this; omega
  have h05 := five_endpoints hc hb (v 0) (v 5) (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb (v 1) (v 6) (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) (v 0) (v 1) (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) (v 0) (v 6) (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) (v 1) (v 5) (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) (v 5) (v 6) (vne 5 6 (by decide) (by decide))
  omega

omit [DecidableEq V] in
private lemma exists_pred (hc : G.Connected) {x z : V} {j : ℕ} (hz : G.dist x z = j + 1) :
    ∃ w : V, G.dist x w = j ∧ G.Adj w z := by
  have hr : G.dist z x = j + 1 := by rwa [SimpleGraph.dist_comm]
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist z x
  cases p with
  | nil => rw [Walk.length_nil] at hp; omega
  | cons he tail =>
    rename_i w
    have ht : tail.length = j := by rw [Walk.length_cons] at hp; omega
    have hle : G.dist x w ≤ j := by rw [SimpleGraph.dist_comm]; exact ht ▸ G.dist_le tail
    have hdiff := he.diff_dist_adj (u := x)
    exact ⟨w, by omega, he.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma dist_two_of_common (hc : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) (hna : ¬G.Adj a c) :
    G.dist a c = 2 := by
  have hle : G.dist a c ≤ 2 := by
    have := hc.dist_triangle (u := a) (v := b) (w := c)
    rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at this
    exact this
  have hne0 : G.dist a c ≠ 0 := by intro h; exact hne (hc.dist_eq_zero_iff.mp h)
  have hne1 : G.dist a c ≠ 1 := by intro h; exact hna (dist_eq_one_iff_adj.mp h)
  omega

private lemma even_four : Even (4 : ℕ) := ⟨2, rfl⟩

private noncomputable def evenOther (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  univ.filter (fun y => y ≠ x ∧ Even (G.dist x y))

private lemma card_evenOther_le (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (x : V) :
    (evenOther G x).card ≤ G.secondSmallestDegree := by
  have h1 : insert x (evenOther G x) = univ.filter (fun y => Even (G.dist x y)) := by
    ext y
    simp only [mem_insert, evenOther, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, he⟩)
      · simp
      · exact he
    · intro he
      by_cases hy : y = x
      · exact Or.inl hy
      · exact Or.inr ⟨hy, he⟩
  have hnx : x ∉ evenOther G x := by simp [evenOther]
  have hc' : (evenOther G x).card + 1 = distEven G x := by
    unfold distEven
    rw [← h1, card_insert_of_notMem hnx]
  have := hb x
  omega

private lemma card_low_le_one [Nontrivial V] (S : Finset V)
    (hlow : ∀ x ∈ S, G.degree x < G.secondSmallestDegree) : S.card ≤ 1 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
  have h1 := hlow x hx
  have h2 := hlow y hy
  have h3 := degree_pair (G := G) x y hne
  omega

private lemma card_low_univ_le_one [Nontrivial V] :
    (univ.filter (fun v => G.degree v < G.secondSmallestDegree)).card ≤ 1 :=
  card_low_le_one (G := G) _ (fun _ hx => (mem_filter.mp hx).2)

private lemma card_dist_five_le_one [Nontrivial V] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) (a : V)
    (ha : G.secondSmallestDegree ≤ G.degree a) :
    (univ.filter (fun b => G.dist a b = 5)).card ≤ 1 := by
  apply card_low_le_one (G := G)
  intro b hb'
  have hd : G.dist a b = 5 := (mem_filter.mp hb').2
  rcases five_endpoints hc hb a b hd with h | h
  · omega
  · exact h

end Basics

section TwoCutSetup

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private structure TwoCut (G : SimpleGraph V) (A B : Finset V) (p q : V) : Prop where
  hpq : p ≠ q
  hAne : A.Nonempty
  hBne : B.Nonempty
  hAB : Disjoint A B
  hpA : p ∉ A
  hqA : q ∉ A
  hpB : p ∉ B
  hqB : q ∉ B
  hcover : ∀ x, x ∈ A ∨ x ∈ B ∨ x = p ∨ x = q
  hno : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v
  hp_adjA : ∃ a ∈ A, G.Adj p a
  hq_adjA : ∃ a ∈ A, G.Adj q a
  hp_adjB : ∃ b ∈ B, G.Adj p b
  hq_adjB : ∃ b ∈ B, G.Adj q b

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma TwoCut.swap {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    TwoCut G B A p q where
  hpq := tc.hpq
  hAne := tc.hBne
  hBne := tc.hAne
  hAB := tc.hAB.symm
  hpA := tc.hpB
  hqA := tc.hqB
  hpB := tc.hpA
  hqB := tc.hqA
  hcover := fun x => by rcases tc.hcover x with h | h | h | h <;> tauto
  hno := fun u hu v hv ha => tc.hno v hv u hu ha.symm
  hp_adjA := tc.hp_adjB
  hq_adjA := tc.hq_adjB
  hp_adjB := tc.hp_adjA
  hq_adjB := tc.hq_adjA

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma TwoCut.flipPQ {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    TwoCut G A B q p where
  hpq := tc.hpq.symm
  hAne := tc.hAne
  hBne := tc.hBne
  hAB := tc.hAB
  hpA := tc.hqA
  hqA := tc.hpA
  hpB := tc.hqB
  hqB := tc.hpB
  hcover := fun x => by rcases tc.hcover x with h | h | h | h <;> tauto
  hno := tc.hno
  hp_adjA := tc.hq_adjA
  hq_adjA := tc.hp_adjA
  hp_adjB := tc.hq_adjB
  hq_adjB := tc.hp_adjB

omit [Nontrivial V] [DecidableRel G.Adj] in
private lemma TwoCut.card_sum {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    A.card + B.card + 2 = Fintype.card V := by
  have hun : A ∪ B ∪ {p, q} = univ := by
    ext x; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
    rcases tc.hcover x with h | h | h | h <;> tauto
  have hdis1 : Disjoint (A ∪ B) {p, q} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [mem_union] at hx
    simp only [mem_insert, mem_singleton] at hx2
    rcases hx with hA | hB <;> rcases hx2 with rfl | rfl
    · exact tc.hpA hA
    · exact tc.hqA hA
    · exact tc.hpB hB
    · exact tc.hqB hB
  have h2 : ({p, q} : Finset V).card = 2 := card_pair tc.hpq
  calc A.card + B.card + 2 = (A ∪ B).card + ({p, q} : Finset V).card := by
        rw [card_union_of_disjoint tc.hAB, h2]
    _ = (A ∪ B ∪ {p, q}).card := (card_union_of_disjoint hdis1).symm
    _ = Fintype.card V := by rw [hun, card_univ]

omit [Nontrivial V] in
private lemma exists_two_cut (hc : G.Connected) (hconn : G.vertexConnectivity = 2)
    (hcard : 4 ≤ Fintype.card V) :
    ∃ A B : Finset V, ∃ p q : V, TwoCut G A B p q := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card = j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have heq : G.vertexConnectivity = sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬Fintype.card V ≤ 1)]
  obtain ⟨v0⟩ := hc.nonempty
  have hinh : M.Nonempty := ⟨_, univ.erase v0, rfl, Or.inr (by simp)⟩
  have hmem : 2 ∈ M := by rw [← hconn, heq]; exact Nat.sInf_mem hinh
  obtain ⟨S, hScard, hbad | hfull⟩ := hmem
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hScard
    have hnot_sub_conn (T : Finset V) (hT : T.card < 2) : (G.induce ((T : Set V)ᶜ)).Connected := by
      by_contra hnc
      have : T.card ∈ M := ⟨T, rfl, Or.inl hnc⟩
      have hle : G.vertexConnectivity ≤ T.card := by rw [heq]; exact Nat.sInf_le this
      omega
    have hsurv : ∃ u : V, u ∉ ({p, q} : Finset V) := by
      by_contra! hall
      have : ({p, q} : Finset V) = univ := eq_univ_iff_forall.mpr hall
      have h2 := card_pair hpq
      rw [this, card_univ] at h2; omega
    obtain ⟨u0, hu0⟩ := hsurv
    have hne_ind : Nonempty ({x : V // x ∈ (({p, q} : Finset V) : Set V)ᶜ}) := ⟨⟨u0, hu0⟩⟩
    have hnot_all : ∃ v0 : {x : V // x ∈ (({p, q} : Finset V) : Set V)ᶜ},
        ¬(G.induce (({p, q} : Finset V) : Set V)ᶜ).Reachable ⟨u0, hu0⟩ v0 := by
      by_contra! hall
      apply hbad
      refine ⟨fun x y => (hall x).symm.trans (hall y)⟩
    obtain ⟨⟨v1, hv1⟩, hnr⟩ := hnot_all
    let A := univ.filter (fun x => ∃ hx : x ∉ ({p, q} : Finset V),
      (G.induce (({p, q} : Finset V) : Set V)ᶜ).Reachable ⟨u0, hu0⟩ ⟨x, hx⟩)
    let B := (univ \ ({p, q} : Finset V)) \ A
    have hAne : A.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ _, hu0, Reachable.refl _⟩⟩
    have hBne : B.Nonempty := by
      refine ⟨v1, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv1⟩, ?_⟩⟩
      intro hmemA
      obtain ⟨_, hreach⟩ := (mem_filter.mp hmemA).2
      exact hnr hreach
    have hAB : Disjoint A B := disjoint_sdiff_self_right
    have hpA : p ∉ A := by intro h; obtain ⟨hp', _⟩ := (mem_filter.mp h).2; simp at hp'
    have hqA : q ∉ A := by intro h; obtain ⟨hq', _⟩ := (mem_filter.mp h).2; simp at hq'
    have hpB : p ∉ B := by intro h; have := (mem_sdiff.mp (mem_sdiff.mp h).1).2; simp at this
    have hqB : q ∉ B := by intro h; have := (mem_sdiff.mp (mem_sdiff.mp h).1).2; simp at this
    have hcover (x : V) : x ∈ A ∨ x ∈ B ∨ x = p ∨ x = q := by
      by_cases hxS : x ∈ ({p, q} : Finset V)
      · simp only [mem_insert, mem_singleton] at hxS
        rcases hxS with rfl | rfl <;> tauto
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxS⟩, hxA⟩))
    have hno (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) (hadj : G.Adj u v) : False := by
      obtain ⟨huS, hru⟩ := (mem_filter.mp hu).2
      have hvS : v ∉ ({p, q} : Finset V) := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
      have hvnA : v ∉ A := (mem_sdiff.mp hv).2
      have hstep : (G.induce (({p, q} : Finset V) : Set V)ᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
      exact hvnA (mem_filter.mpr ⟨mem_univ _, hvS, hru.trans hstep.reachable⟩)
    have hadj_side (X Y : Finset V) (r s : V)
        (hXne : X.Nonempty) (hYne : Y.Nonempty)
        (hXY : Disjoint X Y) (hsX : s ∉ X) (hsY : s ∉ Y)
        (hcov : ∀ x, x ∈ X ∨ x ∈ Y ∨ x = r ∨ x = s)
        (hno' : ∀ u ∈ X, ∀ v ∈ Y, ¬G.Adj u v) : ∃ x ∈ X, G.Adj r x := by
      by_contra! hnone
      have hcs := hnot_sub_conn {s} (by simp)
      obtain ⟨x0, hx0⟩ := hXne
      obtain ⟨y0, hy0⟩ := hYne
      have hx0s : x0 ∉ ({s} : Finset V) := by simp; intro h; subst h; exact hsX hx0
      have hy0s : y0 ∉ ({s} : Finset V) := by simp; intro h; subst h; exact hsY hy0
      obtain ⟨w⟩ := hcs ⟨x0, hx0s⟩ ⟨y0, hy0s⟩
      have hexit : ∀ {a b : {z : V // z ∈ (({s} : Finset V) : Set V)ᶜ}}
          (p : (G.induce (({s} : Finset V) : Set V)ᶜ).Walk a b),
          a.1 ∈ X → b.1 ∉ X → False := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact hb ha
        | cons he tail ih =>
          rename_i u v c
          intro hu hc'
          by_cases hv : v.1 ∈ X
          · exact ih hv hc'
          · rcases hcov v.1 with hX | hY | hr | hs'
            · exact hv hX
            · exact hno' u.1 hu v.1 hY he
            · exact hnone u.1 hu (hr ▸ he.symm)
            · have hv2 : v.1 ∉ ({s} : Finset V) := v.2
              simp [hs'] at hv2
      exact hexit w hx0 (fun h => Finset.disjoint_left.mp hXY h hy0)
    have hpA' := hadj_side A B p q hAne hBne hAB hqA hqB hcover hno
    have hqA' := hadj_side A B q p hAne hBne hAB hpA hpB
      (fun x => by rcases hcover x with h | h | h | h <;> tauto) hno
    have hpB' := hadj_side B A p q hBne hAne hAB.symm hqB hqA
      (fun x => by rcases hcover x with h | h | h | h <;> tauto)
      (fun u hu v hv ha => hno v hv u hu ha.symm)
    have hqB' := hadj_side B A q p hBne hAne hAB.symm hpB hpA
      (fun x => by rcases hcover x with h | h | h | h <;> tauto)
      (fun u hu v hv ha => hno v hv u hu ha.symm)
    exact ⟨A, B, p, q, ⟨hpq, hAne, hBne, hAB, hpA, hqA, hpB, hqB, hcover, hno, hpA', hqA', hpB', hqB'⟩⟩
  · omega

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma walk_hits_cut {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (w : G.Walk u v) :
    p ∈ w.support ∨ q ∈ w.support := by
  induction w with
  | nil => exact False.elim (Finset.disjoint_left.mp tc.hAB hu hv)
  | cons he tail ih =>
    rename_i x y z
    by_cases hyA : y ∈ A
    · rcases ih hyA hv with hp | hq
      · exact Or.inl (List.mem_cons_of_mem _ hp)
      · exact Or.inr (List.mem_cons_of_mem _ hq)
    · rcases tc.hcover y with hA | hB | rfl | rfl
      · exact False.elim (hyA hA)
      · exact False.elim (tc.hno x hu y hB he)
      · exact Or.inl (List.mem_cons_of_mem _ (Walk.start_mem_support tail))
      · exact Or.inr (List.mem_cons_of_mem _ (Walk.start_mem_support tail))

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma TwoCut.cut_dist (hc : G.Connected) {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    G.dist u v = min (G.dist p u + G.dist p v) (G.dist q u + G.dist q v) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · have := hc.dist_triangle (u := u) (v := p) (w := v); rw [SimpleGraph.dist_comm (u := u) (v := p)] at this; exact this
    · have := hc.dist_triangle (u := u) (v := q) (w := v); rw [SimpleGraph.dist_comm (u := u) (v := q)] at this; exact this
  · obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
    have hsplit (c : V) (hcw : c ∈ w.support) : G.dist c u + G.dist c v ≤ G.dist u v := by
      have h1 := G.dist_le (w.takeUntil c hcw)
      have h2 := G.dist_le (w.dropUntil c hcw)
      have hlen : (w.takeUntil c hcw).length + (w.dropUntil c hcw).length = w.length := by
        rw [← Walk.length_append, Walk.take_spec]
      rw [SimpleGraph.dist_comm (u := c) (v := u)]
      omega
    rcases walk_hits_cut tc hu hv w with hp | hq
    · exact (min_le_left _ _).trans (hsplit p hp)
    · exact (min_le_right _ _).trans (hsplit q hq)

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma TwoCut.dist_pos_A (hc : G.Connected) {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {u : V} (hu : u ∈ A) : 1 ≤ G.dist p u ∧ 1 ≤ G.dist q u := by
  constructor
  · by_contra! h
    have : G.dist p u = 0 := by omega
    exact tc.hpA ((hc.dist_eq_zero_iff.mp this) ▸ hu)
  · by_contra! h
    have : G.dist q u = 0 := by omega
    exact tc.hqA ((hc.dist_eq_zero_iff.mp this) ▸ hu)

omit [Nontrivial V] in
private lemma TwoCut.deg_le_side {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {u : V} (hu : u ∈ A) :
    G.degree u ≤ A.card - 1 + (if G.Adj p u then 1 else 0) + (if G.Adj q u then 1 else 0) := by
  let S : Finset V := (A.erase u) ∪ (if G.Adj p u then {p} else ∅) ∪ (if G.Adj q u then {q} else ∅)
  have hsub : G.neighborFinset u ⊆ S := by
    intro x hx
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hx
    have hne : x ≠ u := hadj.ne.symm
    dsimp only [S]
    simp only [mem_union, mem_erase]
    rcases tc.hcover x with hA | hB | rfl | rfl
    · exact Or.inl (Or.inl ⟨hne, hA⟩)
    · exact False.elim (tc.hno u hu x hB hadj)
    · left; right; rw [if_pos hadj.symm]; simp
    · right; rw [if_pos hadj.symm]; simp
  have h1 := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at h1
  have h2 : S.card ≤ (A.erase u).card + (if G.Adj p u then 1 else 0) + (if G.Adj q u then 1 else 0) := by
    dsimp only [S]
    have c1 := card_union_le ((A.erase u) ∪ (if G.Adj p u then {p} else ∅)) (if G.Adj q u then {q} else ∅)
    have c2 := card_union_le (A.erase u) (if G.Adj p u then {p} else ∅)
    have cp : (if G.Adj p u then ({p} : Finset V) else ∅).card = if G.Adj p u then 1 else 0 := by split_ifs <;> simp
    have cq : (if G.Adj q u then ({q} : Finset V) else ∅).card = if G.Adj q u then 1 else 0 := by split_ifs <;> simp
    omega
  rw [card_erase_of_mem hu] at h2
  omega

private lemma TwoCut.side_card_ge (hmin : 3 ≤ G.minDegree) {A B : Finset V} {p q : V}
    (tc : TwoCut G A B p q) : G.secondSmallestDegree - 1 ≤ A.card := by
  have hdeg (u : V) (hu : u ∈ A) : G.degree u ≤ A.card + 1 := by
    have := tc.deg_le_side hu
    have hpos : 1 ≤ A.card := card_pos.mpr ⟨u, hu⟩
    split_ifs at this <;> omega
  have htwo : 2 ≤ A.card := by
    obtain ⟨u, hu⟩ := tc.hAne
    have hm : 3 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
    have := hdeg u hu
    omega
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  rcases degree_pair (G := G) u v hne with h | h
  · have := hdeg u hu; omega
  · have := hdeg v hv; omega

end TwoCutSetup

section ParityCore

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def fval (G : SimpleGraph V) (p q u : V) : ℤ :=
  (G.dist p u : ℤ) - (G.dist q u : ℤ)

omit [Nontrivial V] in
private lemma even_cross_of_sum_le (hc : G.Connected) {A B : Finset V} {p q : V}
    (tc : TwoCut G A B p q) {u : V} (hu : u ∈ A) {v : V} (hv : v ∈ B)
    (hle : fval G p q u + fval G p q v ≤ 0)
    (hpar : Even (G.dist p u + G.dist p v)) : v ∈ evenOther G u := by
  have hd := tc.cut_dist hc hu hv
  have hmin : G.dist p u + G.dist p v ≤ G.dist q u + G.dist q v := by
    unfold fval at hle; omega
  rw [min_eq_left hmin] at hd
  refine mem_filter.mpr ⟨mem_univ _, ?_, hd ▸ hpar⟩
  intro h; subst h; exact Finset.disjoint_left.mp tc.hAB hu hv

omit [Nontrivial V] in
private lemma even_cross_of_sum_ge (hc : G.Connected) {A B : Finset V} {p q : V}
    (tc : TwoCut G A B p q) {u : V} (hu : u ∈ A) {v : V} (hv : v ∈ B)
    (hge : 0 ≤ fval G p q u + fval G p q v)
    (hpar : Even (G.dist q u + G.dist q v)) : v ∈ evenOther G u := by
  have hd := tc.cut_dist hc hu hv
  have hmin : G.dist q u + G.dist q v ≤ G.dist p u + G.dist p v := by
    unfold fval at hge; omega
  rw [min_eq_right hmin] at hd
  refine mem_filter.mpr ⟨mem_univ _, ?_, hd ▸ hpar⟩
  intro h; subst h; exact Finset.disjoint_left.mp tc.hAB hu hv

omit [Nontrivial V] in
private lemma even_cross_same_par (hc : G.Connected) {A B : Finset V} {p q : V}
    (tc : TwoCut G A B p q) {u : V} (hu : u ∈ A) {v : V} (hv : v ∈ B)
    (hp : Even (G.dist p u + G.dist p v)) (hq : Even (G.dist q u + G.dist q v)) :
    v ∈ evenOther G u := by
  by_cases h : fval G p q u + fval G p q v ≤ 0
  · exact even_cross_of_sum_le hc tc hu hv h hp
  · exact even_cross_of_sum_ge hc tc hu hv (by omega) hq

omit [DecidableEq V] [Nontrivial V] in
private lemma exists_extremal_A (hc : G.Connected) {A B : Finset V} {p q : V}
    (tc : TwoCut G A B p q) :
    ∃ x_p x_q : V, x_p ∈ A ∧ x_q ∈ A ∧
      Odd (G.dist p x_p) ∧ Odd (G.dist q x_q) ∧
      fval G p q x_p ≤ 0 ∧ 0 ≤ fval G p q x_q ∧
      (∀ u ∈ A, Odd (G.dist p u) → fval G p q x_p ≤ fval G p q u) ∧
      (∀ u ∈ A, Odd (G.dist q u) → fval G p q u ≤ fval G p q x_q) ∧
      (∀ u ∈ A, Even (G.dist p u) → fval G p q x_p ≤ fval G p q u) ∧
      (∀ u ∈ A, Even (G.dist q u) → fval G p q u ≤ fval G p q x_q) := by
  classical
  let Sp := A.filter (fun u => Odd (G.dist p u))
  let Sq := A.filter (fun u => Odd (G.dist q u))
  obtain ⟨ap, hapA, hap⟩ := tc.hp_adjA
  obtain ⟨aq, haqA, haq⟩ := tc.hq_adjA
  have hdp_ap : G.dist p ap = 1 := dist_eq_one_iff_adj.mpr hap
  have hdq_aq : G.dist q aq = 1 := dist_eq_one_iff_adj.mpr haq
  have hSp_ne : Sp.Nonempty := ⟨ap, mem_filter.mpr ⟨hapA, by rw [hdp_ap]; exact odd_one⟩⟩
  have hSq_ne : Sq.Nonempty := ⟨aq, mem_filter.mpr ⟨haqA, by rw [hdq_aq]; exact odd_one⟩⟩
  obtain ⟨xp, hxp, hxp_min⟩ := Finset.exists_min_image Sp (fval G p q) hSp_ne
  obtain ⟨xq, hxq, hxq_max⟩ := Finset.exists_max_image Sq (fval G p q) hSq_ne
  have hxpA : xp ∈ A := (mem_filter.mp hxp).1
  have hxp_odd : Odd (G.dist p xp) := (mem_filter.mp hxp).2
  have hxqA : xq ∈ A := (mem_filter.mp hxq).1
  have hxq_odd : Odd (G.dist q xq) := (mem_filter.mp hxq).2
  have hxp_le0 : fval G p q xp ≤ 0 := by
    have h1 := hxp_min ap (mem_filter.mpr ⟨hapA, by rw [hdp_ap]; exact odd_one⟩)
    have h2 := (tc.dist_pos_A hc hapA).2
    unfold fval at h1 ⊢; omega
  have hxq_ge0 : 0 ≤ fval G p q xq := by
    have h1 := hxq_max aq (mem_filter.mpr ⟨haqA, by rw [hdq_aq]; exact odd_one⟩)
    have h2 := (tc.dist_pos_A hc haqA).1
    unfold fval at h1 ⊢; omega
  have heven_p (u : V) (hu : u ∈ A) (he : Even (G.dist p u)) : fval G p q xp ≤ fval G p q u := by
    have hpos := (tc.dist_pos_A hc hu).1
    have hge2 : 2 ≤ G.dist p u := by obtain ⟨m, hm⟩ := he; omega
    obtain ⟨w, hdw, hwu⟩ := exists_pred hc (x := p) (z := u) (j := G.dist p u - 1) (by omega)
    have hodd_w : Odd (G.dist p w) := by obtain ⟨m, hm⟩ := he; rw [hdw]; exact ⟨m - 1, by omega⟩
    rcases tc.hcover w with hwA | hwB | hwp | hwq
    · have hm := hxp_min w (mem_filter.mpr ⟨hwA, hodd_w⟩)
      have hdiff := hwu.diff_dist_adj (u := q)
      unfold fval at hm ⊢; omega
    · exact False.elim (tc.hno u hu w hwB hwu.symm)
    · rw [hwp, SimpleGraph.dist_self] at hdw; omega
    · rw [hwq] at hwu
      have hdqu : G.dist q u = 1 := dist_eq_one_iff_adj.mpr hwu
      unfold fval at hxp_le0 ⊢; omega
  have heven_q (u : V) (hu : u ∈ A) (he : Even (G.dist q u)) : fval G p q u ≤ fval G p q xq := by
    have hpos := (tc.dist_pos_A hc hu).2
    have hge2 : 2 ≤ G.dist q u := by obtain ⟨m, hm⟩ := he; omega
    obtain ⟨w, hdw, hwu⟩ := exists_pred hc (x := q) (z := u) (j := G.dist q u - 1) (by omega)
    have hodd_w : Odd (G.dist q w) := by obtain ⟨m, hm⟩ := he; rw [hdw]; exact ⟨m - 1, by omega⟩
    rcases tc.hcover w with hwA | hwB | hwp | hwq
    · have hm := hxq_max w (mem_filter.mpr ⟨hwA, hodd_w⟩)
      have hdiff := hwu.diff_dist_adj (u := p)
      unfold fval at hm ⊢; omega
    · exact False.elim (tc.hno u hu w hwB hwu.symm)
    · rw [hwp] at hwu
      have hdpu : G.dist p u = 1 := dist_eq_one_iff_adj.mpr hwu
      unfold fval at hxq_ge0 ⊢; omega
    · rw [hwq, SimpleGraph.dist_self] at hdw; omega
  exact ⟨xp, xq, hxpA, hxqA, hxp_odd, hxq_odd, hxp_le0, hxq_ge0,
    fun u hu ho => hxp_min u (mem_filter.mpr ⟨hu, ho⟩),
    fun u hu ho => hxq_max u (mem_filter.mpr ⟨hu, ho⟩),
    heven_p, heven_q⟩

private structure OrientedCut (G : SimpleGraph V) (A B : Finset V) (p q xp xq yp yq : V) : Prop where
  tc : TwoCut G A B p q
  hxpA : xp ∈ A
  hxqA : xq ∈ A
  hypB : yp ∈ B
  hyqB : yq ∈ B
  hxp_o : Odd (G.dist p xp)
  hxq_o : Odd (G.dist q xq)
  hyp_o : Odd (G.dist p yp)
  hyq_o : Odd (G.dist q yq)
  hxp0 : fval G p q xp ≤ 0
  hxq0 : 0 ≤ fval G p q xq
  hyp0 : fval G p q yp ≤ 0
  hyq0 : 0 ≤ fval G p q yq
  hApo : ∀ u ∈ A, Odd (G.dist p u) → fval G p q xp ≤ fval G p q u
  hAqo : ∀ u ∈ A, Odd (G.dist q u) → fval G p q u ≤ fval G p q xq
  hApe : ∀ u ∈ A, Even (G.dist p u) → fval G p q xp ≤ fval G p q u
  hAqe : ∀ u ∈ A, Even (G.dist q u) → fval G p q u ≤ fval G p q xq
  hBpo : ∀ v ∈ B, Odd (G.dist p v) → fval G p q yp ≤ fval G p q v
  hBqo : ∀ v ∈ B, Odd (G.dist q v) → fval G p q v ≤ fval G p q yq
  hBpe : ∀ v ∈ B, Even (G.dist p v) → fval G p q yp ≤ fval G p q v
  hBqe : ∀ v ∈ B, Even (G.dist q v) → fval G p q v ≤ fval G p q yq
  hS1 : fval G p q xp + fval G p q yq < 0
  hS2 : 0 < fval G p q xq + fval G p q yp

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma OrientedCut.flipPQ {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq) :
    OrientedCut G A B q p xq xp yq yp := by
  have hf (u : V) : fval G q p u = -fval G p q u := by unfold fval; omega
  refine ⟨oc.tc.flipPQ, oc.hxqA, oc.hxpA, oc.hyqB, oc.hypB,
    oc.hxq_o, oc.hxp_o, oc.hyq_o, oc.hyp_o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro u hu h
    try have := oc.hApo u hu h
    try have := oc.hAqo u hu h
    try have := oc.hApe u hu h
    try have := oc.hAqe u hu h
    try have := oc.hBpo u hu h
    try have := oc.hBqo u hu h
    try have := oc.hBpe u hu h
    try have := oc.hBqe u hu h
    simp only [hf]
    linarith [oc.hxp0, oc.hxq0, oc.hyp0, oc.hyq0, oc.hS1, oc.hS2]

omit [Nontrivial V] in
private lemma sign_trichotomy (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hbig : 3 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    ∃ A' B' : Finset V, ∃ xp xq yp yq : V, OrientedCut G A' B' p q xp xq yp yq := by
  obtain ⟨xp, xq, hxpA, hxqA, hxp_o, hxq_o, hxp0, hxq0, hApo, hAqo, hApe, hAqe⟩ :=
    exists_extremal_A hc tc
  obtain ⟨yp, yq, hypB, hyqB, hyp_o, hyq_o, hyp0, hyq0, hBpo, hBqo, hBpe, hBqe⟩ :=
    exists_extremal_A hc tc.swap
  have hABcard : (A ∪ B).card + 2 = Fintype.card V := by
    rw [card_union_of_disjoint tc.hAB]; exact tc.card_sum
  have hS1 : fval G p q xp + fval G p q yq ≤ 0 ∧ fval G p q xq + fval G p q yp ≤ 0 → False := by
    rintro ⟨h1, h2⟩
    have hsub : A ∪ B ⊆ evenOther G p ∪ evenOther G xp ∪ evenOther G yp := by
      intro w hw
      simp only [mem_union]
      by_cases hpe : Even (G.dist p w)
      · left; left
        refine mem_filter.mpr ⟨mem_univ _, ?_, hpe⟩
        intro he; subst he
        rcases mem_union.mp hw with hA | hB
        · exact tc.hpA hA
        · exact tc.hpB hB
      · have hpo : Odd (G.dist p w) := Nat.not_even_iff_odd.mp hpe
        rcases mem_union.mp hw with hA | hB
        · right
          have hle : fval G p q w ≤ fval G p q xq := by
            by_cases hqe : Even (G.dist q w)
            · exact hAqe w hA hqe
            · exact hAqo w hA (Nat.not_even_iff_odd.mp hqe)
          exact even_cross_of_sum_le hc tc.swap hypB hA (by omega) (Odd.add_odd hyp_o hpo)
        · left; right
          have hle : fval G p q w ≤ fval G p q yq := by
            by_cases hqe : Even (G.dist q w)
            · exact hBqe w hB hqe
            · exact hBqo w hB (Nat.not_even_iff_odd.mp hqe)
          exact even_cross_of_sum_le hc tc hxpA hB (by omega) (Odd.add_odd hxp_o hpo)
    have h1' := card_le_card hsub
    have h2' := (card_union_le (evenOther G p ∪ evenOther G xp) (evenOther G yp)).trans
      (Nat.add_le_add_right (card_union_le (evenOther G p) (evenOther G xp)) _)
    have hp' := card_evenOther_le hb p
    have hxp' := card_evenOther_le hb xp
    have hyp' := card_evenOther_le hb yp
    omega
  have hS2 : 0 ≤ fval G p q xp + fval G p q yq ∧ 0 ≤ fval G p q xq + fval G p q yp → False := by
    rintro ⟨h1, h2⟩
    have hsub : A ∪ B ⊆ evenOther G q ∪ evenOther G xq ∪ evenOther G yq := by
      intro w hw
      simp only [mem_union]
      by_cases hqe : Even (G.dist q w)
      · left; left
        refine mem_filter.mpr ⟨mem_univ _, ?_, hqe⟩
        intro he; subst he
        rcases mem_union.mp hw with hA | hB
        · exact tc.hqA hA
        · exact tc.hqB hB
      · have hqo : Odd (G.dist q w) := Nat.not_even_iff_odd.mp hqe
        rcases mem_union.mp hw with hA | hB
        · right
          have hge : fval G p q xp ≤ fval G p q w := by
            by_cases hpe : Even (G.dist p w)
            · exact hApe w hA hpe
            · exact hApo w hA (Nat.not_even_iff_odd.mp hpe)
          exact even_cross_of_sum_ge hc tc.swap hyqB hA (by omega) (Odd.add_odd hyq_o hqo)
        · left; right
          have hge : fval G p q yp ≤ fval G p q w := by
            by_cases hpe : Even (G.dist p w)
            · exact hBpe w hB hpe
            · exact hBpo w hB (Nat.not_even_iff_odd.mp hpe)
          exact even_cross_of_sum_ge hc tc hxqA hB (by omega) (Odd.add_odd hxq_o hqo)
    have h1' := card_le_card hsub
    have h2' := (card_union_le (evenOther G q ∪ evenOther G xq) (evenOther G yq)).trans
      (Nat.add_le_add_right (card_union_le (evenOther G q) (evenOther G xq)) _)
    have hq' := card_evenOther_le hb q
    have hxq' := card_evenOther_le hb xq
    have hyq' := card_evenOther_le hb yq
    omega
  by_cases hcase : fval G p q xp + fval G p q yq < 0
  · have h2 : 0 < fval G p q xq + fval G p q yp := by
      by_contra! hle; exact hS1 ⟨hcase.le, hle⟩
    exact ⟨A, B, xp, xq, yp, yq,
      ⟨tc, hxpA, hxqA, hypB, hyqB, hxp_o, hxq_o, hyp_o, hyq_o,
       hxp0, hxq0, hyp0, hyq0, hApo, hAqo, hApe, hAqe, hBpo, hBqo, hBpe, hBqe, hcase, h2⟩⟩
  · have hge : 0 ≤ fval G p q xp + fval G p q yq := by omega
    have h2 : fval G p q xq + fval G p q yp < 0 := by
      by_contra! hge2; exact hS2 ⟨hge, hge2⟩
    have hgt : 0 < fval G p q xp + fval G p q yq := by
      by_contra! hle; exact hS1 ⟨hle, h2.le⟩
    exact ⟨B, A, yp, yq, xp, xq,
      ⟨tc.swap, hypB, hyqB, hxpA, hxqA, hyp_o, hyq_o, hxp_o, hxq_o,
       hyp0, hyq0, hxp0, hxq0, hBpo, hBqo, hBpe, hBqe, hApo, hAqo, hApe, hAqe,
       by omega, by omega⟩⟩

end ParityCore

section MiracleBound

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma layer_three_quarter_bound (hc : G.Connected) (p : V) (P L2 W : Finset V) (r : ℕ)
    (hP : ∀ z ∈ P, G.dist p z = 1)
    (hL2 : ∀ u ∈ L2, G.dist p u = 2)
    (hW : ∀ v ∈ W, G.dist p v = 3)
    (hpath : ∀ v ∈ W, ∃ z ∈ P, ∃ u ∈ L2, G.Adj z u ∧ G.Adj u v)
    (hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u)
    (hcap : ∀ z ∈ P, (evenOther G z ∩ (P ∪ L2 ∪ W)).card ≤ r) :
    W.card ≤ if r = 0 then 0 else (r + 1) * (r + 1) / 4 := by
  classical
  have hdisPL2 : Disjoint P L2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; have := hP x hx1; have := hL2 x hx2; omega
  have hdisPW : Disjoint P W := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; have := hP x hx1; have := hW x hx2; omega
  have hdisL2W : Disjoint L2 W := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; have := hL2 x hx1; have := hW x hx2; omega
  have hne_adj_PW (z : V) (hz : z ∈ P) (v : V) (hv : v ∈ W) : z ≠ v ∧ ¬G.Adj z v := by
    have h1 := hP z hz; have h2 := hW v hv
    constructor
    · intro he; subst he; omega
    · intro ha; have := ha.diff_dist_adj (u := p); omega
  by_cases hWe : W = ∅
  · subst hWe; simp
  have hWne : W.Nonempty := nonempty_iff_ne_empty.mpr hWe
  obtain ⟨v0, hv0⟩ := hWne
  obtain ⟨zinit, hzinit, _, _, _, _⟩ := hpath v0 hv0
  have hPne : P.Nonempty := ⟨zinit, hzinit⟩
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image P (fun z => (evenOther G z ∩ W).card) hPne
  let M := (evenOther G z0 ∩ W).card
  have hMle : M ≤ r := by
    calc M ≤ (evenOther G z0 ∩ (P ∪ L2 ∪ W)).card := card_le_card (by
          intro x hx; simp only [mem_inter, mem_union] at hx ⊢; exact ⟨hx.1, Or.inr hx.2⟩)
      _ ≤ r := hcap z0 hz0
  have hMpos : 1 ≤ M := by
    obtain ⟨z1, hz1, u1, hu1, hzu, huv⟩ := hpath v0 hv0
    have hna := hne_adj_PW z1 hz1 v0 hv0
    have hv0m : v0 ∈ evenOther G z1 ∩ W := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hna.1.symm, by rw [dist_two_of_common hc hzu huv hna.1 hna.2]; exact even_two⟩, hv0⟩
    have h1 : 1 ≤ (evenOther G z1 ∩ W).card := card_pos.mpr ⟨v0, hv0m⟩
    exact h1.trans (hmax z1 hz1)
  have hrpos : r ≠ 0 := by omega
  rw [if_neg hrpos]
  let EP := evenOther G z0 ∩ P
  let EL := evenOther G z0 ∩ L2
  let EW := evenOther G z0 ∩ W
  have hsum_le : M + EP.card + EL.card ≤ r := by
    have h1 : EW ∪ EP ∪ EL = evenOther G z0 ∩ (P ∪ L2 ∪ W) := by
      ext x; simp only [EW, EP, EL, mem_union, mem_inter]; tauto
    have hd1 : Disjoint EW EP := Disjoint.mono inter_subset_right inter_subset_right hdisPW.symm
    have hd2 : Disjoint (EW ∪ EP) EL := by
      rw [disjoint_union_left]
      exact ⟨Disjoint.mono inter_subset_right inter_subset_right hdisL2W.symm,
             Disjoint.mono inter_subset_right inter_subset_right hdisPL2⟩
    have hc' : M + EP.card + EL.card = (EW ∪ EP ∪ EL).card := by
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    rw [hc', h1]
    exact hcap z0 hz0
  choose predL hpredL_mem hpredL_adj using hL2_pred
  let F_L (u : V) : Finset V := if hu : u ∈ L2 then evenOther G (predL u hu) ∩ W else ∅
  have hcover : W ⊆ EW ∪ (EP.biUnion (fun z => evenOther G z ∩ W)) ∪ (EL.biUnion F_L) := by
    intro v hv
    simp only [mem_union, mem_biUnion]
    by_cases hvE : v ∈ EW
    · exact Or.inl (Or.inl hvE)
    · obtain ⟨zv, hzvP, uv, huvL, hzu, huv⟩ := hpath v hv
      have hz0_nadj_uv : ¬G.Adj z0 uv := by
        intro ha
        have hna := hne_adj_PW z0 hz0 v hv
        apply hvE
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hna.1.symm,
          by rw [dist_two_of_common hc ha huv hna.1 hna.2]; exact even_two⟩, hv⟩
      have hzv_ne : zv ≠ z0 := by intro h; subst h; exact hz0_nadj_uv hzu
      by_cases hadjz : G.Adj z0 zv
      · right
        refine ⟨uv, ?_, ?_⟩
        · have huv_ne : uv ≠ z0 := by
            intro h; have h1 := hP z0 hz0; rw [← h] at h1; have h2 := hL2 uv huvL; omega
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv_ne,
            by rw [dist_two_of_common hc hadjz hzu huv_ne.symm hz0_nadj_uv]; exact even_two⟩, huvL⟩
        · dsimp only [F_L]
          rw [dif_pos huvL]
          have hna := hne_adj_PW (predL uv huvL) (hpredL_mem uv huvL) v hv
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hna.1.symm,
            by rw [dist_two_of_common hc (hpredL_adj uv huvL) huv hna.1 hna.2]; exact even_two⟩, hv⟩
      · left; right
        refine ⟨zv, ?_, ?_⟩
        · have hp0 : G.Adj z0 p := (dist_eq_one_iff_adj.mp (hP z0 hz0)).symm
          have hpv : G.Adj p zv := dist_eq_one_iff_adj.mp (hP zv hzvP)
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzv_ne,
            by rw [dist_two_of_common hc hp0 hpv hzv_ne.symm hadjz]; exact even_two⟩, hzvP⟩
        · have hna := hne_adj_PW zv hzvP v hv
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hna.1.symm,
            by rw [dist_two_of_common hc hzu huv hna.1 hna.2]; exact even_two⟩, hv⟩
  have h1 := card_le_card hcover
  have h2 := (card_union_le (EW ∪ EP.biUnion (fun z => evenOther G z ∩ W)) (EL.biUnion F_L)).trans
    (Nat.add_le_add_right (card_union_le EW (EP.biUnion (fun z => evenOther G z ∩ W))) _)
  have h3 : (EP.biUnion (fun z => evenOther G z ∩ W)).card ≤ EP.card * M := by
    calc (EP.biUnion (fun z => evenOther G z ∩ W)).card
        ≤ ∑ z ∈ EP, (evenOther G z ∩ W).card := card_biUnion_le
      _ ≤ ∑ _z ∈ EP, M := sum_le_sum (fun z hz => hmax z (mem_inter.mp hz).2)
      _ = EP.card * M := by simp
  have h4 : (EL.biUnion F_L).card ≤ EL.card * M := by
    calc (EL.biUnion F_L).card
        ≤ ∑ u ∈ EL, (F_L u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ EL, M := sum_le_sum (fun u hu => by
          have huL : u ∈ L2 := (mem_inter.mp hu).2
          dsimp only [F_L]; rw [dif_pos huL]
          exact hmax (predL u huL) (hpredL_mem u huL))
      _ = EL.card * M := by simp
  have h5 : W.card ≤ M * (r + 1 - M) := by
    have hEW : EW.card = M := rfl
    have h6 : W.card ≤ M + EP.card * M + EL.card * M := by omega
    have h7 : M + EP.card * M + EL.card * M = M * (1 + EP.card + EL.card) := by ring
    have h8 : 1 + EP.card + EL.card ≤ r + 1 - M := by omega
    calc W.card ≤ M * (1 + EP.card + EL.card) := by omega
      _ ≤ M * (r + 1 - M) := Nat.mul_le_mul_left M h8
  have hquad : 4 * (M * (r + 1 - M)) ≤ (r + 1) * (r + 1) := by
    have hle' : M ≤ r + 1 := by omega
    zify [hle']
    nlinarith [sq_nonneg ((2 : ℤ) * M - (r + 1))]
  have hdiv : M * (r + 1 - M) ≤ (r + 1) * (r + 1) / 4 := by omega
  exact h5.trans hdiv

end MiracleBound
section Branch3B

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def pEE (G : SimpleGraph V) (p q : V) (S : Finset V) : Finset V :=
  S.filter (fun u => Even (G.dist p u) ∧ Even (G.dist q u))
private noncomputable def pEO (G : SimpleGraph V) (p q : V) (S : Finset V) : Finset V :=
  S.filter (fun u => Even (G.dist p u) ∧ Odd (G.dist q u))
private noncomputable def pOE (G : SimpleGraph V) (p q : V) (S : Finset V) : Finset V :=
  S.filter (fun u => Odd (G.dist p u) ∧ Even (G.dist q u))
private noncomputable def pOO (G : SimpleGraph V) (p q : V) (S : Finset V) : Finset V :=
  S.filter (fun u => Odd (G.dist p u) ∧ Odd (G.dist q u))

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
private lemma card_parity_partition (p q : V) (S : Finset V) :
    (pEE G p q S).card + (pEO G p q S).card + (pOE G p q S).card + (pOO G p q S).card = S.card := by
  classical
  have h1 : (pEE G p q S).card + (pEO G p q S).card = (S.filter (fun u => Even (G.dist p u))).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [pEE, pEO, mem_union, mem_filter]
      constructor
      · rintro (⟨hu, hp, _⟩ | ⟨hu, hp, _⟩) <;> exact ⟨hu, hp⟩
      · rintro ⟨hu, hp⟩
        by_cases hq : Even (G.dist q u)
        · exact Or.inl ⟨hu, hp, hq⟩
        · exact Or.inr ⟨hu, hp, Nat.not_even_iff_odd.mp hq⟩
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have h2 : (pOE G p q S).card + (pOO G p q S).card = (S.filter (fun u => Odd (G.dist p u))).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [pOE, pOO, mem_union, mem_filter]
      constructor
      · rintro (⟨hu, hp, _⟩ | ⟨hu, hp, _⟩) <;> exact ⟨hu, hp⟩
      · rintro ⟨hu, hp⟩
        by_cases hq : Even (G.dist q u)
        · exact Or.inl ⟨hu, hp, hq⟩
        · exact Or.inr ⟨hu, hp, Nat.not_even_iff_odd.mp hq⟩
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have h3 : (S.filter (fun u => Even (G.dist p u))).card + (S.filter (fun u => Odd (G.dist p u))).card = S.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        by_cases hp : Even (G.dist p u)
        · exact Or.inl ⟨hu, hp⟩
        · exact Or.inr ⟨hu, Nat.not_even_iff_odd.mp hp⟩
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2) (mem_filter.mp h1).2
  omega

omit [Nontrivial V] in
private lemma evenOther_p_bound (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    (pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + (pEO G p q B).card +
      (if Even (G.dist p q) then 1 else 0) ≤ G.secondSmallestDegree := by
  classical
  let E1 := pEE G p q A ∪ pEO G p q A
  let E2 := pEE G p q B ∪ pEO G p q B
  let Eq : Finset V := if Even (G.dist p q) then {q} else ∅
  have hdA : Disjoint (pEE G p q A) (pEO G p q A) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have hdB : Disjoint (pEE G p q B) (pEO G p q B) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have hd12 : Disjoint E1 E2 :=
    Disjoint.mono (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _)) tc.hAB
  have hdq : Disjoint (E1 ∪ E2) Eq := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    dsimp only [Eq] at hx2; split_ifs at hx2 with he
    · simp only [mem_singleton] at hx2; subst hx2
      rcases mem_union.mp hx1 with h1 | h2
      · rcases mem_union.mp h1 with h | h <;> exact tc.hqA (mem_filter.mp h).1
      · rcases mem_union.mp h2 with h | h <;> exact tc.hqB (mem_filter.mp h).1
    · simp at hx2
  have hsub : E1 ∪ E2 ∪ Eq ⊆ evenOther G p := by
    intro x hx
    simp only [evenOther, mem_filter, mem_univ, true_and]
    rcases mem_union.mp hx with h12 | hq
    · rcases mem_union.mp h12 with h1 | h2
      · rcases mem_union.mp h1 with h | h
        · exact ⟨fun he => tc.hpA (he ▸ (mem_filter.mp h).1), (mem_filter.mp h).2.1⟩
        · exact ⟨fun he => tc.hpA (he ▸ (mem_filter.mp h).1), (mem_filter.mp h).2.1⟩
      · rcases mem_union.mp h2 with h | h
        · exact ⟨fun he => tc.hpB (he ▸ (mem_filter.mp h).1), (mem_filter.mp h).2.1⟩
        · exact ⟨fun he => tc.hpB (he ▸ (mem_filter.mp h).1), (mem_filter.mp h).2.1⟩
    · dsimp only [Eq] at hq; split_ifs at hq with he
      · simp only [mem_singleton] at hq; subst hq; exact ⟨tc.hpq.symm, he⟩
      · simp at hq
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdq, card_union_of_disjoint hd12,
      card_union_of_disjoint hdA, card_union_of_disjoint hdB] at hcard
  have hqcard : Eq.card = if Even (G.dist p q) then 1 else 0 := by dsimp only [Eq]; split_ifs <;> simp
  rw [hqcard] at hcard
  have := hcard.trans (card_evenOther_le hb p)
  omega

omit [Nontrivial V] in
private lemma evenOther_q_bound (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q) :
    (pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + (pOE G p q B).card +
      (if Even (G.dist p q) then 1 else 0) ≤ G.secondSmallestDegree := by
  have h := evenOther_p_bound hb tc.flipPQ
  have h1 : (pEE G q p A).card = (pEE G p q A).card := by congr 1; ext u; simp only [pEE, mem_filter]; tauto
  have h2 : (pEO G q p A).card = (pOE G p q A).card := by congr 1; ext u; simp only [pEO, pOE, mem_filter]; tauto
  have h3 : (pEE G q p B).card = (pEE G p q B).card := by congr 1; ext u; simp only [pEE, mem_filter]; tauto
  have h4 : (pEO G q p B).card = (pOE G p q B).card := by congr 1; ext u; simp only [pEO, pOE, mem_filter]; tauto
  rw [h1, h2, h3, h4, SimpleGraph.dist_comm] at h
  exact h

omit [Nontrivial V] in
private lemma oriented_B_bounds (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq) :
    (pOE G p q B).card + (pOO G p q B).card ≤ G.secondSmallestDegree ∧
    (pEO G p q B).card + (pOO G p q B).card ≤ G.secondSmallestDegree := by
  constructor
  · have hdis : Disjoint (pOE G p q B) (pOO G p q B) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
    have hsub : pOE G p q B ∪ pOO G p q B ⊆ evenOther G xp := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · have hvB := (mem_filter.mp h).1
        have hpo := (mem_filter.mp h).2.1
        have hle := oc.hBqe v hvB (mem_filter.mp h).2.2
        exact even_cross_of_sum_le hc oc.tc oc.hxpA hvB (by linarith [oc.hS1]) (Odd.add_odd oc.hxp_o hpo)
      · have hvB := (mem_filter.mp h).1
        have hpo := (mem_filter.mp h).2.1
        have hle := oc.hBqo v hvB (mem_filter.mp h).2.2
        exact even_cross_of_sum_le hc oc.tc oc.hxpA hvB (by linarith [oc.hS1]) (Odd.add_odd oc.hxp_o hpo)
    calc (pOE G p q B).card + (pOO G p q B).card
        = (pOE G p q B ∪ pOO G p q B).card := (card_union_of_disjoint hdis).symm
      _ ≤ (evenOther G xp).card := card_le_card hsub
      _ ≤ G.secondSmallestDegree := card_evenOther_le hb xp
  · have hdis : Disjoint (pEO G p q B) (pOO G p q B) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
    have hsub : pEO G p q B ∪ pOO G p q B ⊆ evenOther G xq := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · have hvB := (mem_filter.mp h).1
        have hqo := (mem_filter.mp h).2.2
        have hge := oc.hBpe v hvB (mem_filter.mp h).2.1
        exact even_cross_of_sum_ge hc oc.tc oc.hxqA hvB (by linarith [oc.hS2]) (Odd.add_odd oc.hxq_o hqo)
      · have hvB := (mem_filter.mp h).1
        have hqo := (mem_filter.mp h).2.2
        have hge := oc.hBpo v hvB (mem_filter.mp h).2.1
        exact even_cross_of_sum_ge hc oc.tc oc.hxqA hvB (by linarith [oc.hS2]) (Odd.add_odd oc.hxq_o hqo)
    calc (pEO G p q B).card + (pOO G p q B).card
        = (pEO G p q B ∪ pOO G p q B).card := (card_union_of_disjoint hdis).symm
      _ ≤ (evenOther G xq).card := card_le_card hsub
      _ ≤ G.secondSmallestDegree := card_evenOther_le hb xq

private lemma branch_3B_ge2 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (y : V) (hy : y ∈ pOO G p q B) (hfy : 2 ≤ fval G p q y) : False := by
  classical
  let k := G.secondSmallestDegree
  have hyB : y ∈ B := (mem_filter.mp hy).1
  have hy_po : Odd (G.dist p y) := (mem_filter.mp hy).2.1
  have hy_qo : Odd (G.dist q y) := (mem_filter.mp hy).2.2
  have hdpy5 := dist_le_five hc hb p y
  have hdqy5 := dist_le_five hc hb q y
  have hdqxp5 := dist_le_five hc hb q xp
  have hfy_le : fval G p q y ≤ fval G p q yq := oc.hBqo y hyB hy_qo
  have hfxp : fval G p q xp ≤ -3 := by linarith [oc.hS1]
  have hdpxp_pos := (oc.tc.dist_pos_A hc oc.hxpA).1
  have hdpxp_eq1 : G.dist p xp = 1 := by
    unfold fval at hfxp; obtain ⟨m, hm⟩ := oc.hxp_o; omega
  have hdqxp_ge4 : 4 ≤ G.dist q xp := by unfold fval at hfxp; omega
  have hdpq_ge3 : 3 ≤ G.dist p q := by
    have := hc.dist_triangle (u := q) (v := p) (w := xp)
    rw [SimpleGraph.dist_comm (u := q) (v := p)] at this; omega
  have hdpy_eq3 : G.dist p y = 3 ∧ G.dist q y = 1 := by
    have hxy5 := dist_le_five hc hb xp y
    rw [oc.tc.cut_dist hc oc.hxpA hyB] at hxy5
    have hfxp_ge : -4 ≤ fval G p q xp := by unfold fval; omega
    have hfy_le3 : fval G p q y ≤ 3 := by linarith [hfy_le, oc.hS1, hfxp_ge]
    unfold fval at hfy hfy_le3
    obtain ⟨m1, hm1⟩ := hy_po; obtain ⟨m2, hm2⟩ := hy_qo
    omega
  obtain ⟨b2, hdb2, hb2y⟩ := exists_pred hc (x := p) (z := y) (j := 2) hdpy_eq3.1
  have hb2B : b2 ∈ B := by
    rcases oc.tc.hcover b2 with hA | hB | rfl | rfl
    · exact False.elim (oc.tc.hno b2 hA y hyB hb2y)
    · exact hB
    · rw [SimpleGraph.dist_self] at hdb2; omega
    · omega
  obtain ⟨b1, hdb1, hb1b2⟩ := exists_pred hc (x := p) (z := b2) (j := 1) hdb2
  have hb1B : b1 ∈ B := by
    rcases oc.tc.hcover b1 with hA | hB | rfl | rfl
    · exact False.elim (oc.tc.hno b1 hA b2 hb2B hb1b2)
    · exact hB
    · rw [SimpleGraph.dist_self] at hdb1; omega
    · omega
  have hb1_even : b1 ∈ evenOther G y := by
    have hne : y ≠ b1 := by intro h; subst h; omega
    have hna : ¬G.Adj y b1 := by intro ha; have := ha.diff_dist_adj (u := p); omega
    exact mem_filter.mpr ⟨mem_univ _, hne.symm,
      by rw [dist_two_of_common hc hb2y.symm hb1b2.symm hne hna]; exact even_two⟩
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  have hB_bd := oriented_B_bounds hc hb oc
  have hAoo_sub : pOO G p q A ⊆ evenOther G y := fun u hu =>
    even_cross_same_par hc oc.tc.swap hyB (mem_filter.mp hu).1
      (Odd.add_odd hy_po (mem_filter.mp hu).2.1) (Odd.add_odd hy_qo (mem_filter.mp hu).2.2)
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  have hVcard := oc.tc.card_sum
  let U := (pEO G p q A).filter (fun u => fval G p q u < -2)
  have hU_dist (u : V) (hu : u ∈ U) : G.dist p u = 2 ∧ G.dist q u = 5 ∧ G.dist u y = 5 := by
    have hu1 := mem_filter.mp hu
    have huA := (mem_filter.mp hu1.1).1
    have hu_pe := (mem_filter.mp hu1.1).2.1
    have hu_qo := (mem_filter.mp hu1.1).2.2
    have hpos := (oc.tc.dist_pos_A hc huA).1
    have h5 := dist_le_five hc hb q u
    have hlt := hu1.2
    unfold fval at hlt
    have h2 : G.dist p u = 2 ∧ G.dist q u = 5 := by
      obtain ⟨m1, hm1⟩ := hu_pe; obtain ⟨m2, hm2⟩ := hu_qo; omega
    have hduy : G.dist u y = 5 := by
      rw [oc.tc.cut_dist hc huA hyB, h2.1, h2.2, hdpy_eq3.1, hdpy_eq3.2]; decide
    exact ⟨h2.1, h2.2, hduy⟩
  have hU_le1 : U.card ≤ 1 := by
    by_cases hqdeg : k ≤ G.degree q
    · calc U.card ≤ (univ.filter (fun u => G.dist q u = 5)).card :=
            card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ _, (hU_dist u hu).2.1⟩)
        _ ≤ 1 := card_dist_five_le_one hc hb q hqdeg
    · have hUe : U = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u hu
        have huA := (mem_filter.mp (mem_filter.mp hu).1).1
        have huq : u ≠ q := fun h => oc.tc.hqA (h ▸ huA)
        have hyq : y ≠ q := fun h => oc.tc.hqB (h ▸ hyB)
        have hdu := degree_pair (G := G) u q huq
        have hdy := degree_pair (G := G) y q hyq
        have h5 := five_endpoints hc hb u y (hU_dist u hu).2.2
        omega
      rw [hUe]; simp
  let Aeo_in := pEO G p q A \ U
  have hAeo_in_sub : Aeo_in ⊆ evenOther G y := by
    intro u hu
    have hu1 := mem_sdiff.mp hu
    have huA := (mem_filter.mp hu1.1).1
    have hu_qo := (mem_filter.mp hu1.1).2.2
    have hge : -2 ≤ fval G p q u := by
      by_contra! hlt; exact hu1.2 (mem_filter.mpr ⟨hu1.1, hlt⟩)
    have hfy_eq : fval G p q y = 2 := by unfold fval; omega
    exact even_cross_of_sum_ge hc oc.tc.swap hyB huA (by omega) (Odd.add_odd hy_qo hu_qo)
  have hdis_oo_eo : Disjoint (pOO G p q A) Aeo_in := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp (mem_sdiff.mp h2).1).2.1
  have hb1_notA : b1 ∉ pOO G p q A ∪ Aeo_in := by
    intro h; rcases mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp h1).1 hb1B
    · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp (mem_sdiff.mp h2).1).1 hb1B
  have hAeo_in_card : Aeo_in.card = (pEO G p q A).card - U.card := card_sdiff_of_subset (filter_subset _ _)
  have hU_le_Aeo : U.card ≤ (pEO G p q A).card := card_le_card (filter_subset _ _)
  by_cases hxp4 : G.dist q xp = 4
  · have hxp_even : xp ∈ evenOther G y := by
      have hsum : fval G p q y + fval G p q xp ≤ 0 := by unfold fval; omega
      exact even_cross_of_sum_le hc oc.tc.swap hyB oc.hxpA hsum
        (by rw [hdpy_eq3.1, hdpxp_eq1]; exact even_four)
    have hxp_not1 : xp ∉ pOO G p q A ∪ Aeo_in := by
      intro h; rcases mem_union.mp h with h1 | h2
      · have := (mem_filter.mp h1).2.2; rw [hxp4] at this; exact (Nat.not_odd_iff_even.mpr even_four) this
      · have := (mem_filter.mp (mem_sdiff.mp h2).1).2.1; rw [hdpxp_eq1] at this; exact (Nat.not_even_iff_odd.mpr odd_one) this
    have hxp_ne_b1 : xp ≠ b1 := fun h => Finset.disjoint_left.mp oc.tc.hAB oc.hxpA (h ▸ hb1B)
    have hsub : insert xp (insert b1 (pOO G p q A ∪ Aeo_in)) ⊆ evenOther G y := by
      intro w hw; simp only [mem_insert, mem_union] at hw
      rcases hw with rfl | rfl | h1 | h2 <;> [exact hxp_even; exact hb1_even; exact hAoo_sub h1; exact hAeo_in_sub h2]
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hxp_ne_b1, hxp_not1]),
        card_insert_of_notMem hb1_notA, card_union_of_disjoint hdis_oo_eo] at hcard
    have hy_le := card_evenOther_le hb y
    omega
  · have hxp5 : G.dist q xp = 5 := by omega
    have hdpq4 : G.dist p q = 4 := by
      have h1 := hc.dist_triangle (u := q) (v := p) (w := xp)
      have h2 := hc.dist_triangle (u := p) (v := y) (w := q)
      rw [SimpleGraph.dist_comm (u := q) (v := p)] at h1
      rw [SimpleGraph.dist_comm (u := y) (v := q)] at h2
      omega
    have hev_pq : Even (G.dist p q) := by rw [hdpq4]; exact even_four
    rw [if_pos hev_pq] at hp_bd hq_bd
    have hsub : insert b1 (pOO G p q A ∪ Aeo_in) ⊆ evenOther G y := by
      intro w hw; simp only [mem_insert, mem_union] at hw
      rcases hw with rfl | h1 | h2 <;> [exact hb1_even; exact hAoo_sub h1; exact hAeo_in_sub h2]
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hb1_notA, card_union_of_disjoint hdis_oo_eo] at hcard
    have hy_le := card_evenOther_le hb y
    omega

private lemma branch_3B_no_B11 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hBne : (pOO G p q B).Nonempty)
    (hf0 : ∀ y ∈ pOO G p q B, fval G p q y = 0)
    (hno11 : ∀ y ∈ pOO G p q B, ¬(G.dist p y = 1 ∧ G.dist q y = 1)) : False := by
  classical
  let k := G.secondSmallestDegree
  have hy33 (y : V) (hy : y ∈ pOO G p q B) : G.dist p y = 3 ∧ G.dist q y = 3 := by
    have hyB := (mem_filter.mp hy).1
    have hpo := (mem_filter.mp hy).2.1
    have h0 := hf0 y hy
    have h5 := dist_le_five hc hb p y
    have hnot11 := hno11 y hy
    have hne5 : G.dist p y ≠ 5 := by
      intro h5'
      obtain ⟨a0, ha0⟩ := oc.tc.hAne
      have hpos := oc.tc.dist_pos_A hc ha0
      have hd5 := dist_le_five hc hb a0 y
      rw [oc.tc.cut_dist hc ha0 hyB] at hd5
      unfold fval at h0; omega
    unfold fval at h0
    obtain ⟨m, hm⟩ := hpo; omega
  have htwo_b (y : V) (hy : y ∈ pOO G p q B) :
      ∃ b1 b2 : V, b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧ b1 ∈ evenOther G y ∧ b2 ∈ evenOther G y := by
    have hyB := (mem_filter.mp hy).1
    have h33 := hy33 y hy
    obtain ⟨m1, hm1, hm1y⟩ := exists_pred hc (x := p) (z := y) (j := 2) h33.1
    have hm1B : m1 ∈ B := by
      rcases oc.tc.hcover m1 with hA | hB | rfl | rfl
      · exact False.elim (oc.tc.hno m1 hA y hyB hm1y)
      · exact hB
      · rw [SimpleGraph.dist_self] at hm1; omega
      · have := dist_eq_one_iff_adj.mpr hm1y; omega
    obtain ⟨b1, hb1, hb1m1⟩ := exists_pred hc (x := p) (z := m1) (j := 1) hm1
    have hb1B : b1 ∈ B := by
      rcases oc.tc.hcover b1 with hA | hB | hp | hq
      · exact False.elim (oc.tc.hno b1 hA m1 hm1B hb1m1)
      · exact hB
      · rw [hp, SimpleGraph.dist_self] at hb1; omega
      · rw [hq] at hb1m1
        have htri := hc.dist_triangle (u := q) (v := m1) (w := y)
        rw [dist_eq_one_iff_adj.mpr hb1m1, dist_eq_one_iff_adj.mpr hm1y] at htri; omega
    obtain ⟨m2, hm2, hm2y⟩ := exists_pred hc (x := q) (z := y) (j := 2) h33.2
    have hm2B : m2 ∈ B := by
      rcases oc.tc.hcover m2 with hA | hB | rfl | rfl
      · exact False.elim (oc.tc.hno m2 hA y hyB hm2y)
      · exact hB
      · have := dist_eq_one_iff_adj.mpr hm2y; omega
      · rw [SimpleGraph.dist_self] at hm2; omega
    obtain ⟨b2, hb2, hb2m2⟩ := exists_pred hc (x := q) (z := m2) (j := 1) hm2
    have hb2B : b2 ∈ B := by
      rcases oc.tc.hcover b2 with hA | hB | hp | hq
      · exact False.elim (oc.tc.hno b2 hA m2 hm2B hb2m2)
      · exact hB
      · rw [hp] at hb2m2
        have htri := hc.dist_triangle (u := p) (v := m2) (w := y)
        rw [dist_eq_one_iff_adj.mpr hb2m2, dist_eq_one_iff_adj.mpr hm2y] at htri; omega
      · rw [hq, SimpleGraph.dist_self] at hb2; omega
    have hne : b1 ≠ b2 := by
      intro he; subst he
      have hm : b1 ∈ pOO G p q B := mem_filter.mpr ⟨hb1B, by rw [hb1]; exact odd_one, by rw [hb2]; exact odd_one⟩
      exact hno11 b1 hm ⟨hb1, hb2⟩
    have he1 : b1 ∈ evenOther G y := by
      have hny : y ≠ b1 := fun h => by subst h; omega
      have hna : ¬G.Adj y b1 := fun ha => by have := ha.diff_dist_adj (u := p); omega
      exact mem_filter.mpr ⟨mem_univ _, hny.symm,
        by rw [dist_two_of_common hc hm1y.symm hb1m1.symm hny hna]; exact even_two⟩
    have he2 : b2 ∈ evenOther G y := by
      have hny : y ≠ b2 := fun h => by subst h; omega
      have hna : ¬G.Adj y b2 := fun ha => by have := ha.diff_dist_adj (u := q); omega
      exact mem_filter.mpr ⟨mem_univ _, hny.symm,
        by rw [dist_two_of_common hc hm2y.symm hb2m2.symm hny hna]; exact even_two⟩
    exact ⟨b1, b2, hb1B, hb2B, hne, he1, he2⟩
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  have hB_bd := oriented_B_bounds hc hb oc
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  have hVcard := oc.tc.card_sum
  by_cases h1 : (pOO G p q B).card = 1
  · obtain ⟨y, hy⟩ := hBne
    obtain ⟨b1, b2, hb1B, hb2B, hne, he1, he2⟩ := htwo_b y hy
    have hAoo_sub : pOO G p q A ⊆ evenOther G y := fun u hu =>
      even_cross_same_par hc oc.tc.swap (mem_filter.mp hy).1 (mem_filter.mp hu).1
        (Odd.add_odd (mem_filter.mp hy).2.1 (mem_filter.mp hu).2.1)
        (Odd.add_odd (mem_filter.mp hy).2.2 (mem_filter.mp hu).2.2)
    have hb1n : b1 ∉ pOO G p q A := fun h => Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp h).1 hb1B
    have hb2n : b2 ∉ pOO G p q A := fun h => Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp h).1 hb2B
    have hsub : insert b1 (insert b2 (pOO G p q A)) ⊆ evenOther G y := by
      intro w hw; simp only [mem_insert] at hw
      rcases hw with rfl | rfl | h <;> [exact he1; exact he2; exact hAoo_sub h]
    have hc' := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, hb1n]), card_insert_of_notMem hb2n] at hc'
    have hy_le := card_evenOther_le hb y
    omega
  · have hge2 : 1 < (pOO G p q B).card := by have := card_pos.mpr hBne; omega
    obtain ⟨y1, hy1, y2, hy2, hne12⟩ := Finset.one_lt_card.mp hge2
    have hex_hi : ∃ y ∈ pOO G p q B, k ≤ G.degree y := by
      rcases degree_pair (G := G) y1 y2 hne12 with h | h
      · exact ⟨y1, hy1, h⟩
      · exact ⟨y2, hy2, h⟩
    obtain ⟨y, hy, hydeg⟩ := hex_hi
    have hyB := (mem_filter.mp hy).1
    have h33 := hy33 y hy
    obtain ⟨b1, b2, hb1B, hb2B, hne, he1, he2⟩ := htwo_b y hy
    let U := (pEO G p q A).filter (fun u => fval G p q u < 0)
    let W := (pOE G p q A).filter (fun v => 0 < fval G p q v)
    have hdisUW : Disjoint U W := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp hz2).1).2.1)
        (mem_filter.mp (mem_filter.mp hz1).1).2.1
    have hUW_dist5 : U ∪ W ⊆ univ.filter (fun z => G.dist y z = 5) := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hz with hU | hW
      · have h1' := mem_filter.mp hU
        have hzA := (mem_filter.mp h1'.1).1
        have hpe := (mem_filter.mp h1'.1).2.1
        have hqo := (mem_filter.mp h1'.1).2.2
        have hpos := oc.tc.dist_pos_A hc hzA
        have hlt := h1'.2
        have h5 := dist_le_five hc hb y z
        have hcd := oc.tc.swap.cut_dist hc hyB hzA
        unfold fval at hlt
        obtain ⟨m1, hm1⟩ := hpe; obtain ⟨m2, hm2⟩ := hqo
        omega
      · have h1' := mem_filter.mp hW
        have hzA := (mem_filter.mp h1'.1).1
        have hpo := (mem_filter.mp h1'.1).2.1
        have hqe := (mem_filter.mp h1'.1).2.2
        have hpos := oc.tc.dist_pos_A hc hzA
        have hgt := h1'.2
        have h5 := dist_le_five hc hb y z
        have hcd := oc.tc.swap.cut_dist hc hyB hzA
        unfold fval at hgt
        obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe
        omega
    have hUW_le1 : U.card + W.card ≤ 1 := by
      rw [← card_union_of_disjoint hdisUW]
      exact (card_le_card hUW_dist5).trans (card_dist_five_le_one hc hb y hydeg)
    let Ain := (pEO G p q A \ U) ∪ (pOE G p q A \ W)
    have hdis_eo_oe : Disjoint (pEO G p q A \ U) (pOE G p q A \ W) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp hz2).1).2.1)
        (mem_filter.mp (mem_sdiff.mp hz1).1).2.1
    have hdis_oo_in : Disjoint (pOO G p q A) Ain := by
      rw [disjoint_union_right]
      constructor
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp (mem_sdiff.mp h2).1).2.1
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.2) (mem_filter.mp (mem_sdiff.mp h2).1).2.2
    have hAin_sub : Ain ⊆ evenOther G y := by
      intro z hz
      have hfy0 : fval G p q y = 0 := hf0 y hy
      rcases mem_union.mp hz with h1' | h2'
      · have hs := mem_sdiff.mp h1'
        have hzA := (mem_filter.mp hs.1).1
        have hge : 0 ≤ fval G p q z := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
        exact even_cross_of_sum_ge hc oc.tc.swap hyB hzA (by omega)
          (Odd.add_odd (mem_filter.mp hy).2.2 (mem_filter.mp hs.1).2.2)
      · have hs := mem_sdiff.mp h2'
        have hzA := (mem_filter.mp hs.1).1
        have hle : fval G p q z ≤ 0 := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
        exact even_cross_of_sum_le hc oc.tc.swap hyB hzA (by omega)
          (Odd.add_odd (mem_filter.mp hy).2.1 (mem_filter.mp hs.1).2.1)
    have hAoo_sub : pOO G p q A ⊆ evenOther G y := fun u hu =>
      even_cross_same_par hc oc.tc.swap hyB (mem_filter.mp hu).1
        (Odd.add_odd (mem_filter.mp hy).2.1 (mem_filter.mp hu).2.1)
        (Odd.add_odd (mem_filter.mp hy).2.2 (mem_filter.mp hu).2.2)
    have hnotA (b : V) (hbB : b ∈ B) : b ∉ pOO G p q A ∪ Ain := by
      intro h; rcases mem_union.mp h with h1' | h2'
      · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp h1').1 hbB
      · rcases mem_union.mp h2' with h3 | h4
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp (mem_sdiff.mp h3).1).1 hbB
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp (mem_sdiff.mp h4).1).1 hbB
    have hsub : insert b1 (insert b2 (pOO G p q A ∪ Ain)) ⊆ evenOther G y := by
      intro z hz; simp only [mem_insert, mem_union] at hz
      rcases hz with rfl | rfl | h1' | h2' <;> [exact he1; exact he2; exact hAoo_sub h1'; exact hAin_sub h2']
    have hc' := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, hnotA b1 hb1B]),
        card_insert_of_notMem (hnotA b2 hb2B), card_union_of_disjoint hdis_oo_in,
        card_union_of_disjoint hdis_eo_oe,
        card_sdiff_of_subset (show U ⊆ pEO G p q A from filter_subset _ _),
        card_sdiff_of_subset (show W ⊆ pOE G p q A from filter_subset _ _)] at hc'
    have hUle : U.card ≤ (pEO G p q A).card := card_le_card (filter_subset _ _)
    have hWle : W.card ≤ (pOE G p q A).card := card_le_card (filter_subset _ _)
    have hy_le := card_evenOther_le hb y
    omega


-- Helper: when every y in B_oo has (d_p, d_q) in {(1,1), (3,3)},
-- every z in N(p) cap A has B_oo subset evenOther z.
omit [Nontrivial V] in
private lemma B_oo_sub_evenOther_of_adj_p (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    (hBoo_type : ∀ y ∈ pOO G p q B, (G.dist p y = 1 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 3))
    {z : V} (hzA : z ∈ A) (hdpz : G.dist p z = 1) :
    pOO G p q B ⊆ evenOther G z := by
  intro y hy
  have hyB := (mem_filter.mp hy).1
  have hpos := (tc.dist_pos_A hc hzA).2
  have hcd := tc.cut_dist hc hzA hyB
  rcases hBoo_type y hy with ⟨h1, h2⟩ | ⟨h3, h4⟩
  · have hd : G.dist z y = 2 := by rw [hcd, hdpz, h1, h2]; omega
    exact mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp tc.hAB hzA (h ▸ hyB), hd ▸ even_two⟩
  · have hd : G.dist z y = 4 := by rw [hcd, hdpz, h3, h4]; omega
    exact mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp tc.hAB hzA (h ▸ hyB), hd ▸ even_four⟩

-- Helper: when dist(p, q) = 2 and z in N(p) cap A has dist(q, z) >= 2,
-- B_oe subset evenOther z.
omit [Nontrivial V] in
private lemma B_oe_sub_evenOther_of_adj_p_no11 (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    (hpq2 : G.dist p q = 2)
    {z : V} (hzA : z ∈ A) (hdpz : G.dist p z = 1) (hdqz : 2 ≤ G.dist q z) :
    pOE G p q B ⊆ evenOther G z := by
  intro y hy
  have hyB := (mem_filter.mp hy).1
  have hpo := (mem_filter.mp hy).2.1
  have hqe := (mem_filter.mp hy).2.2
  have hcd := tc.cut_dist hc hzA hyB
  have htri1 := hc.dist_triangle (u := p) (v := q) (w := y)
  have htri2 := hc.dist_triangle (u := q) (v := p) (w := y)
  rw [SimpleGraph.dist_comm (u := q) (v := p)] at htri2
  have hne : y ≠ z := fun h => Finset.disjoint_left.mp tc.hAB hzA (h ▸ hyB)
  refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
  rw [hcd, hdpz]
  by_cases hle : 1 + G.dist p y ≤ G.dist q z + G.dist q y
  · rw [min_eq_left hle]
    obtain ⟨m, hm⟩ := hpo
    exact ⟨m + 1, by omega⟩
  · have hq2 : G.dist q z = 2 := by
      obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe; omega
    rw [min_eq_right (by omega), hq2]
    obtain ⟨m, hm⟩ := hqe
    exact ⟨m + 1, by omega⟩

-- Helper: if u in A has d_p = 4, d_q = 5 and |B_oo| >= 2 with y0 = B(1,1),
-- then G.degree u < k and at least 3 vertices of A_oe have d_p = 3, d_q = 4.
private lemma l5u_props (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hmin : 3 ≤ G.minDegree)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    (hBoo_type : ∀ y ∈ pOO G p q B, (G.dist p y = 1 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 3))
    (hBoo_ge2 : 2 ≤ (pOO G p q B).card)
    (y0 : V) (hy0 : y0 ∈ pOO G p q B) (hy0_11 : G.dist p y0 = 1 ∧ G.dist q y0 = 1)
    (u : V) (huA : u ∈ A) (hpu : G.dist p u = 4) (hqu : G.dist q u = 5) :
    G.degree u < G.secondSmallestDegree ∧
    3 ≤ ((pOE G p q A).filter (fun w => G.dist p w = 3 ∧ G.dist q w = 4)).card := by
  classical
  let k := G.secondSmallestDegree
  have hy0B := (mem_filter.mp hy0).1
  have hno33 (y : V) (hy : y ∈ pOO G p q B) : G.dist p y = 1 ∧ G.dist q y = 1 := by
    rcases hBoo_type y hy with h | ⟨h3, h4⟩
    · exact h
    · have h5 := dist_le_five hc hb u y
      rw [tc.cut_dist hc huA (mem_filter.mp hy).1, hpu, hqu, h3, h4] at h5; omega
  have hulow : G.degree u < k := by
    by_contra! hhi
    have hsub : pOO G p q B ⊆ univ.filter (fun y => G.dist u y = 5) := by
      intro y hy
      have h11 := hno33 y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [tc.cut_dist hc huA (mem_filter.mp hy).1, hpu, hqu, h11.1, h11.2]; decide
    have := (card_le_card hsub).trans (card_dist_five_le_one hc hb u hhi)
    omega
  refine ⟨hulow, ?_⟩
  have hqhi : k ≤ G.degree q := by
    have := degree_pair (G := G) u q (fun h => tc.hqA (h ▸ huA)); omega
  have hy0hi : k ≤ G.degree y0 := by
    have := degree_pair (G := G) u y0 (fun h => Finset.disjoint_left.mp tc.hAB huA (h ▸ hy0B)); omega
  have hsub : G.neighborFinset u ⊆ (pOE G p q A).filter (fun w => G.dist p w = 3 ∧ G.dist q w = 4) := by
    intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hne : w ≠ u := huw.ne.symm
    have hwhi : k ≤ G.degree w := by have := degree_pair (G := G) u w hne.symm; omega
    have hdp := huw.diff_dist_adj (u := p)
    have hdq := huw.diff_dist_adj (u := q)
    have hwA : w ∈ A := by
      rcases tc.hcover w with hA | hB | rfl | rfl
      · exact hA
      · exact False.elim (tc.hno u huA w hB huw)
      · rw [SimpleGraph.dist_self] at hdp; omega
      · rw [SimpleGraph.dist_self] at hdq; omega
    have hdqw5 := dist_le_five hc hb q w
    have hqne5 : G.dist q w ≠ 5 := by
      intro h5; have := five_endpoints hc hb q w h5; omega
    have hdw_y0_le4 : G.dist w y0 ≤ 4 := by
      have h5 := dist_le_five hc hb w y0
      by_contra! hgt
      have : G.dist w y0 = 5 := by omega
      have := five_endpoints hc hb w y0 this; omega
    rw [tc.cut_dist hc hwA hy0B, hy0_11.1, hy0_11.2] at hdw_y0_le4
    have h34 : G.dist p w = 3 ∧ G.dist q w = 4 := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, ?_, ?_⟩, h34⟩
    · rw [h34.1]; exact ⟨1, by omega⟩
    · rw [h34.2]; exact even_four
  have h1 := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at h1
  exact (hmin.trans (G.minDegree_le_degree u)).trans h1

-- Helper: degree bound on any vertex x in A(1,1)
omit [Nontrivial V] in
private lemma deg_A11_le (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {x : V} (hxA : x ∈ A) (hpx : G.dist p x = 1) (hqx : G.dist q x = 1) :
    G.degree x ≤ 1 + (A.filter (fun w => G.dist p w = 1 ∧ G.dist q w = 1)).card +
      ((pEO G p q A).filter (fun u => 0 ≤ fval G p q u)).card +
      ((pOE G p q A).filter (fun v => fval G p q v ≤ 0)).card +
      (pEE G p q A).card := by
  classical
  let A11 := A.filter (fun w => G.dist p w = 1 ∧ G.dist q w = 1)
  let Aeo_in := (pEO G p q A).filter (fun u => 0 ≤ fval G p q u)
  let Aoe_in := (pOE G p q A).filter (fun v => fval G p q v ≤ 0)
  let Aee := pEE G p q A
  have hx11 : x ∈ A11 := mem_filter.mpr ⟨hxA, hpx, hqx⟩
  have hsub : G.neighborFinset x ⊆ ({p, q} : Finset V) ∪ (A11.erase x) ∪ Aeo_in ∪ Aoe_in ∪ Aee := by
    intro w hw
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    have hdp := hxw.diff_dist_adj (u := p)
    have hdq := hxw.diff_dist_adj (u := q)
    simp only [mem_union, mem_insert, mem_singleton]
    rcases tc.hcover w with hwA | hwB | rfl | rfl
    · have hpos := tc.dist_pos_A hc hwA
      have hp12 : G.dist p w = 1 ∨ G.dist p w = 2 := by omega
      have hq12 : G.dist q w = 1 ∨ G.dist q w = 2 := by omega
      rcases hp12 with hp1 | hp2 <;> rcases hq12 with hq1 | hq2
      · left; left; left; right
        exact mem_erase.mpr ⟨hxw.ne.symm, mem_filter.mpr ⟨hwA, hp1, hq1⟩⟩
      · left; right
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp1]; exact odd_one, by rw [hq2]; exact even_two⟩, ?_⟩
        unfold fval; omega
      · left; left; right
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp2]; exact even_two, by rw [hq1]; exact odd_one⟩, ?_⟩
        unfold fval; omega
      · right
        exact mem_filter.mpr ⟨hwA, by rw [hp2]; exact even_two, by rw [hq2]; exact even_two⟩
    · exact False.elim (tc.hno x hxA w hwB hxw)
    · left; left; left; left; left; rfl
    · left; left; left; left; right; rfl
  have h1 := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at h1
  have h2 : (({p, q} : Finset V) ∪ (A11.erase x) ∪ Aeo_in ∪ Aoe_in ∪ Aee).card ≤
      ({p, q} : Finset V).card + (A11.erase x).card + Aeo_in.card + Aoe_in.card + Aee.card := by
    calc _ ≤ (({p, q} : Finset V) ∪ (A11.erase x) ∪ Aeo_in ∪ Aoe_in).card + Aee.card := card_union_le _ _
      _ ≤ (({p, q} : Finset V) ∪ (A11.erase x) ∪ Aeo_in).card + Aoe_in.card + Aee.card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (({p, q} : Finset V) ∪ (A11.erase x)).card + Aeo_in.card + Aoe_in.card + Aee.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      _ ≤ ({p, q} : Finset V).card + (A11.erase x).card + Aeo_in.card + Aoe_in.card + Aee.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
  have hpair : ({p, q} : Finset V).card = 2 := card_pair tc.hpq
  have herase : (A11.erase x).card + 1 = A11.card := card_erase_add_one hx11
  dsimp only [A11, Aeo_in, Aoe_in, Aee] at h1 h2 herase
  omega

-- Helper: every b in pEE G p q B has degree <= B.card - 1.
omit [Nontrivial V] in
private lemma deg_Bee_le (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {b : V} (hb : b ∈ pEE G p q B) : G.degree b + 1 ≤ B.card := by
  classical
  have hbB := (mem_filter.mp hb).1
  have hpe := (mem_filter.mp hb).2.1
  have hqe := (mem_filter.mp hb).2.2
  have hpos := tc.swap.dist_pos_A hc hbB
  have hsub : G.neighborFinset b ⊆ B.erase b := by
    intro w hw
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
    rcases tc.hcover w with hwA | hwB | hwp | hwq
    · exact False.elim (tc.hno w hwA b hbB hbw.symm)
    · exact mem_erase.mpr ⟨hbw.ne.symm, hwB⟩
    · rw [hwp] at hbw
      have h1 : G.dist p b = 1 := dist_eq_one_iff_adj.mpr hbw.symm
      obtain ⟨m, hm⟩ := hpe; omega
    · rw [hwq] at hbw
      have h1 : G.dist q b = 1 := dist_eq_one_iff_adj.mpr hbw.symm
      obtain ⟨m, hm⟩ := hqe; omega
  have h1 := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at h1
  have h2 := card_erase_add_one hbB
  omega

private lemma card_Bee_le_one_of_Bcard_le (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    (hB : B.card ≤ G.secondSmallestDegree) : (pEE G p q B).card ≤ 1 := by
  have hsub : pEE G p q B ⊆ univ.filter (fun v => G.degree v < G.secondSmallestDegree) := by
    intro b hb
    have hd := deg_Bee_le hc tc hb
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  exact (card_le_card hsub).trans (card_low_univ_le_one (G := G))

private lemma cap_le_self_of_le2 (n : ℕ) (hn : n ≤ 2) :
    (if n = 0 then 0 else (n + 1) * (n + 1) / 4) ≤ n := by
  interval_cases n <;> decide

private lemma cap_pred_le_of_le2 (n : ℕ) (hn : n ≤ 2) :
    (if n - 1 = 0 then 0 else (n - 1 + 1) * (n - 1 + 1) / 4) ≤ n - 1 := by
  interval_cases n <;> decide

private lemma cap_le3_bound (n : ℕ) (hn : n ≤ 3) :
    (if n = 0 then 0 else (n + 1) * (n + 1) / 4) ≤ if n = 3 then 4 else n := by
  interval_cases n <;> decide

private lemma cap_mono_le5 (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ 5) :
    (if r = 0 then 0 else (r + 1) * (r + 1) / 4) + (s - r) ≤
    (if s = 0 then 0 else (s + 1) * (s + 1) / 4) := by
  interval_cases s <;> interval_cases r <;> decide

private lemma cap4_bound (r b : ℕ) (h : r + b = 4) :
    (if r = 0 then 0 else (r + 1) * (r + 1) / 4) + b ≤ if b = 0 then 6 else if b = 1 then 5 else 4 := by
  have hr4 : r ≤ 4 := by omega
  have hb4 : b ≤ 4 := by omega
  interval_cases r <;> interval_cases b <;> first | omega | decide

set_option maxHeartbeats 400000 in
private lemma branch_3B_B11_pq1 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hmin : 3 ≤ G.minDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hBoo_type : ∀ y ∈ pOO G p q B, (G.dist p y = 1 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 3))
    (y0 : V) (hy0 : y0 ∈ pOO G p q B) (hy0_11 : G.dist p y0 = 1 ∧ G.dist q y0 = 1)
    (hpq_adj : G.Adj p q) : False := by
  classical
  let k := G.secondSmallestDegree
  have hy0B := (mem_filter.mp hy0).1
  have hf_abs (w : V) : -1 ≤ fval G p q w ∧ fval G p q w ≤ 1 := by
    have h1 := hpq_adj.diff_dist_adj (u := w)
    rw [SimpleGraph.dist_comm (u := w) (v := p), SimpleGraph.dist_comm (u := w) (v := q)] at h1
    unfold fval; omega
  have hfyp0 : fval G p q yp = 0 := by
    have := hf_abs xp; have := hf_abs xq; have := hf_abs yp; have := hf_abs yq
    linarith [oc.hxp0, oc.hxq0, oc.hyp0, oc.hyq0, oc.hS1, oc.hS2]
  have hfyq0 : fval G p q yq = 0 := by
    have := hf_abs xp; have := hf_abs xq; have := hf_abs yp; have := hf_abs yq
    linarith [oc.hxp0, oc.hxq0, oc.hyp0, oc.hyq0, oc.hS1, oc.hS2]
  have hfxp_neg : fval G p q xp = -1 := by
    have := hf_abs xp; linarith [oc.hS1, hfyq0]
  have hfxq_pos : fval G p q xq = 1 := by
    have := hf_abs xq; linarith [oc.hS2, hfyp0]
  have hBeo0 : pEO G p q B = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro v hv
    have hvB := (mem_filter.mp hv).1
    have hpe := (mem_filter.mp hv).2.1
    have hqo := (mem_filter.mp hv).2.2
    have h1 := oc.hBpe v hvB hpe
    have h2 := oc.hBqo v hvB hqo
    have h0 : fval G p q v = 0 := by linarith [hfyp0, hfyq0]
    unfold fval at h0
    obtain ⟨m1, hm1⟩ := hpe; obtain ⟨m2, hm2⟩ := hqo; omega
  have hBoe0 : pOE G p q B = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro v hv
    have hvB := (mem_filter.mp hv).1
    have hpo := (mem_filter.mp hv).2.1
    have hqe := (mem_filter.mp hv).2.2
    have h1 := oc.hBpo v hvB hpo
    have h2 := oc.hBqe v hvB hqe
    have h0 : fval G p q v = 0 := by linarith [hfyp0, hfyq0]
    unfold fval at h0
    obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe; omega
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  have hVcard := oc.tc.card_sum
  have hBge := oc.tc.swap.side_card_ge hmin
  rw [hBeo0] at hBcard hp_bd
  rw [hBoe0] at hBcard hq_bd
  simp only [card_empty, add_zero] at hBcard hp_bd hq_bd
  have hAoo_sub : pOO G p q A ⊆ evenOther G y0 := fun u hu =>
    even_cross_same_par hc oc.tc.swap hy0B (mem_filter.mp hu).1
      (Odd.add_odd (mem_filter.mp hy0).2.1 (mem_filter.mp hu).2.1)
      (Odd.add_odd (mem_filter.mp hy0).2.2 (mem_filter.mp hu).2.2)
  have hAoo_le : (pOO G p q A).card ≤ k := (card_le_card hAoo_sub).trans (card_evenOther_le hb y0)
  have hBoo_le : (pOO G p q B).card ≤ k := by have := (oriented_B_bounds hc hb oc).1; omega
  let sB := k - (pOO G p q B).card
  let sA := k - (pOO G p q A).card
  let e := (pEE G p q A).card + (pEE G p q B).card
  let sp := k - ((pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card)
  let sq := k - ((pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card)
  have hslack : sB + sA + e + sp + sq ≤ 7 := by omega
  let A_eo_in := (pEO G p q A).filter (fun u => 0 ≤ fval G p q u)
  let A_oe_in := (pOE G p q A).filter (fun v => fval G p q v ≤ 0)
  have hA_in_sub : pOO G p q A ∪ A_eo_in ∪ A_oe_in ⊆ evenOther G y0 := by
    intro w hw
    have hfy0 : fval G p q y0 = 0 := by unfold fval; omega
    rcases mem_union.mp hw with h1 | h3
    · rcases mem_union.mp h1 with hoo | heo
      · exact hAoo_sub hoo
      · have h1' := mem_filter.mp heo
        exact even_cross_of_sum_ge hc oc.tc.swap hy0B (mem_filter.mp h1'.1).1 (by omega)
          (Odd.add_odd (mem_filter.mp hy0).2.2 (mem_filter.mp h1'.1).2.2)
    · have h1' := mem_filter.mp h3
      exact even_cross_of_sum_le hc oc.tc.swap hy0B (mem_filter.mp h1'.1).1 (by omega)
        (Odd.add_odd (mem_filter.mp hy0).2.1 (mem_filter.mp h1'.1).2.1)
  have hd_oo_eo : Disjoint (pOO G p q A) A_eo_in := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp (mem_filter.mp h2).1).2.1
  have hd_12_oe : Disjoint (pOO G p q A ∪ A_eo_in) A_oe_in := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.2) (mem_filter.mp (mem_filter.mp h2).1).2.2
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.1)
        (mem_filter.mp (mem_filter.mp h1).1).2.1
  have hin_le_sA : A_eo_in.card + A_oe_in.card ≤ sA := by
    have hc' := card_le_card hA_in_sub
    rw [card_union_of_disjoint hd_12_oe, card_union_of_disjoint hd_oo_eo] at hc'
    have := card_evenOther_le hb y0; omega
  -- xp in A_oe_in and xq in A_eo_in directly!
  have hxp_mem : xp ∈ A_oe_in := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨oc.hxpA, oc.hxp_o, ?_⟩, by omega⟩
    obtain ⟨m, hm⟩ := oc.hxp_o; unfold fval at hfxp_neg; exact ⟨m + 1, by omega⟩
  have hxq_mem : xq ∈ A_eo_in := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨oc.hxqA, ?_, oc.hxq_o⟩, by omega⟩
    obtain ⟨m, hm⟩ := oc.hxq_o; unfold fval at hfxq_pos; exact ⟨m + 1, by omega⟩
  have haoe_pos : 1 ≤ A_oe_in.card := card_pos.mpr ⟨xp, hxp_mem⟩
  have haeo_pos : 1 ≤ A_eo_in.card := card_pos.mpr ⟨xq, hxq_mem⟩
  have hsA_ge2 : 2 ≤ sA := by omega
  -- Hence sB <= 2!
  have hsB_le2 : sB ≤ 2 := by
    by_contra! hgt
    have hbee_ge2 : 2 ≤ (pEE G p q B).card := by omega
    have hB_le_k : B.card ≤ k := by omega
    have := card_Bee_le_one_of_Bcard_le hc oc.tc hB_le_k
    omega
  have hBoo_ge2 : 2 ≤ (pOO G p q B).card := by omega
  let A11 := A.filter (fun x => G.dist p x = 1 ∧ G.dist q x = 1)
  let A33 := A.filter (fun x => G.dist p x = 3 ∧ G.dist q x = 3)
  have hAoo_eq : pOO G p q A = A11 ∪ A33 := by
    ext x; simp only [pOO, A11, A33, mem_union, mem_filter]
    constructor
    · rintro ⟨hxA, hpo, hqo⟩
      have habs := hf_abs x
      have hpos := oc.tc.dist_pos_A hc hxA
      have h5 := dist_le_five hc hb x y0
      rw [oc.tc.cut_dist hc hxA hy0B, hy0_11.1, hy0_11.2] at h5
      unfold fval at habs
      obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqo
      have : G.dist p x = 1 ∨ G.dist p x = 3 := by omega
      rcases this with h1 | h3
      · exact Or.inl ⟨hxA, h1, by omega⟩
      · exact Or.inr ⟨hxA, h3, by omega⟩
    · rintro (⟨hxA, h1, h2⟩ | ⟨hxA, h3, h4⟩)
      · exact ⟨hxA, by rw [h1]; exact odd_one, by rw [h2]; exact odd_one⟩
      · exact ⟨hxA, by rw [h3]; exact ⟨1, by omega⟩, by rw [h4]; exact ⟨1, by omega⟩⟩
  have hdis1133 : Disjoint A11 A33 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hAoo_card : (pOO G p q A).card = A11.card + A33.card := by
    rw [hAoo_eq, card_union_of_disjoint hdis1133]
  by_cases h11_ge : sB ≤ A11.card
  · -- Case 1: sB <= A11.card. Every u in L2(p) cap A has a neighbor in P = N(p) cap A!
    let U := pEO G p q A \ A_eo_in
    let W := pOE G p q A \ A_oe_in
    let U0 := U.filter (fun u => G.dist q u = 3)
    let W0 := W.filter (fun v => G.dist p v = 3)
    have hU_type (u : V) (hu : u ∈ U) : (G.dist p u = 2 ∧ G.dist q u = 3) ∨ (G.dist p u = 4 ∧ G.dist q u = 5) := by
      have hs := mem_sdiff.mp hu
      have huA := (mem_filter.mp hs.1).1
      have hpe := (mem_filter.mp hs.1).2.1; have hqo := (mem_filter.mp hs.1).2.2
      have hlt : fval G p q u < 0 := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
      have habs := hf_abs u; have hpos := oc.tc.dist_pos_A hc huA; have h5 := dist_le_five hc hb q u
      unfold fval at hlt habs; obtain ⟨m1, hm1⟩ := hpe; obtain ⟨m2, hm2⟩ := hqo; omega
    have hW_type (v : V) (hv : v ∈ W) : (G.dist p v = 3 ∧ G.dist q v = 2) ∨ (G.dist p v = 5 ∧ G.dist q v = 4) := by
      have hs := mem_sdiff.mp hv
      have hvA := (mem_filter.mp hs.1).1
      have hpo := (mem_filter.mp hs.1).2.1; have hqe := (mem_filter.mp hs.1).2.2
      have hgt : 0 < fval G p q v := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
      have habs := hf_abs v; have hpos := oc.tc.dist_pos_A hc hvA; have h5 := dist_le_five hc hb p v
      unfold fval at hgt habs; obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe; omega
    have hW0_cap : W0.card ≤ if sB = 0 then 0 else (sB + 1) * (sB + 1) / 4 := by
      let P := A.filter (fun z => G.dist p z = 1)
      let L2 := A.filter (fun u => G.dist p u = 2)
      have hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u := by
        intro u hu
        have huA := (mem_filter.mp hu).1
        have hdu := (mem_filter.mp hu).2
        by_cases hdq1 : G.dist q u = 1
        · have hsub_u : insert p (pOO G p q B) ⊆ evenOther G u := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hy
            · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hpA (h ▸ huA), by rw [SimpleGraph.dist_comm, hdu]; exact even_two⟩
            · exact B_oo_sub_evenOther_of_adj_p hc oc.tc.flipPQ
                (fun y hy => by
                  have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
                  rcases hBoo_type y hy' with ⟨h1, h2⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨h2, h1⟩
                  · exact Or.inr ⟨h4, h3⟩)
                huA hdq1 (mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩)
          have hdis_u : Disjoint (insert p (pOO G p q B)) (evenOther G u ∩ A11) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxA := (mem_filter.mp (mem_inter.mp hx2).2).1
            rcases mem_insert.mp hx1 with rfl | hy
            · exact oc.tc.hpA hxA
            · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hy).1
          have hcard_u : (insert p (pOO G p q B) ∪ evenOther G u ∩ A11).card ≤ (evenOther G u).card :=
            card_le_card (union_subset hsub_u inter_subset_left)
          rw [card_union_of_disjoint hdis_u, card_insert_of_notMem (show p ∉ pOO G p q B from fun h => oc.tc.hpB (mem_filter.mp h).1)] at hcard_u
          have hu_le := card_evenOther_le hb u
          have hlt : (evenOther G u ∩ A11).card < A11.card := by omega
          have hne_sdiff : (A11 \ evenOther G u).Nonempty := by
            rw [nonempty_iff_ne_empty]; intro hemp
            have hsubA : A11 ⊆ evenOther G u := sdiff_eq_empty_iff_subset.mp hemp
            have : A11.card ≤ (evenOther G u ∩ A11).card := card_le_card (fun x hx => mem_inter.mpr ⟨hsubA hx, hx⟩)
            omega
          obtain ⟨x, hx⟩ := hne_sdiff
          have hx11 := (mem_sdiff.mp hx).1
          have hxnot := (mem_sdiff.mp hx).2
          have hxA := (mem_filter.mp hx11).1
          have hpx := (mem_filter.mp hx11).2.1
          have hqx := (mem_filter.mp hx11).2.2
          have hne : x ≠ u := fun h => by subst h; omega
          have hadj : G.Adj x u := by
            by_contra hna
            apply hxnot
            have hxq' : G.Adj x q := (dist_eq_one_iff_adj.mp hqx).symm
            have hqu' : G.Adj q u := dist_eq_one_iff_adj.mp hdq1
            exact mem_filter.mpr ⟨mem_univ _, hne, by rw [SimpleGraph.dist_comm, dist_two_of_common hc hxq' hqu' hne hna]; exact even_two⟩
          exact ⟨x, mem_filter.mpr ⟨hxA, hpx⟩, hadj⟩
        · obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := p) (z := u) (j := 1) hdu
          have hzA : z ∈ A := by
            rcases oc.tc.hcover z with hA | hB | rfl | rfl
            · exact hA
            · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
            · rw [SimpleGraph.dist_self] at hdz; omega
            · exact False.elim (hdq1 (dist_eq_one_iff_adj.mpr hzu))
          exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, hzu⟩
      apply layer_three_quarter_bound hc p P L2 W0 sB
      · intro z hz; exact (mem_filter.mp hz).2
      · intro u hu; exact (mem_filter.mp hu).2
      · intro v hv; exact (mem_filter.mp hv).2
      · intro v hv
        have hvA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
        obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := p) (z := v) (j := 2) (mem_filter.mp hv).2
        have huA : u ∈ A := by
          rcases oc.tc.hcover u with hA | hB | rfl | rfl
          · exact hA
          · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
          · rw [SimpleGraph.dist_self] at hdu; omega
          · have := dist_eq_one_iff_adj.mpr hpq_adj; omega
        have huL : u ∈ L2 := mem_filter.mpr ⟨huA, hdu⟩
        obtain ⟨z, hzP, hzu⟩ := hL2_pred u huL
        exact ⟨z, hzP, u, huL, hzu, huv⟩
      · exact hL2_pred
      · intro z hz
        have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type (mem_filter.mp hz).1 (mem_filter.mp hz).2
        have hdis : Disjoint (pOO G p q B) (evenOther G z ∩ (P ∪ L2 ∪ W0)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hxA : x ∈ A := by
            have h := (mem_inter.mp hx2).2
            simp only [mem_union] at h
            rcases h with (hP | hL) | hW
            · exact (mem_filter.mp hP).1
            · exact (mem_filter.mp hL).1
            · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hW).1).1).1
          exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
        have h1 : (pOO G p q B ∪ evenOther G z ∩ (P ∪ L2 ∪ W0)).card ≤ (evenOther G z).card :=
          card_le_card (union_subset hBoo_sub inter_subset_left)
        rw [card_union_of_disjoint hdis] at h1
        have := card_evenOther_le hb z; omega
    have hU0_cap : U0.card ≤ if sB = 0 then 0 else (sB + 1) * (sB + 1) / 4 := by
      let P := A.filter (fun z => G.dist q z = 1)
      let L2 := A.filter (fun u => G.dist q u = 2)
      have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
        intro y hy
        have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
        rcases hBoo_type y hy' with ⟨h1, h2⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h4, h3⟩
      have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u := by
        intro u hu
        have huA := (mem_filter.mp hu).1
        have hdu := (mem_filter.mp hu).2
        by_cases hdp1 : G.dist p u = 1
        · have hsub_u : insert q (pOO G p q B) ⊆ evenOther G u := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hy
            · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqA (h ▸ huA), by rw [SimpleGraph.dist_comm, hdu]; exact even_two⟩
            · exact B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type huA hdp1 hy
          have hdis_u : Disjoint (insert q (pOO G p q B)) (evenOther G u ∩ A11) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxA := (mem_filter.mp (mem_inter.mp hx2).2).1
            rcases mem_insert.mp hx1 with rfl | hy
            · exact oc.tc.hqA hxA
            · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hy).1
          have hcard_u : (insert q (pOO G p q B) ∪ evenOther G u ∩ A11).card ≤ (evenOther G u).card :=
            card_le_card (union_subset hsub_u inter_subset_left)
          rw [card_union_of_disjoint hdis_u, card_insert_of_notMem (show q ∉ pOO G p q B from fun h => oc.tc.hqB (mem_filter.mp h).1)] at hcard_u
          have hu_le := card_evenOther_le hb u
          have hlt : (evenOther G u ∩ A11).card < A11.card := by omega
          have hne_sdiff : (A11 \ evenOther G u).Nonempty := by
            rw [nonempty_iff_ne_empty]; intro hemp
            have hsubA : A11 ⊆ evenOther G u := sdiff_eq_empty_iff_subset.mp hemp
            have : A11.card ≤ (evenOther G u ∩ A11).card := card_le_card (fun x hx => mem_inter.mpr ⟨hsubA hx, hx⟩)
            omega
          obtain ⟨x, hx⟩ := hne_sdiff
          have hx11 := (mem_sdiff.mp hx).1
          have hxnot := (mem_sdiff.mp hx).2
          have hxA := (mem_filter.mp hx11).1
          have hpx := (mem_filter.mp hx11).2.1
          have hqx := (mem_filter.mp hx11).2.2
          have hne : x ≠ u := fun h => by subst h; omega
          have hadj : G.Adj x u := by
            by_contra hna
            apply hxnot
            have hxp' : G.Adj x p := (dist_eq_one_iff_adj.mp hpx).symm
            have hpu' : G.Adj p u := dist_eq_one_iff_adj.mp hdp1
            exact mem_filter.mpr ⟨mem_univ _, hne, by rw [SimpleGraph.dist_comm, dist_two_of_common hc hxp' hpu' hne hna]; exact even_two⟩
          exact ⟨x, mem_filter.mpr ⟨hxA, hqx⟩, hadj⟩
        · obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := q) (z := u) (j := 1) hdu
          have hzA : z ∈ A := by
            rcases oc.tc.hcover z with hA | hB | rfl | rfl
            · exact hA
            · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
            · exact False.elim (hdp1 (dist_eq_one_iff_adj.mpr hzu))
            · rw [SimpleGraph.dist_self] at hdz; omega
          exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, hzu⟩
      apply layer_three_quarter_bound hc q P L2 U0 sB
      · intro z hz; exact (mem_filter.mp hz).2
      · intro u hu; exact (mem_filter.mp hu).2
      · intro v hv; exact (mem_filter.mp hv).2
      · intro v hv
        have hvA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
        obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := q) (z := v) (j := 2) (mem_filter.mp hv).2
        have huA : u ∈ A := by
          rcases oc.tc.hcover u with hA | hB | rfl | rfl
          · exact hA
          · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
          · have := dist_eq_one_iff_adj.mpr hpq_adj.symm; omega
          · rw [SimpleGraph.dist_self] at hdu; omega
        have huL : u ∈ L2 := mem_filter.mpr ⟨huA, hdu⟩
        obtain ⟨z, hzP, hzu⟩ := hL2_pred u huL
        exact ⟨z, hzP, u, huL, hzu, huv⟩
      · exact hL2_pred
      · intro z hz
        have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc.flipPQ hBoo_type' (mem_filter.mp hz).1 (mem_filter.mp hz).2
        rw [hBoo_eq] at hBoo_sub
        have hdis : Disjoint (pOO G p q B) (evenOther G z ∩ (P ∪ L2 ∪ U0)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hxA : x ∈ A := by
            have h := (mem_inter.mp hx2).2
            simp only [mem_union] at h
            rcases h with (hP | hL) | hU
            · exact (mem_filter.mp hP).1
            · exact (mem_filter.mp hL).1
            · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hU).1).1).1
          exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
        have h1 : (pOO G p q B ∪ evenOther G z ∩ (P ∪ L2 ∪ U0)).card ≤ (evenOther G z).card :=
          card_le_card (union_subset hBoo_sub inter_subset_left)
        rw [card_union_of_disjoint hdis] at h1
        have := card_evenOther_le hb z; omega
    -- Bound (U \ U0) and (W \ W0)
    have hL5_sub : (U \ U0) ∪ (W \ W0) ⊆ univ.filter (fun v => G.degree v < k) := by
      intro x hx
      rcases mem_union.mp hx with hu | hw
      · have h1 := mem_sdiff.mp hu
        have h45 : G.dist p x = 4 ∧ G.dist q x = 5 := by
          rcases hU_type x h1.1 with ⟨_, h3⟩ | h45
          · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
          · exact h45
        have hxA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
        exact mem_filter.mpr ⟨mem_univ _, (l5u_props hc hb hmin oc.tc hBoo_type hBoo_ge2 y0 hy0 hy0_11 x hxA h45.1 h45.2).1⟩
      · have h1 := mem_sdiff.mp hw
        have h54 : G.dist p x = 5 ∧ G.dist q x = 4 := by
          rcases hW_type x h1.1 with ⟨h3, _⟩ | h54
          · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
          · exact h54
        have hxA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
        have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
          intro y hy
          have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
          rcases hBoo_type y hy' with ⟨h1', h2'⟩ | ⟨h3', h4'⟩ <;> [exact Or.inl ⟨h2', h1'⟩; exact Or.inr ⟨h4', h3'⟩]
        have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
        have hy0' : y0 ∈ pOO G q p B := by rw [hBoo_eq]; exact hy0
        exact mem_filter.mpr ⟨mem_univ _, (l5u_props hc hb hmin oc.tc.flipPQ hBoo_type'
          (by rw [hBoo_eq]; exact hBoo_ge2) y0 hy0' ⟨hy0_11.2, hy0_11.1⟩ x hxA h54.2 h54.1).1⟩
    have hdis_L5 : Disjoint (U \ U0) (W \ W0) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1).2.1)
        (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1).2.1
    have hL5_le1 : (U \ U0).card + (W \ W0).card ≤ 1 := by
      rw [← card_union_of_disjoint hdis_L5]
      exact (card_le_card hL5_sub).trans (card_low_univ_le_one (G := G))
    have hL5_sA : 1 ≤ (U \ U0).card + (W \ W0).card → 4 ≤ sA := by
      intro hpos
      by_cases hU5 : (U \ U0).Nonempty
      · obtain ⟨u, hu⟩ := hU5
        have h1 := mem_sdiff.mp hu
        have h45 : G.dist p u = 4 ∧ G.dist q u = 5 := by
          rcases hU_type u h1.1 with ⟨_, h3⟩ | h45
          · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
          · exact h45
        have huA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
        have h3 := (l5u_props hc hb hmin oc.tc hBoo_type hBoo_ge2 y0 hy0 hy0_11 u huA h45.1 h45.2).2
        have hsub : (pOE G p q A).filter (fun w => G.dist p w = 3 ∧ G.dist q w = 4) ⊆ A_oe_in := by
          intro w hw
          have h1' := mem_filter.mp hw
          exact mem_filter.mpr ⟨h1'.1, by unfold fval; omega⟩
        have : 3 ≤ A_oe_in.card := h3.trans (card_le_card hsub)
        omega
      · have hW5 : (W \ W0).Nonempty := by
          rw [nonempty_iff_ne_empty] at hU5 ⊢
          push Not at hU5; rw [hU5, card_empty] at hpos; intro hemp; rw [hemp, card_empty] at hpos; omega
        obtain ⟨w, hw⟩ := hW5
        have h1 := mem_sdiff.mp hw
        have h54 : G.dist p w = 5 ∧ G.dist q w = 4 := by
          rcases hW_type w h1.1 with ⟨h3, _⟩ | h54
          · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
          · exact h54
        have hwA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
        have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
          intro y hy
          have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
          rcases hBoo_type y hy' with ⟨h1', h2'⟩ | ⟨h3', h4'⟩ <;> [exact Or.inl ⟨h2', h1'⟩; exact Or.inr ⟨h4', h3'⟩]
        have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
        have hy0' : y0 ∈ pOO G q p B := by rw [hBoo_eq]; exact hy0
        have h3 := (l5u_props hc hb hmin oc.tc.flipPQ hBoo_type'
          (by rw [hBoo_eq]; exact hBoo_ge2) y0 hy0' ⟨hy0_11.2, hy0_11.1⟩ w hwA h54.2 h54.1).2
        have hsub : (pOE G q p A).filter (fun z => G.dist q z = 3 ∧ G.dist p z = 4) ⊆ A_eo_in := by
          intro z hz
          have h1' := mem_filter.mp hz
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h1'.1).1, (mem_filter.mp h1'.1).2.2, (mem_filter.mp h1'.1).2.1⟩, ?_⟩
          unfold fval; omega
        have : 3 ≤ A_eo_in.card := h3.trans (card_le_card hsub)
        omega
    have hU_card : U.card = U0.card + (U \ U0).card := by
      rw [card_sdiff_of_subset (show U0 ⊆ U from filter_subset _ _)]
      have : U0.card ≤ U.card := card_le_card (filter_subset _ _); omega
    have hW_card : W.card = W0.card + (W \ W0).card := by
      rw [card_sdiff_of_subset (show W0 ⊆ W from filter_subset _ _)]
      have : W0.card ≤ W.card := card_le_card (filter_subset _ _); omega
    have hAeo_card : (pEO G p q A).card = A_eo_in.card + U.card := by
      dsimp only [U]
      rw [card_sdiff_of_subset (show A_eo_in ⊆ pEO G p q A from filter_subset _ _)]
      have : A_eo_in.card ≤ (pEO G p q A).card := card_le_card (filter_subset _ _); omega
    have hAoe_card : (pOE G p q A).card = A_oe_in.card + W.card := by
      dsimp only [W]
      rw [card_sdiff_of_subset (show A_oe_in ⊆ pOE G p q A from filter_subset _ _)]
      have : A_oe_in.card ≤ (pOE G p q A).card := card_le_card (filter_subset _ _); omega
    have hL5_cases : (U \ U0).card + (W \ W0).card = 0 ∨ ((U \ U0).card + (W \ W0).card = 1 ∧ 4 ≤ sA) := by
      by_cases h0 : (U \ U0).card + (W \ W0).card = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, hL5_sA (by omega)⟩
    have hcap_le2 : (if sB = 0 then 0 else (sB + 1) * (sB + 1) / 4) ≤ sB :=
      cap_le_self_of_le2 sB hsB_le2
    have hW0_le : W0.card ≤ sB := hW0_cap.trans hcap_le2
    have hU0_le : U0.card ≤ sB := hU0_cap.trans hcap_le2
    clear hW0_cap hU0_cap hcap_le2
    have hp' : (pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + sp = k := by
      have : ¬Even (G.dist p q) := by rw [dist_eq_one_iff_adj.mpr hpq_adj]; decide
      rw [if_neg this, add_zero] at hp_bd; exact Nat.add_sub_of_le hp_bd
    have hq' : (pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + sq = k := by
      have : ¬Even (G.dist p q) := by rw [dist_eq_one_iff_adj.mpr hpq_adj]; decide
      rw [if_neg this, add_zero] at hq_bd; exact Nat.add_sub_of_le hq_bd
    have he_eq : e = (pEE G p q A).card + (pEE G p q B).card := rfl
    rcases hL5_cases with h0 | ⟨h1, hsA4⟩ <;>
      linarith [hk, hslack, hsA_ge2, hsB_le2, hin_le_sA, hW0_le, hU0_le, hU_card, hW_card, hAeo_card, hAoe_card, hp', hq', he_eq]
  · -- Case 2: A11.card < sB (so sB in {1, 2} and A11.card in {0, 1})
    push Not at h11_ge
    let P := A.filter (fun z => G.dist p z = 1)
    let L2 := A.filter (fun u => G.dist p u = 2 ∧ 2 ≤ G.dist q u)
    have hA33_path : ∀ v ∈ A33, ∃ z ∈ P, ∃ u ∈ L2, G.Adj z u ∧ G.Adj u v := by
      intro v hv
      have hvA := (mem_filter.mp hv).1
      have hp3 := (mem_filter.mp hv).2.1
      have hq3 := (mem_filter.mp hv).2.2
      obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := p) (z := v) (j := 2) hp3
      have huA : u ∈ A := by
        rcases oc.tc.hcover u with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
        · rw [SimpleGraph.dist_self] at hdu; omega
        · have := dist_eq_one_iff_adj.mpr hpq_adj; omega
      have hqu2 : 2 ≤ G.dist q u := by
        have := huv.diff_dist_adj (u := q); omega
      obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := p) (z := u) (j := 1) hdu
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
        · rw [SimpleGraph.dist_self] at hdz; omega
        · have := dist_eq_one_iff_adj.mpr hzu; omega
      exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, u, mem_filter.mpr ⟨huA, hdu, hqu2⟩, hzu, huv⟩
    have hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u := by
      intro u hu
      have huA := (mem_filter.mp hu).1
      have hdu := (mem_filter.mp hu).2.1
      have hqu2 := (mem_filter.mp hu).2.2
      obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := p) (z := u) (j := 1) hdu
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
        · rw [SimpleGraph.dist_self] at hdz; omega
        · have := dist_eq_one_iff_adj.mpr hzu; omega
      exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, hzu⟩
    by_cases h11_zero : A11.card = 0
    · -- Every z in P has d_q(z) = 2, so q in evenOther z as well -> r = sB - 1
      have hA33_cap : A33.card ≤ if sB - 1 = 0 then 0 else (sB - 1 + 1) * (sB - 1 + 1) / 4 := by
        apply layer_three_quarter_bound hc p P L2 A33 (sB - 1)
        · intro z hz; exact (mem_filter.mp hz).2
        · intro u hu; exact (mem_filter.mp hu).2.1
        · intro v hv; exact (mem_filter.mp hv).2.1
        · exact hA33_path
        · exact hL2_pred
        · intro z hz
          have hzA := (mem_filter.mp hz).1
          have hdpz := (mem_filter.mp hz).2
          have hqz2 : G.dist q z = 2 := by
            have habs := hf_abs z; have hpos := (oc.tc.dist_pos_A hc hzA).2
            have hne1 : G.dist q z ≠ 1 := by
              intro h1
              have : z ∈ A11 := mem_filter.mpr ⟨hzA, hdpz, h1⟩
              have := card_pos.mpr ⟨z, this⟩; omega
            unfold fval at habs; omega
          have hsub : insert q (pOO G p q B) ⊆ evenOther G z := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hy
            · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqA (h ▸ hzA), by rw [SimpleGraph.dist_comm, hqz2]; exact even_two⟩
            · exact B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type hzA hdpz hy
          have hdis : Disjoint (insert q (pOO G p q B)) (evenOther G z ∩ (P ∪ L2 ∪ A33)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxA : x ∈ A := by
              have h := (mem_inter.mp hx2).2
              simp only [mem_union] at h
              rcases h with (hP | hL) | h3
              · exact (mem_filter.mp hP).1
              · exact (mem_filter.mp hL).1
              · exact (mem_filter.mp h3).1
            rcases mem_insert.mp hx1 with rfl | hy
            · exact oc.tc.hqA hxA
            · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hy).1
          have h1 : (insert q (pOO G p q B) ∪ evenOther G z ∩ (P ∪ L2 ∪ A33)).card ≤ (evenOther G z).card :=
            card_le_card (union_subset hsub inter_subset_left)
          rw [card_union_of_disjoint hdis, card_insert_of_notMem (show q ∉ pOO G p q B from fun h => oc.tc.hqB (mem_filter.mp h).1)] at h1
          have := card_evenOther_le hb z; omega
      have hcap_sm : (if sB - 1 = 0 then 0 else (sB - 1 + 1) * (sB - 1 + 1) / 4) ≤ sB - 1 :=
        cap_pred_le_of_le2 sB hsB_le2
      have hA33_le : A33.card ≤ sB - 1 := hA33_cap.trans hcap_sm
      clear hA33_cap hcap_sm
      omega
    · -- A11.card = 1 and sB = 2!
      have hsB2 : sB = 2 := by omega
      have h11_1 : A11.card = 1 := by omega
      have hA33_cap : A33.card ≤ 2 := by
        have h := layer_three_quarter_bound hc p P L2 A33 2
          (fun z hz => (mem_filter.mp hz).2)
          (fun u hu => (mem_filter.mp hu).2.1)
          (fun v hv => (mem_filter.mp hv).2.1)
          hA33_path hL2_pred
          (fun z hz => by
            have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type (mem_filter.mp hz).1 (mem_filter.mp hz).2
            have hdis : Disjoint (pOO G p q B) (evenOther G z ∩ (P ∪ L2 ∪ A33)) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have hxA : x ∈ A := by
                have h := (mem_inter.mp hx2).2
                simp only [mem_union] at h
                rcases h with (hP | hL) | h3
                · exact (mem_filter.mp hP).1
                · exact (mem_filter.mp hL).1
                · exact (mem_filter.mp h3).1
              exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
            have h1 : (pOO G p q B ∪ evenOther G z ∩ (P ∪ L2 ∪ A33)).card ≤ (evenOther G z).card :=
              card_le_card (union_subset hBoo_sub inter_subset_left)
            rw [card_union_of_disjoint hdis] at h1
            have := card_evenOther_le hb z; omega)
        norm_num at h; exact h
      -- Now k = 7, sB = 2, sA = 4, bee = 1, aee = 0, B.card = 6!
      have hbee1 : (pEE G p q B).card = 1 := by omega
      have haee0 : (pEE G p q A).card = 0 := by omega
      have hk7 : k = 7 := by omega
      have hsA4 : sA = 4 := by omega
      have hB6 : B.card = 6 := by omega
      obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (pEE G p q B).card)
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < A11.card)
      have hb0_deg : G.degree b0 < k := by
        have := deg_Bee_le hc oc.tc hb0; omega
      have hx0_deg : G.degree x0 < k := by
        have hx0A := (mem_filter.mp hx0).1
        have hd := deg_A11_le hc oc.tc hx0A (mem_filter.mp hx0).2.1 (mem_filter.mp hx0).2.2
        change G.degree x0 ≤ 1 + A11.card + A_eo_in.card + A_oe_in.card + (pEE G p q A).card at hd
        omega
      have hne : x0 ≠ b0 := fun h =>
        Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp hx0).1 (h ▸ (mem_filter.mp hb0).1)
      have := degree_pair (G := G) x0 b0 hne
      omega

private lemma pq0_case1_arith
    (k sB sA aee bee boe beo sp sq l5u l5w a_eo_in a_oe_in U0 W0 : ℕ)
    (hk : 7 ≤ k) (hsp : 1 ≤ sp) (hsq : 1 ≤ sq)
    (hslack : sB + sA + (aee + bee) + (sp - 1) + (sq - 1) ≤ 5)
    (hin : a_eo_in + a_oe_in ≤ sA)
    (hboe : boe ≤ sB) (hbeo : beo ≤ sB)
    (hl5 : l5u + l5w = 0 ∨ (l5u + l5w = 1 ∧ 3 ≤ sA))
    (hp : aee + bee + a_eo_in + U0 + l5u + beo + sp = k)
    (hq : aee + bee + a_oe_in + W0 + l5w + boe + sq = k)
    (hU0 : U0 ≤ if sB - beo = 0 then 0 else (sB - beo + 1) * (sB - beo + 1) / 4)
    (hW0 : W0 ≤ if sB - boe = 0 then 0 else (sB - boe + 1) * (sB - boe + 1) / 4)
    (hB_ge : sB ≤ boe + beo + bee + 1)
    (hlow : (if boe + beo + bee ≤ sB then bee else 0) +
            (if boe + beo + bee < sB then boe + beo else 0) + (l5u + l5w) ≤ 1) : False := by
  have hsB5 : sB ≤ 5 := by omega
  have hcap (r : ℕ) (hr : r ≤ 5) :
      (if r = 0 then 0 else (r + 1) * (r + 1) / 4) ≤
      if r ≤ 2 then r else if r = 3 then 4 else if r = 4 then 6 else 9 := by
    interval_cases r <;> decide
  have hU0' := hU0.trans (hcap (sB - beo) (by omega))
  have hW0' := hW0.trans (hcap (sB - boe) (by omega))
  clear hU0 hW0 hcap
  rcases hl5 with h0 | ⟨h1, hsA3⟩
  · split_ifs at hU0' hW0' hlow <;> omega
  · have : sB - beo ≤ 2 := by omega
    have : sB - boe ≤ 2 := by omega
    rw [if_pos (by omega)] at hU0' hW0'
    omega

private lemma pq0_case2_sB4_arith
    (k sA e sp sq boe beo a_in te w_sdiff u_sdiff : ℕ)
    (hk : 7 ≤ k) (hsp : 1 ≤ sp) (hsq : 1 ≤ sq)
    (hslack : 4 + sA + e + sp + sq ≤ 7)
    (hsAe : 1 ≤ sA + e) (hB : 4 ≤ boe + beo + e + 1)
    (hin : a_in ≤ sA) (hte : te ≤ 4)
    (hsum : 3 * k + 4 ≤ 4 + 2 * e + a_in + boe + beo + sp + sq + sA + 1 + te + w_sdiff + u_sdiff)
    (h1 : w_sdiff + boe ≤ if boe = 0 then 6 else if boe = 1 then 5 else 4)
    (h2 : u_sdiff + beo ≤ if beo = 0 then 6 else if beo = 1 then 5 else 4) : False := by
  split_ifs at h1 h2 <;> omega

private lemma pq0_case3_arith
    (k sB sA aee bee boe_neg boe_pos beo_pos beo_neg sp sq l5u l5w a_eo_in a_oe_in U0 W0 : ℕ)
    (hk : 7 ≤ k) (hsp : 1 ≤ sp) (hsq : 1 ≤ sq)
    (hslack : sB + sA + (aee + bee) + sp + sq ≤ 7)
    (hin : a_eo_in + a_oe_in ≤ sA)
    (hboe : boe_neg + boe_pos ≤ sB) (hbeo : beo_pos + beo_neg ≤ sB)
    (hl5 : l5u + l5w = 0 ∨ (l5u + l5w = 1 ∧ 3 ≤ sA))
    (hp : aee + bee + a_eo_in + U0 + l5u + (beo_pos + beo_neg) + sp = k)
    (hq : aee + bee + a_oe_in + W0 + l5w + (boe_neg + boe_pos) + sq = k)
    (hU0 : U0 ≤ if sB - beo_pos = 0 then 0 else (sB - beo_pos + 1) * (sB - beo_pos + 1) / 4)
    (hW0 : W0 ≤ if sB - boe_neg = 0 then 0 else (sB - boe_neg + 1) * (sB - boe_neg + 1) / 4)
    (hB_ge : sB ≤ (boe_neg + boe_pos) + (beo_pos + beo_neg) + bee + 1)
    (hbee_le1 : (boe_neg + boe_pos) + (beo_pos + beo_neg) + bee ≤ sB → bee ≤ 1)
    (hboe_pos_beo : 0 < boe_pos → 0 < beo_pos)
    (hbeo_neg_boe : 0 < beo_neg → 0 < boe_neg)
    (hboe_pos_a : 0 < boe_pos → 1 ≤ a_oe_in)
    (hbeo_neg_a : 0 < beo_neg → 1 ≤ a_eo_in)
    (hm21 : 0 < beo_pos → a_eo_in + U0 ≤ sA + aee)
    (hm12 : 0 < boe_neg → a_oe_in + W0 ≤ sA + aee) : False := by
  have hsB5 : sB ≤ 5 := by omega
  have hU_le2 (h : sB - beo_pos ≤ 2) : U0 + beo_pos ≤ sB := by
    have := hU0.trans (cap_le_self_of_le2 (sB - beo_pos) h); omega
  have hW_le2 (h : sB - boe_neg ≤ 2) : W0 + boe_neg ≤ sB := by
    have := hW0.trans (cap_le_self_of_le2 (sB - boe_neg) h); omega
  rcases hl5 with hl0 | ⟨hl1, hsA3⟩
  · -- l5u = l5w = 0
    have hl_u : l5u = 0 := by omega
    have hl_w : l5w = 0 := by omega
    by_cases h1 : beo_pos = 0
    · have hbp0 : boe_pos = 0 := by by_contra h; exact (Nat.ne_of_gt (hboe_pos_beo (Nat.pos_of_ne_zero h))) h1
      by_cases h2 : boe_neg = 0
      · have hbn0 : beo_neg = 0 := by by_contra h; exact (Nat.ne_of_gt (hbeo_neg_boe (Nat.pos_of_ne_zero h))) h2
        have hbee : bee ≤ 1 := if h : bee ≤ sB then hbee_le1 (by omega) else by omega
        have hsB2 : sB ≤ 2 := by omega
        have := hU_le2 (by omega); have := hW_le2 (by omega); omega
      · have hm12' := hm12 (Nat.pos_of_ne_zero h2)
        by_cases hle : sB - boe_neg ≤ 2
        · have := hW_le2 hle; omega
        · have hsB4 : sB = 4 := by omega
          have haee1 : aee = 1 := by omega
          have hsA0 : sA = 0 := by omega
          have hbn0 : beo_neg = 0 := by by_contra h; have := hbeo_neg_a (Nat.pos_of_ne_zero h); omega
          omega
    · have hm21' := hm21 (Nat.pos_of_ne_zero h1)
      by_cases h2 : boe_neg = 0
      · have hbn0 : beo_neg = 0 := by by_contra h; exact (Nat.ne_of_gt (hbeo_neg_boe (Nat.pos_of_ne_zero h))) h2
        by_cases hle : sB - beo_pos ≤ 2
        · have := hU_le2 hle; omega
        · have hsB4 : sB = 4 := by omega
          have haee1 : aee = 1 := by omega
          have hsA0 : sA = 0 := by omega
          have hbp0 : boe_pos = 0 := by by_contra h; have := hboe_pos_a (Nat.pos_of_ne_zero h); omega
          omega
      · have hm12' := hm12 (Nat.pos_of_ne_zero h2)
        by_cases hsB5' : sB = 5
        · omega
        · by_cases hsB4' : sB = 4
          · by_cases hbn : beo_neg = 0
            · by_cases hbp : boe_pos = 0
              · by_cases hle : sB - beo_pos ≤ 2
                · have := hU_le2 hle; omega
                · omega
              · have := hboe_pos_a (Nat.pos_of_ne_zero hbp); omega
            · have := hbeo_neg_a (Nat.pos_of_ne_zero hbn); omega
          · have hU := hU_le2 (by omega)
            have hW := hW_le2 (by omega)
            have hbn1 : 1 ≤ beo_neg := by omega
            have hbp1 : 1 ≤ boe_pos := by omega
            have := hbeo_neg_a hbn1
            have := hboe_pos_a hbp1
            omega
  · -- l5 = 1, sA >= 3 -> sB <= 2!
    have hsB2 : sB ≤ 2 := by omega
    have hU := hU_le2 (by omega)
    have hW := hW_le2 (by omega)
    by_cases h1 : beo_pos = 0
    · have hbp0 : boe_pos = 0 := by by_contra h; exact (Nat.ne_of_gt (hboe_pos_beo (Nat.pos_of_ne_zero h))) h1
      omega
    · by_cases h2 : boe_neg = 0
      · have hbn0 : beo_neg = 0 := by by_contra h; exact (Nat.ne_of_gt (hbeo_neg_boe (Nat.pos_of_ne_zero h))) h2
        omega
      · omega

private lemma exists_B21_of_fval_pos (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hpq2 : G.dist p q = 2) (hfyq_le : fval G p q yq ≤ 1)
    {y : V} (hyB : y ∈ B) (hfy1 : fval G p q y = 1) :
    ∃ m ∈ B, G.dist p m = 2 ∧ G.dist q m = 1 := by
  have hno31 (m : V) (hmB : m ∈ B) (h1 : G.dist p m = 3) (h2 : G.dist q m = 1) : False := by
    have hle := oc.hBqo m hmB (by rw [h2]; exact odd_one)
    unfold fval at hle hfyq_le; omega
  have hno53 (m : V) (hmB : m ∈ B) (h1 : G.dist p m = 5) (h2 : G.dist q m = 3) : False := by
    have hle := oc.hBqo m hmB (by rw [h2]; exact ⟨1, rfl⟩)
    unfold fval at hle hfyq_le; omega
  have hstep32 (w : V) (hwB : w ∈ B) (hp3 : G.dist p w = 3) (hq2 : G.dist q w = 2) :
      ∃ m ∈ B, G.dist p m = 2 ∧ G.dist q m = 1 := by
    obtain ⟨m, hqm, hmw⟩ := exists_pred hc (x := q) (z := w) (j := 1) hq2
    have hmB : m ∈ B := by
      rcases oc.tc.hcover m with hA | hB | hp | hq
      · exact False.elim (oc.tc.hno m hA w hwB hmw)
      · exact hB
      · rw [hp] at hqm; rw [SimpleGraph.dist_comm] at hqm; omega
      · rw [hq, SimpleGraph.dist_self] at hqm; omega
    have hd1 := hmw.diff_dist_adj (u := p)
    have htri := hc.dist_triangle (u := p) (v := q) (w := m)
    have hpm23 : G.dist p m = 2 ∨ G.dist p m = 3 := by omega
    rcases hpm23 with h2 | h3
    · exact ⟨m, hmB, h2, hqm⟩
    · exact False.elim (hno31 m hmB h3 hqm)
  have hstep43 (w : V) (hwB : w ∈ B) (hp4 : G.dist p w = 4) (hq3 : G.dist q w = 3) :
      ∃ m ∈ B, G.dist p m = 2 ∧ G.dist q m = 1 := by
    obtain ⟨w', hqw', hw'w⟩ := exists_pred hc (x := q) (z := w) (j := 2) hq3
    have hw'B : w' ∈ B := by
      rcases oc.tc.hcover w' with hA | hB | hp | hq
      · exact False.elim (oc.tc.hno w' hA w hwB hw'w)
      · exact hB
      · rw [hp] at hw'w; have := dist_eq_one_iff_adj.mpr hw'w; omega
      · rw [hq, SimpleGraph.dist_self] at hqw'; omega
    have hd1 := hw'w.diff_dist_adj (u := p)
    have htri := hc.dist_triangle (u := p) (v := q) (w := w')
    have hpw'34 : G.dist p w' = 3 ∨ G.dist p w' = 4 := by omega
    rcases hpw'34 with h3 | h4
    · exact hstep32 w' hw'B h3 hqw'
    · obtain ⟨m, hqm, hmw'⟩ := exists_pred hc (x := q) (z := w') (j := 1) hqw'
      have hmB : m ∈ B := by
        rcases oc.tc.hcover m with hA | hB | hp | hq
        · exact False.elim (oc.tc.hno m hA w' hw'B hmw')
        · exact hB
        · rw [hp] at hqm; rw [SimpleGraph.dist_comm] at hqm; omega
        · rw [hq, SimpleGraph.dist_self] at hqm; omega
      have hd2 := hmw'.diff_dist_adj (u := p)
      have htri2 := hc.dist_triangle (u := p) (v := q) (w := m)
      exact False.elim (hno31 m hmB (by omega) hqm)
  have hpos := oc.tc.swap.dist_pos_A hc hyB
  have h5 := dist_le_five hc hb p y
  unfold fval at hfy1
  have hcases : (G.dist p y = 2 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 2) ∨
      (G.dist p y = 4 ∧ G.dist q y = 3) ∨ (G.dist p y = 5 ∧ G.dist q y = 4) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨y, hyB, h1, h2⟩
  · exact hstep32 y hyB h1 h2
  · exact hstep43 y hyB h1 h2
  · obtain ⟨w, hqw, hwy⟩ := exists_pred hc (x := q) (z := y) (j := 3) h2
    have hwB : w ∈ B := by
      rcases oc.tc.hcover w with hA | hB | hp | hq
      · exact False.elim (oc.tc.hno w hA y hyB hwy)
      · exact hB
      · rw [hp] at hwy; have := dist_eq_one_iff_adj.mpr hwy; omega
      · rw [hq, SimpleGraph.dist_self] at hqw; omega
    have hd1 := hwy.diff_dist_adj (u := p)
    have htri := hc.dist_triangle (u := p) (v := q) (w := w)
    have hpw45 : G.dist p w = 4 ∨ G.dist p w = 5 := by omega
    rcases hpw45 with h4 | h5'
    · exact hstep43 w hwB h4 hqw
    · exact False.elim (hno53 w hwB h5' hqw)

set_option maxHeartbeats 400000 in
private lemma branch_3B_B11_pq0 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hmin : 3 ≤ G.minDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hBoo_type : ∀ y ∈ pOO G p q B, (G.dist p y = 1 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 3))
    (y0 : V) (hy0 : y0 ∈ pOO G p q B) (hy0_11 : G.dist p y0 = 1 ∧ G.dist q y0 = 1)
    (hpq_nadj : ¬G.Adj p q) : False := by
  classical
  let k := G.secondSmallestDegree
  have hy0B := (mem_filter.mp hy0).1
  have hpq2 : G.dist p q = 2 :=
    dist_two_of_common hc (dist_eq_one_iff_adj.mp hy0_11.1) (dist_eq_one_iff_adj.mp hy0_11.2).symm oc.tc.hpq hpq_nadj
  have hpq_even : Even (G.dist p q) := by rw [hpq2]; exact even_two
  have hf_abs (w : V) : -2 ≤ fval G p q w ∧ fval G p q w ≤ 2 := by
    have h1 := hc.dist_triangle (u := p) (v := q) (w := w)
    have h2 := hc.dist_triangle (u := q) (v := p) (w := w)
    rw [SimpleGraph.dist_comm (u := q) (v := p)] at h2
    unfold fval; omega
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  rw [if_pos hpq_even] at hp_bd hq_bd
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  have hVcard := oc.tc.card_sum
  have hBge := oc.tc.swap.side_card_ge hmin
  have hBbounds := oriented_B_bounds hc hb oc
  have hAoo_sub : pOO G p q A ⊆ evenOther G y0 := fun u hu =>
    even_cross_same_par hc oc.tc.swap hy0B (mem_filter.mp hu).1
      (Odd.add_odd (mem_filter.mp hy0).2.1 (mem_filter.mp hu).2.1)
      (Odd.add_odd (mem_filter.mp hy0).2.2 (mem_filter.mp hu).2.2)
  have hAoo_le : (pOO G p q A).card ≤ k := (card_le_card hAoo_sub).trans (card_evenOther_le hb y0)
  have hBoo_le : (pOO G p q B).card ≤ k := by omega
  let sB := k - (pOO G p q B).card
  let sA := k - (pOO G p q A).card
  let e := (pEE G p q A).card + (pEE G p q B).card
  let sp := k - ((pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + (pEO G p q B).card)
  let sq := k - ((pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + (pOE G p q B).card)
  have hsp1 : 1 ≤ sp := by omega
  have hsq1 : 1 ≤ sq := by omega
  have hslack : sB + sA + e + (sp - 1) + (sq - 1) ≤ 5 := by omega
  have hslack' : sB + sA + e + sp + sq ≤ 7 := by omega
  have hBoo_ge2 : 2 ≤ (pOO G p q B).card := by omega
  let A_eo_in := (pEO G p q A).filter (fun u => 0 ≤ fval G p q u)
  let A_oe_in := (pOE G p q A).filter (fun v => fval G p q v ≤ 0)
  have hA_in_sub : pOO G p q A ∪ A_eo_in ∪ A_oe_in ⊆ evenOther G y0 := by
    intro w hw
    have hfy0 : fval G p q y0 = 0 := by unfold fval; omega
    rcases mem_union.mp hw with h1 | h3
    · rcases mem_union.mp h1 with hoo | heo
      · exact hAoo_sub hoo
      · have h1' := mem_filter.mp heo
        exact even_cross_of_sum_ge hc oc.tc.swap hy0B (mem_filter.mp h1'.1).1 (by omega)
          (Odd.add_odd (mem_filter.mp hy0).2.2 (mem_filter.mp h1'.1).2.2)
    · have h1' := mem_filter.mp h3
      exact even_cross_of_sum_le hc oc.tc.swap hy0B (mem_filter.mp h1'.1).1 (by omega)
        (Odd.add_odd (mem_filter.mp hy0).2.1 (mem_filter.mp h1'.1).2.1)
  have hd_oo_eo : Disjoint (pOO G p q A) A_eo_in := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp (mem_filter.mp h2).1).2.1
  have hd_12_oe : Disjoint (pOO G p q A ∪ A_eo_in) A_oe_in := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.2) (mem_filter.mp (mem_filter.mp h2).1).2.2
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.1)
        (mem_filter.mp (mem_filter.mp h1).1).2.1
  have hin_le_sA : A_eo_in.card + A_oe_in.card ≤ sA := by
    have hc' := card_le_card hA_in_sub
    rw [card_union_of_disjoint hd_12_oe, card_union_of_disjoint hd_oo_eo] at hc'
    have := card_evenOther_le hb y0; omega
  let U := pEO G p q A \ A_eo_in
  let W := pOE G p q A \ A_oe_in
  let U0 := U.filter (fun u => G.dist q u = 3)
  let W0 := W.filter (fun v => G.dist p v = 3)
  have hU_type (u : V) (hu : u ∈ U) : (G.dist p u = 2 ∧ G.dist q u = 3) ∨ (G.dist p u = 4 ∧ G.dist q u = 5) := by
    have hs := mem_sdiff.mp hu
    have huA := (mem_filter.mp hs.1).1
    have hpe := (mem_filter.mp hs.1).2.1; have hqo := (mem_filter.mp hs.1).2.2
    have hlt : fval G p q u < 0 := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
    have habs := hf_abs u; have hpos := oc.tc.dist_pos_A hc huA; have h5 := dist_le_five hc hb q u
    unfold fval at hlt habs; obtain ⟨m1, hm1⟩ := hpe; obtain ⟨m2, hm2⟩ := hqo; omega
  have hW_type (v : V) (hv : v ∈ W) : (G.dist p v = 3 ∧ G.dist q v = 2) ∨ (G.dist p v = 5 ∧ G.dist q v = 4) := by
    have hs := mem_sdiff.mp hv
    have hvA := (mem_filter.mp hs.1).1
    have hpo := (mem_filter.mp hs.1).2.1; have hqe := (mem_filter.mp hs.1).2.2
    have hgt : 0 < fval G p q v := by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
    have habs := hf_abs v; have hpos := oc.tc.dist_pos_A hc hvA; have h5 := dist_le_five hc hb p v
    unfold fval at hgt habs; obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe; omega
  -- L5 count <= 1, and if = 1 then sA >= 3
  have hL5_sub : (U \ U0) ∪ (W \ W0) ⊆ univ.filter (fun v => G.degree v < k) := by
    intro x hx
    rcases mem_union.mp hx with hu | hw
    · have h1 := mem_sdiff.mp hu
      have h45 : G.dist p x = 4 ∧ G.dist q x = 5 := by
        rcases hU_type x h1.1 with ⟨_, h3⟩ | h45
        · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
        · exact h45
      have hxA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
      exact mem_filter.mpr ⟨mem_univ _, (l5u_props hc hb hmin oc.tc hBoo_type hBoo_ge2 y0 hy0 hy0_11 x hxA h45.1 h45.2).1⟩
    · have h1 := mem_sdiff.mp hw
      have h54 : G.dist p x = 5 ∧ G.dist q x = 4 := by
        rcases hW_type x h1.1 with ⟨h3, _⟩ | h54
        · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
        · exact h54
      have hxA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
      have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
        intro y hy
        have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
        rcases hBoo_type y hy' with ⟨h1', h2'⟩ | ⟨h3', h4'⟩ <;> [exact Or.inl ⟨h2', h1'⟩; exact Or.inr ⟨h4', h3'⟩]
      have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have hy0' : y0 ∈ pOO G q p B := by rw [hBoo_eq]; exact hy0
      exact mem_filter.mpr ⟨mem_univ _, (l5u_props hc hb hmin oc.tc.flipPQ hBoo_type'
        (by rw [hBoo_eq]; exact hBoo_ge2) y0 hy0' ⟨hy0_11.2, hy0_11.1⟩ x hxA h54.2 h54.1).1⟩
  have hdis_L5 : Disjoint (U \ U0) (W \ W0) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1).2.1)
      (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1).2.1
  have hL5_le1 : (U \ U0).card + (W \ W0).card ≤ 1 := by
    rw [← card_union_of_disjoint hdis_L5]
    exact (card_le_card hL5_sub).trans (card_low_univ_le_one (G := G))
  have hL5_sA : 1 ≤ (U \ U0).card + (W \ W0).card → 3 ≤ sA := by
    intro hpos
    by_cases hU5 : (U \ U0).Nonempty
    · obtain ⟨u, hu⟩ := hU5
      have h1 := mem_sdiff.mp hu
      have h45 : G.dist p u = 4 ∧ G.dist q u = 5 := by
        rcases hU_type u h1.1 with ⟨_, h3⟩ | h45
        · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
        · exact h45
      have huA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
      have h3 := (l5u_props hc hb hmin oc.tc hBoo_type hBoo_ge2 y0 hy0 hy0_11 u huA h45.1 h45.2).2
      have hsub : (pOE G p q A).filter (fun w => G.dist p w = 3 ∧ G.dist q w = 4) ⊆ A_oe_in := by
        intro w hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := (mem_filter.mp hw).2; unfold fval; omega⟩
      have : 3 ≤ A_oe_in.card := h3.trans (card_le_card hsub)
      omega
    · have hW5 : (W \ W0).Nonempty := by
        rw [nonempty_iff_ne_empty] at hU5 ⊢
        push Not at hU5; rw [hU5, card_empty] at hpos; intro hemp; rw [hemp, card_empty] at hpos; omega
      obtain ⟨w, hw⟩ := hW5
      have h1 := mem_sdiff.mp hw
      have h54 : G.dist p w = 5 ∧ G.dist q w = 4 := by
        rcases hW_type w h1.1 with ⟨h3, _⟩ | h54
        · exact False.elim (h1.2 (mem_filter.mpr ⟨h1.1, h3⟩))
        · exact h54
      have hwA := (mem_filter.mp (mem_sdiff.mp h1.1).1).1
      have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
        intro y hy
        have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
        rcases hBoo_type y hy' with ⟨h1', h2'⟩ | ⟨h3', h4'⟩ <;> [exact Or.inl ⟨h2', h1'⟩; exact Or.inr ⟨h4', h3'⟩]
      have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have hy0' : y0 ∈ pOO G q p B := by rw [hBoo_eq]; exact hy0
      have h3 := (l5u_props hc hb hmin oc.tc.flipPQ hBoo_type'
        (by rw [hBoo_eq]; exact hBoo_ge2) y0 hy0' ⟨hy0_11.2, hy0_11.1⟩ w hwA h54.2 h54.1).2
      have hsub : (pOE G q p A).filter (fun z => G.dist q z = 3 ∧ G.dist p z = 4) ⊆ A_eo_in := by
        intro z hz
        have h1' := mem_filter.mp hz
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h1'.1).1, (mem_filter.mp h1'.1).2.2, (mem_filter.mp h1'.1).2.1⟩, ?_⟩
        unfold fval; omega
      have : 3 ≤ A_eo_in.card := h3.trans (card_le_card hsub)
      omega
  have hU_card : U.card = U0.card + (U \ U0).card := by
    rw [card_sdiff_of_subset (show U0 ⊆ U from filter_subset _ _)]
    have : U0.card ≤ U.card := card_le_card (filter_subset _ _); omega
  have hW_card : W.card = W0.card + (W \ W0).card := by
    rw [card_sdiff_of_subset (show W0 ⊆ W from filter_subset _ _)]
    have : W0.card ≤ W.card := card_le_card (filter_subset _ _); omega
  have hAeo_card : (pEO G p q A).card = A_eo_in.card + U.card := by
    dsimp only [U]
    rw [card_sdiff_of_subset (show A_eo_in ⊆ pEO G p q A from filter_subset _ _)]
    have : A_eo_in.card ≤ (pEO G p q A).card := card_le_card (filter_subset _ _); omega
  have hAoe_card : (pOE G p q A).card = A_oe_in.card + W.card := by
    dsimp only [W]
    rw [card_sdiff_of_subset (show A_oe_in ⊆ pOE G p q A from filter_subset _ _)]
    have : A_oe_in.card ≤ (pOE G p q A).card := card_le_card (filter_subset _ _); omega
  -- Partition A_oo = A11 union A3p union A3q
  let A11 := A.filter (fun x => G.dist p x = 1 ∧ G.dist q x = 1)
  let A3p := (pOO G p q A).filter (fun x => G.dist p x = 3)
  let A3q := (pOO G p q A).filter (fun x => G.dist p x ≠ 3 ∧ G.dist q x = 3)
  have hAoo_eq : pOO G p q A = A11 ∪ A3p ∪ A3q := by
    ext x; simp only [pOO, A11, A3p, A3q, mem_union, mem_filter]
    constructor
    · rintro ⟨hxA, hpo, hqo⟩
      have habs := hf_abs x; have hpos := oc.tc.dist_pos_A hc hxA
      have h5 := dist_le_five hc hb x y0
      rw [oc.tc.cut_dist hc hxA hy0B, hy0_11.1, hy0_11.2] at h5
      unfold fval at habs
      obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqo
      by_cases hp3 : G.dist p x = 3
      · exact Or.inl (Or.inr ⟨⟨hxA, ⟨m1, hm1⟩, ⟨m2, hm2⟩⟩, hp3⟩)
      · by_cases hq3 : G.dist q x = 3
        · exact Or.inr ⟨⟨hxA, ⟨m1, hm1⟩, ⟨m2, hm2⟩⟩, hp3, hq3⟩
        · exact Or.inl (Or.inl ⟨hxA, by omega, by omega⟩)
    · rintro ((⟨hxA, h1, h2⟩ | ⟨h, _⟩) | ⟨h, _, _⟩)
      · exact ⟨hxA, by rw [h1]; exact odd_one, by rw [h2]; exact odd_one⟩
      · exact h
      · exact h
  have hd_11_3p : Disjoint A11 A3p := by
    rw [Finset.disjoint_left]; intro x h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2; omega
  have hd_12_3q : Disjoint (A11 ∪ A3p) A3q := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro x h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
  have hAoo_card : (pOO G p q A).card = A11.card + A3p.card + A3q.card := by
    rw [hAoo_eq, card_union_of_disjoint hd_12_3q, card_union_of_disjoint hd_11_3p]
  -- Helper: any subset S subset A with d_p = 3 that avoids a vertex x0 (or no x0 if A11=0)
  let rp := sB - (pOE G p q B).card
  let rq := sB - (pEO G p q B).card
  have hcap_p_no11 (S : Finset V) (hSA : S ⊆ A) (hS3 : ∀ v ∈ S, G.dist p v = 3)
      (hSq2 : ∀ v ∈ S, 2 ≤ G.dist q v)
      (hSno11 : ∀ v ∈ S, ∀ x ∈ A11, ¬∃ u ∈ A, G.dist p u = 2 ∧ G.Adj x u ∧ G.Adj u v) :
      S.card ≤ if rp = 0 then 0 else (rp + 1) * (rp + 1) / 4 := by
    let P := A.filter (fun z => G.dist p z = 1 ∧ 2 ≤ G.dist q z)
    let L2 := A.filter (fun u => G.dist p u = 2 ∧ ∃ z ∈ P, G.Adj z u)
    apply layer_three_quarter_bound hc p P L2 S rp
    · intro z hz; exact (mem_filter.mp hz).2.1
    · intro u hu; exact (mem_filter.mp hu).2.1
    · exact hS3
    · intro v hv
      have hvA := hSA hv
      obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := p) (z := v) (j := 2) (hS3 v hv)
      have huA : u ∈ A := by
        rcases oc.tc.hcover u with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
        · rw [SimpleGraph.dist_self] at hdu; omega
        · have := hSq2 v hv; have := dist_eq_one_iff_adj.mpr huv; omega
      obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := p) (z := u) (j := 1) hdu
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
        · rw [SimpleGraph.dist_self] at hdz; omega
        · omega
      have hqz2 : 2 ≤ G.dist q z := by
        have hpos := (oc.tc.dist_pos_A hc hzA).2
        by_contra! hlt
        have h1 : G.dist q z = 1 := by omega
        exact hSno11 v hv z (mem_filter.mpr ⟨hzA, hdz, h1⟩) ⟨u, huA, hdu, hzu, huv⟩
      have hzP : z ∈ P := mem_filter.mpr ⟨hzA, hdz, hqz2⟩
      exact ⟨z, hzP, u, mem_filter.mpr ⟨huA, hdu, z, hzP, hzu⟩, hzu, huv⟩
    · intro u hu; exact (mem_filter.mp hu).2.2
    · intro z hz
      have hzA := (mem_filter.mp hz).1
      have hdpz := (mem_filter.mp hz).2.1
      have hdqz := (mem_filter.mp hz).2.2
      have hsubB : pOO G p q B ∪ pOE G p q B ⊆ evenOther G z :=
        union_subset (B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type hzA hdpz)
          (B_oe_sub_evenOther_of_adj_p_no11 hc oc.tc hpq2 hzA hdpz hdqz)
      have hdisB : Disjoint (pOO G p q B) (pOE G p q B) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.2) (mem_filter.mp h2).2.2
      have hdisA : Disjoint (pOO G p q B ∪ pOE G p q B) (evenOther G z ∩ (P ∪ L2 ∪ S)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA : x ∈ A := by
          have h := (mem_inter.mp hx2).2
          simp only [mem_union] at h
          rcases h with (hP | hL) | hS'
          · exact (mem_filter.mp hP).1
          · exact (mem_filter.mp hL).1
          · exact hSA hS'
        rcases mem_union.mp hx1 with h1 | h2
        · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h2).1
      have h1 : (pOO G p q B ∪ pOE G p q B ∪ evenOther G z ∩ (P ∪ L2 ∪ S)).card ≤ (evenOther G z).card :=
        card_le_card (union_subset hsubB inter_subset_left)
      rw [card_union_of_disjoint hdisA, card_union_of_disjoint hdisB] at h1
      have := card_evenOther_le hb z; omega
  have hcap_q_no11 (S : Finset V) (hSA : S ⊆ A) (hS3 : ∀ v ∈ S, G.dist q v = 3)
      (hSp2 : ∀ v ∈ S, 2 ≤ G.dist p v)
      (hSno11 : ∀ v ∈ S, ∀ x ∈ A11, ¬∃ u ∈ A, G.dist q u = 2 ∧ G.Adj x u ∧ G.Adj u v) :
      S.card ≤ if rq = 0 then 0 else (rq + 1) * (rq + 1) / 4 := by
    let P := A.filter (fun z => G.dist q z = 1 ∧ 2 ≤ G.dist p z)
    let L2 := A.filter (fun u => G.dist q u = 2 ∧ ∃ z ∈ P, G.Adj z u)
    have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
      intro y hy
      have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
      rcases hBoo_type y hy' with ⟨h1, h2⟩ | ⟨h3, h4⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h4, h3⟩]
    have hBoo_eq : pOO G q p B = pOO G p q B := by
      ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
    have hBeo_eq : pOE G q p B = pEO G p q B := by
      ext y; simp only [pOE, pEO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
    apply layer_three_quarter_bound hc q P L2 S rq
    · intro z hz; exact (mem_filter.mp hz).2.1
    · intro u hu; exact (mem_filter.mp hu).2.1
    · exact hS3
    · intro v hv
      have hvA := hSA hv
      obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := q) (z := v) (j := 2) (hS3 v hv)
      have huA : u ∈ A := by
        rcases oc.tc.hcover u with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
        · have := hSp2 v hv; have := dist_eq_one_iff_adj.mpr huv; omega
        · rw [SimpleGraph.dist_self] at hdu; omega
      obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := q) (z := u) (j := 1) hdu
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
        · rw [SimpleGraph.dist_comm] at hdz; omega
        · rw [SimpleGraph.dist_self] at hdz; omega
      have hpz2 : 2 ≤ G.dist p z := by
        have hpos := (oc.tc.dist_pos_A hc hzA).1
        by_contra! hlt
        have h1 : G.dist p z = 1 := by omega
        exact hSno11 v hv z (mem_filter.mpr ⟨hzA, h1, hdz⟩) ⟨u, huA, hdu, hzu, huv⟩
      have hzP : z ∈ P := mem_filter.mpr ⟨hzA, hdz, hpz2⟩
      exact ⟨z, hzP, u, mem_filter.mpr ⟨huA, hdu, z, hzP, hzu⟩, hzu, huv⟩
    · intro u hu; exact (mem_filter.mp hu).2.2
    · intro z hz
      have hzA := (mem_filter.mp hz).1
      have hdqz := (mem_filter.mp hz).2.1
      have hdpz := (mem_filter.mp hz).2.2
      have hsub1 := B_oo_sub_evenOther_of_adj_p hc oc.tc.flipPQ hBoo_type' hzA hdqz
      have hsub2 := B_oe_sub_evenOther_of_adj_p_no11 hc oc.tc.flipPQ (by rw [SimpleGraph.dist_comm]; exact hpq2) hzA hdqz hdpz
      rw [hBoo_eq] at hsub1; rw [hBeo_eq] at hsub2
      have hsubB : pOO G p q B ∪ pEO G p q B ⊆ evenOther G z := union_subset hsub1 hsub2
      have hdisB : Disjoint (pOO G p q B) (pEO G p q B) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
      have hdisA : Disjoint (pOO G p q B ∪ pEO G p q B) (evenOther G z ∩ (P ∪ L2 ∪ S)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA : x ∈ A := by
          have h := (mem_inter.mp hx2).2
          simp only [mem_union] at h
          rcases h with (hP | hL) | hS'
          · exact (mem_filter.mp hP).1
          · exact (mem_filter.mp hL).1
          · exact hSA hS'
        rcases mem_union.mp hx1 with h1 | h2
        · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h2).1
      have h1 : (pOO G p q B ∪ pEO G p q B ∪ evenOther G z ∩ (P ∪ L2 ∪ S)).card ≤ (evenOther G z).card :=
        card_le_card (union_subset hsubB inter_subset_left)
      rw [card_union_of_disjoint hdisA, card_union_of_disjoint hdisB] at h1
      have := card_evenOther_le hb z; omega
  -- Split on A11.card = 0, = 1, or >= 2!
  have hB_ge_add : k ≤ B.card + 1 := by
    by_contra! hlt
    have hsub : B ⊆ univ.filter (fun v => G.degree v < k) := by
      intro b hbB
      have hnb : G.neighborFinset b ⊆ insert p (insert q (B.erase b)) := by
        intro w hw; have hbw := (G.mem_neighborFinset b w).mp hw
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact False.elim (oc.tc.hno w hA b hbB hbw.symm)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hbw.ne.symm, hB⟩))
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
      have h1 := card_le_card hnb; rw [card_neighborFinset_eq_degree] at h1
      have h2 := card_insert_le p (insert q (B.erase b))
      have h3 := card_insert_le q (B.erase b)
      have h4 := card_erase_add_one hbB
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have := (card_le_card hsub).trans (card_low_univ_le_one (G := G))
    omega
  have hdis_W0_A3p : Disjoint W0 A3p := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.2)
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2.2
  have hdis_U0_A3q : Disjoint U0 A3q := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.1)
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2.1
  by_cases h11_0 : A11.card = 0
  · -- Case 1: A11 = empty -> W0 <= capRp, U0 <= capRq, plus lowB + L5 <= 1!
    have hWp : W0.card ≤ if rp = 0 then 0 else (rp + 1) * (rp + 1) / 4 := by
      apply hcap_p_no11
      · exact fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
      · intro v hv; exact (mem_filter.mp hv).2
      · intro v hv; have := hW_type v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
      · intro _ _ x hx; have := card_pos.mpr ⟨x, hx⟩; omega
    have hUq : U0.card ≤ if rq = 0 then 0 else (rq + 1) * (rq + 1) / 4 := by
      apply hcap_q_no11
      · exact fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
      · intro v hv; exact (mem_filter.mp hv).2
      · intro v hv; have := hU_type v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
      · intro _ _ x hx; have := card_pos.mpr ⟨x, hx⟩; omega
    have hdeg_Boe_Beo (b : V) (hbB : b ∈ pOE G p q B ∪ pEO G p q B) : G.degree b ≤ B.card := by
      have hb_in : b ∈ B := by rcases mem_union.mp hbB with h | h <;> exact (mem_filter.mp h).1
      have hnot_both : ¬G.Adj p b ∨ ¬G.Adj q b := by
        rcases mem_union.mp hbB with h | h
        · right; intro ha; have h1 := dist_eq_one_iff_adj.mpr ha; obtain ⟨m, hm⟩ := (mem_filter.mp h).2.2; omega
        · left; intro ha; have h1 := dist_eq_one_iff_adj.mpr ha; obtain ⟨m, hm⟩ := (mem_filter.mp h).2.1; omega
      rcases hnot_both with hnp | hnq
      · have hsub : G.neighborFinset b ⊆ insert q (B.erase b) := by
          intro w hw; have hbw := (G.mem_neighborFinset b w).mp hw
          rcases oc.tc.hcover w with hA | hB | rfl | rfl
          · exact False.elim (oc.tc.hno w hA b hb_in hbw.symm)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw.ne.symm, hB⟩)
          · exact False.elim (hnp hbw.symm)
          · exact mem_insert_self _ _
        have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
        have h2 := card_insert_le q (B.erase b); have h3 := card_erase_add_one hb_in; omega
      · have hsub : G.neighborFinset b ⊆ insert p (B.erase b) := by
          intro w hw; have hbw := (G.mem_neighborFinset b w).mp hw
          rcases oc.tc.hcover w with hA | hB | rfl | rfl
          · exact False.elim (oc.tc.hno w hA b hb_in hbw.symm)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw.ne.symm, hB⟩)
          · exact mem_insert_self _ _
          · exact False.elim (hnq hbw.symm)
        have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
        have h2 := card_insert_le p (B.erase b); have h3 := card_erase_add_one hb_in; omega
    have hlowBL5 : (if B.card ≤ k then (pEE G p q B).card else 0) +
        (if B.card < k then (pOE G p q B).card + (pEO G p q B).card else 0) +
        ((U \ U0).card + (W \ W0).card) ≤ 1 := by
      let S1 := if B.card ≤ k then pEE G p q B else ∅
      let S2 := if B.card < k then pOE G p q B ∪ pEO G p q B else ∅
      let S3 := (U \ U0) ∪ (W \ W0)
      have hsub : S1 ∪ S2 ∪ S3 ⊆ univ.filter (fun v => G.degree v < k) := by
        refine union_subset (union_subset ?_ ?_) hL5_sub
        · intro x hx; dsimp only [S1] at hx; split_ifs at hx with hB'
          · exact mem_filter.mpr ⟨mem_univ _, by have := deg_Bee_le hc oc.tc hx; omega⟩
          · simp at hx
        · intro x hx; dsimp only [S2] at hx; split_ifs at hx with hB'
          · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_Boe_Beo x hx; omega⟩
          · simp at hx
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        dsimp only [S1, S2] at hx1 hx2; split_ifs at hx1 hx2
        · rcases mem_union.mp hx2 with h | h
          · exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h).2.1) (mem_filter.mp hx1).2.1
          · exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h).2.2) (mem_filter.mp hx1).2.2
        · simp at hx2
        · simp at hx1
        · simp at hx1
      have hd123 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA : x ∈ A := by
          rcases mem_union.mp hx2 with h | h <;> exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).1
        rcases mem_union.mp hx1 with h1 | h2
        · dsimp only [S1] at h1; split_ifs at h1; exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1; simp at h1
        · dsimp only [S2] at h2; split_ifs at h2
          · rcases mem_union.mp h2 with h' | h' <;> exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h').1
          · simp at h2
      have hc' := (card_le_card hsub).trans (card_low_univ_le_one (G := G))
      rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12, card_union_of_disjoint hdis_L5] at hc'
      have hS1 : S1.card = if B.card ≤ k then (pEE G p q B).card else 0 := by dsimp only [S1]; split_ifs <;> simp
      have hS2 : S2.card = if B.card < k then (pOE G p q B).card + (pEO G p q B).card else 0 := by
        dsimp only [S2]; split_ifs
        · have hd : Disjoint (pOE G p q B) (pEO G p q B) := by
            rw [Finset.disjoint_left]; intro x h1 h2; exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
          rw [card_union_of_disjoint hd]
        · simp
      omega
    have hL5_cases : (U \ U0).card + (W \ W0).card = 0 ∨ ((U \ U0).card + (W \ W0).card = 1 ∧ 3 ≤ sA) := by
      by_cases h0 : (U \ U0).card + (W \ W0).card = 0
      · exact Or.inl h0
      · exact Or.inr ⟨Nat.le_antisymm hL5_le1 (Nat.pos_of_ne_zero h0), hL5_sA (Nat.pos_of_ne_zero h0)⟩
    have hsB_eq : (pOO G p q B).card + sB = k := Nat.add_sub_of_le hBoo_le
    have hsp_eq : (pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + (pEO G p q B).card + sp = k :=
      Nat.add_sub_of_le (by linarith only [hp_bd])
    have hsq_eq : (pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + (pOE G p q B).card + sq = k :=
      Nat.add_sub_of_le (by linarith only [hq_bd])
    have he_eq : e = (pEE G p q A).card + (pEE G p q B).card := rfl
    have hlow' : (if (pOE G p q B).card + (pEO G p q B).card + (pEE G p q B).card ≤ sB then (pEE G p q B).card else 0) +
        (if (pOE G p q B).card + (pEO G p q B).card + (pEE G p q B).card < sB then (pOE G p q B).card + (pEO G p q B).card else 0) +
        ((U \ U0).card + (W \ W0).card) ≤ 1 := by
      have h1 : ((pOE G p q B).card + (pEO G p q B).card + (pEE G p q B).card ≤ sB) ↔ (B.card ≤ k) := by
        constructor <;> intro h <;> linarith only [hBcard, hsB_eq, h]
      have h2 : ((pOE G p q B).card + (pEO G p q B).card + (pEE G p q B).card < sB) ↔ (B.card < k) := by
        constructor <;> intro h <;> linarith only [hBcard, hsB_eq, h]
      simp only [h1, h2]; exact hlowBL5
    dsimp only [rq] at hUq
    dsimp only [rp] at hWp
    exact pq0_case1_arith k sB sA (pEE G p q A).card (pEE G p q B).card
      (pOE G p q B).card (pEO G p q B).card sp sq (U \ U0).card (W \ W0).card
      A_eo_in.card A_oe_in.card U0.card W0.card
      hk hsp1 hsq1 (by linarith only [hslack, he_eq]) hin_le_sA
      (by linarith only [hBbounds.1, hsB_eq]) (by linarith only [hBbounds.2, hsB_eq]) hL5_cases
      (by linarith only [hsp_eq, hAeo_card, hU_card]) (by linarith only [hsq_eq, hAoe_card, hW_card])
      hUq hWp (by linarith only [hB_ge_add, hBcard, hsB_eq]) hlow'
  · by_cases h11_1 : A11.card = 1
    · -- Case 2: A11 = {x0}
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < A11.card)
      have hx0_uniq : ∀ x ∈ A11, x = x0 := by
        intro x hx; by_contra hne
        have : 2 ≤ A11.card := by
          have hsub : ({x, x0} : Finset V) ⊆ A11 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        omega
      have hx0A := (mem_filter.mp hx0).1
      have hx0p := (mem_filter.mp hx0).2.1
      have hx0q := (mem_filter.mp hx0).2.2
      have hdeg_x0 := deg_A11_le hc oc.tc hx0A hx0p hx0q
      change G.degree x0 ≤ 1 + A11.card + A_eo_in.card + A_oe_in.card + (pEE G p q A).card at hdeg_x0
      have hmin_x0 : 3 ≤ G.degree x0 := hmin.trans (G.minDegree_le_degree x0)
      have hsAe_pos : 1 ≤ sA + e := by omega
      -- Exclude evenOther G x0 from (W0 union A3p) and (U0 union A3q)
      -- Note: A(3,1) and A(1,3) are already INSIDE evenOther G x0!
      have hWp : ((W0 ∪ A3p) \ evenOther G x0).card ≤ if rp = 0 then 0 else (rp + 1) * (rp + 1) / 4 := by
        apply hcap_p_no11
        · exact sdiff_subset.trans (union_subset (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1)
            (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1))
        · intro v hv
          rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h <;> exact (mem_filter.mp h).2
        · intro v hv
          rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
          · have := hW_type v (mem_filter.mp h).1; have := (mem_filter.mp h).2; omega
          · have hvA := (mem_filter.mp (mem_filter.mp h).1).1
            have hpos := (oc.tc.dist_pos_A hc hvA).2
            have hv3 := (mem_filter.mp h).2
            by_contra! hlt
            have hq1 : G.dist q v = 1 := by omega
            have hne : x0 ≠ v := fun he => by subst he; omega
            have hna : ¬G.Adj x0 v := fun ha => by have := ha.diff_dist_adj (u := p); omega
            exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hne.symm,
              by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hx0q).symm (dist_eq_one_iff_adj.mp hq1) hne hna]; exact even_two⟩)
        · intro v hv x hx ⟨u, _, _, hxu, huv⟩
          have hxeq := hx0_uniq x hx; subst x
          have hv3 : G.dist p v = 3 := by
            rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h <;> exact (mem_filter.mp h).2
          have hne : x0 ≠ v := fun h => by subst h; omega
          have hna : ¬G.Adj x0 v := fun ha => by have := ha.diff_dist_adj (u := p); omega
          exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hne.symm,
            by rw [dist_two_of_common hc hxu huv hne hna]; exact even_two⟩)
      have hUq : ((U0 ∪ A3q) \ evenOther G x0).card ≤ if rq = 0 then 0 else (rq + 1) * (rq + 1) / 4 := by
        apply hcap_q_no11
        · exact sdiff_subset.trans (union_subset (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1)
            (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1))
        · intro v hv
          rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
          · exact (mem_filter.mp h).2
          · exact (mem_filter.mp h).2.2
        · intro v hv
          rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
          · have := hU_type v (mem_filter.mp h).1; have := (mem_filter.mp h).2; omega
          · have hvA := (mem_filter.mp (mem_filter.mp h).1).1
            have hpos := (oc.tc.dist_pos_A hc hvA).1
            have hv3 := (mem_filter.mp h).2.2
            by_contra! hlt
            have hp1 : G.dist p v = 1 := by omega
            have hne : x0 ≠ v := fun he => by subst he; omega
            have hna : ¬G.Adj x0 v := fun ha => by have := ha.diff_dist_adj (u := q); omega
            exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hne.symm,
              by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hx0p).symm (dist_eq_one_iff_adj.mp hp1) hne hna]; exact even_two⟩)
        · intro v hv x hx ⟨u, _, _, hxu, huv⟩
          have hxeq := hx0_uniq x hx; subst x
          have hv3 : G.dist q v = 3 := by
            rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
            · exact (mem_filter.mp h).2
            · exact (mem_filter.mp h).2.2
          have hne : x0 ≠ v := fun h => by subst h; omega
          have hna : ¬G.Adj x0 v := fun ha => by have := ha.diff_dist_adj (u := q); omega
          exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hne.symm,
            by rw [dist_two_of_common hc hxu huv hne hna]; exact even_two⟩)
      -- Count (W0 union A3p union U0 union A3q) cap evenOther x0 <= sB!
      have hdis_pq : Disjoint (W0 ∪ A3p) (U0 ∪ A3q) := by
        rw [disjoint_union_left]; constructor
        · rw [disjoint_union_right]; constructor
          · rw [Finset.disjoint_left]; intro z h1 h2
            exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2.1)
              (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2.1
          · rw [Finset.disjoint_left]; intro z h1 h2
            exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.2)
              (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2.2
        · rw [disjoint_union_right]; constructor
          · rw [Finset.disjoint_left]; intro z h1 h2
            exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h1).1).2.1)
              (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2.1
          · rw [Finset.disjoint_left]; intro z h1 h2
            exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
      let T := (W0 ∪ A3p) ∪ (U0 ∪ A3q)
      have hTA : T ⊆ A := union_subset
        (union_subset (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1)
          (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1))
        (union_subset (fun v hv => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1)
          (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1))
      have hT_even_le : (T ∩ evenOther G x0).card ≤ sB := by
        have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type hx0A hx0p
        have hdis : Disjoint (pOO G p q B) (T ∩ evenOther G x0) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact Finset.disjoint_left.mp oc.tc.hAB (hTA (mem_inter.mp h2).1) (mem_filter.mp h1).1
        have h1 : (pOO G p q B ∪ T ∩ evenOther G x0).card ≤ (evenOther G x0).card :=
          card_le_card (union_subset hBoo_sub inter_subset_right)
        rw [card_union_of_disjoint hdis] at h1
        exact Nat.le_sub_of_add_le' (h1.trans (card_evenOther_le hb x0))
      have hT_split : T.card = (T ∩ evenOther G x0).card + (T \ evenOther G x0).card :=
        (card_inter_add_card_sdiff T (evenOther G x0)).symm
      have hT_sdiff : (T \ evenOther G x0).card ≤ ((W0 ∪ A3p) \ evenOther G x0).card + ((U0 ∪ A3q) \ evenOther G x0).card := by
        have hsub : T \ evenOther G x0 ⊆ ((W0 ∪ A3p) \ evenOther G x0) ∪ ((U0 ∪ A3q) \ evenOther G x0) := by
          intro z hz
          obtain ⟨hzT, hzn⟩ := mem_sdiff.mp hz
          rcases mem_union.mp hzT with h1 | h2
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, hzn⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, hzn⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hT_card : T.card = W0.card + A3p.card + U0.card + A3q.card := by
        dsimp only [T]
        rw [card_union_of_disjoint hdis_pq, card_union_of_disjoint hdis_W0_A3p, card_union_of_disjoint hdis_U0_A3q]
        ring
      have hL5_cases : (U \ U0).card + (W \ W0).card = 0 ∨ ((U \ U0).card + (W \ W0).card = 1 ∧ 3 ≤ sA) := by
        by_cases h0 : (U \ U0).card + (W \ W0).card = 0
        · exact Or.inl h0
        · exact Or.inr ⟨Nat.le_antisymm hL5_le1 (Nat.pos_of_ne_zero h0), hL5_sA (Nat.pos_of_ne_zero h0)⟩
      have hsB_eq : (pOO G p q B).card + sB = k := Nat.add_sub_of_le hBoo_le
      have he_eq : e = (pEE G p q A).card + (pEE G p q B).card := rfl
      have hB_slack : sB ≤ (pOE G p q B).card + (pEO G p q B).card + e + 1 := by
        linarith only [hB_ge_add, hBcard, hsB_eq, he_eq]
      have hsB_le4 : sB ≤ 4 := by linarith only [hslack', hsp1, hsq1, hsAe_pos]
      have hp' : (pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + (pEO G p q B).card + sp = k :=
        Nat.add_sub_of_le (by linarith only [hp_bd])
      have hq' : (pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + (pOE G p q B).card + sq = k :=
        Nat.add_sub_of_le (by linarith only [hq_bd])
      have hAoo' : (pOO G p q A).card + sA = k := Nat.add_sub_of_le hAoo_le
      have hrp_sum : rp + (pOE G p q B).card = sB := Nat.sub_add_cancel (by linarith only [hBbounds.1, hsB_eq])
      have hrq_sum : rq + (pEO G p q B).card = sB := Nat.sub_add_cancel (by linarith only [hBbounds.2, hsB_eq])
      have hrp' : sB - rp = (pOE G p q B).card := Nat.sub_sub_self (by linarith only [hBbounds.1, hsB_eq])
      have hrq' : sB - rq = (pEO G p q B).card := Nat.sub_sub_self (by linarith only [hBbounds.2, hsB_eq])
      have hsum_T : 3 * k + sB ≤ sB + 2 * e + (A_eo_in.card + A_oe_in.card) +
          ((U \ U0).card + (W \ W0).card) + (pOE G p q B).card + (pEO G p q B).card +
          sp + sq + sA + A11.card + (T ∩ evenOther G x0).card +
          ((W0 ∪ A3p) \ evenOther G x0).card + ((U0 ∪ A3q) \ evenOther G x0).card := by
        linarith only [hp', hq', hAoo', he_eq, hAoo_card, hU_card, hW_card, hAeo_card, hAoe_card,
          hT_card, hT_split, hT_sdiff]
      by_cases hsB4 : sB = 4
      · -- At sB = 4: rp <= 4, rq <= 4, boe + beo >= 3 - e >= 2 (since e <= 1), so cap(rp)+boe + cap(rq)+beo <= 10!
        have h1 := (Nat.add_le_add_right hWp (pOE G p q B).card).trans (cap4_bound rp (pOE G p q B).card (by linarith only [hrp_sum, hsB4]))
        have h2 := (Nat.add_le_add_right hUq (pEO G p q B).card).trans (cap4_bound rq (pEO G p q B).card (by linarith only [hrq_sum, hsB4]))
        clear hWp hUq
        rcases hL5_cases with h0 | ⟨h1', hsA3⟩
        · exact pq0_case2_sB4_arith k sA e sp sq (pOE G p q B).card (pEO G p q B).card
            (A_eo_in.card + A_oe_in.card) (T ∩ evenOther G x0).card
            ((W0 ∪ A3p) \ evenOther G x0).card ((U0 ∪ A3q) \ evenOther G x0).card
            hk hsp1 hsq1 (by linarith only [hslack', hsB4]) hsAe_pos (by linarith only [hB_slack, hsB4])
            hin_le_sA (by linarith only [hT_even_le, hsB4])
            (by linarith only [hsum_T, hsB4, h11_1, h0]) h1 h2
        · linarith only [hslack', hsp1, hsq1, hsB4, hsA3]
      · have hm1 := cap_mono_le5 rp sB (Nat.sub_le _ _) (by linarith only [hsB_le4])
        have hm2 := cap_mono_le5 rq sB (Nat.sub_le _ _) (by linarith only [hsB_le4])
        have hsB_le3 : sB ≤ 3 := Nat.lt_succ_iff.mp (lt_of_le_of_ne hsB_le4 hsB4)
        have hcap_le3 : (if sB = 0 then 0 else (sB + 1) * (sB + 1) / 4) ≤ if sB = 3 then 4 else sB :=
          cap_le3_bound sB hsB_le3
        have hWp' : ((W0 ∪ A3p) \ evenOther G x0).card + (pOE G p q B).card ≤ if sB = 3 then 4 else sB := by
          rw [← hrp']; exact ((Nat.add_le_add_right hWp (sB - rp)).trans hm1).trans hcap_le3
        have hUq' : ((U0 ∪ A3q) \ evenOther G x0).card + (pEO G p q B).card ≤ if sB = 3 then 4 else sB := by
          rw [← hrq']; exact ((Nat.add_le_add_right hUq (sB - rq)).trans hm2).trans hcap_le3
        clear hWp hUq hm1 hm2 hcap_le3
        rcases hL5_cases with h0 | ⟨h1, hsA3⟩ <;> split_ifs at hWp' hUq' with h3 <;>
          first
          | linarith only [hk, h11_1, hsp1, hsq1, hslack', hsAe_pos, hB_slack, hin_le_sA, hT_even_le, hsum_T, hsB_le3, h0, hWp', hUq', h3]
          | linarith only [hk, h11_1, hsp1, hsq1, hslack', hsAe_pos, hB_slack, hin_le_sA, hT_even_le, hsum_T, hsB_le3, h1, hsA3, hWp', hUq', h3]
    · -- Case 3: 2 <= A11.card!
      have h11_ge2 : 2 ≤ A11.card := by omega
      -- Since |A11| >= 2, at least one x in A11 has degree >= k, so k <= 1 + A11.card + sA + aee!
      have hk_le_A11 : k ≤ 1 + A11.card + sA + (pEE G p q A).card := by
        by_contra! hlt
        have hsub : A11 ⊆ univ.filter (fun v => G.degree v < k) := by
          intro x hx
          have hd := deg_A11_le hc oc.tc (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
          change G.degree x ≤ 1 + A11.card + A_eo_in.card + A_oe_in.card + (pEE G p q A).card at hd
          exact mem_filter.mpr ⟨mem_univ _, by linarith only [hd, hin_le_sA, hlt]⟩
        have := (card_le_card hsub).trans (card_low_univ_le_one (G := G))
        omega
      -- Trichotomy on fval xp = -2, fval xq = 2, or (-1 <= fval xp and fval xq <= 1)!
      by_cases hxp2 : fval G p q xp = -2
      · -- A11 subset evenOther xp, disjoint from B_oo union B_oe -> A11.card <= sB -> k <= 6!
        have hA11_sub : A11 ⊆ evenOther G xp := by
          intro x hx
          have hxA := (mem_filter.mp hx).1
          have hpx := (mem_filter.mp hx).2.1
          have hqx := (mem_filter.mp hx).2.2
          have htri1 := hc.dist_triangle (u := x) (v := p) (w := xp)
          have htri2 := hc.dist_triangle (u := q) (v := x) (w := xp)
          rw [SimpleGraph.dist_comm (u := x) (v := p)] at htri1
          unfold fval at hxp2
          have hd : G.dist x xp = 1 + G.dist p xp := by omega
          have hne : x ≠ xp := fun h => by subst h; omega
          refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
          rw [SimpleGraph.dist_comm, hd]
          obtain ⟨m, hm⟩ := oc.hxp_o
          exact ⟨m + 1, by omega⟩
        have hBoo_sub : pOO G p q B ⊆ evenOther G xp := by
          intro v hv
          have hvB := (mem_filter.mp hv).1
          have hle := oc.hBqo v hvB (mem_filter.mp hv).2.2
          exact even_cross_of_sum_le hc oc.tc oc.hxpA hvB (by linarith [oc.hS1])
            (Odd.add_odd oc.hxp_o (mem_filter.mp hv).2.1)
        have hdis : Disjoint A11 (pOO G p q B) :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) oc.tc.hAB
        have h1 := card_le_card (union_subset hA11_sub hBoo_sub)
        rw [card_union_of_disjoint hdis] at h1
        have := card_evenOther_le hb xp
        omega
      · by_cases hxq2 : fval G p q xq = 2
        · -- Symmetric: A11 subset evenOther xq, disjoint from B_oo -> A11.card <= sB -> k <= 6!
          have hA11_sub : A11 ⊆ evenOther G xq := by
            intro x hx
            have hxA := (mem_filter.mp hx).1
            have hpx := (mem_filter.mp hx).2.1
            have hqx := (mem_filter.mp hx).2.2
            have htri1 := hc.dist_triangle (u := x) (v := q) (w := xq)
            have htri2 := hc.dist_triangle (u := p) (v := x) (w := xq)
            rw [SimpleGraph.dist_comm (u := x) (v := q)] at htri1
            unfold fval at hxq2
            have hd : G.dist x xq = 1 + G.dist q xq := by omega
            have hne : x ≠ xq := fun h => by subst h; omega
            refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
            rw [SimpleGraph.dist_comm, hd]
            obtain ⟨m, hm⟩ := oc.hxq_o
            exact ⟨m + 1, by omega⟩
          have hBoo_sub : pOO G p q B ⊆ evenOther G xq := by
            intro v hv
            have hvB := (mem_filter.mp hv).1
            have hge := oc.hBpo v hvB (mem_filter.mp hv).2.1
            exact even_cross_of_sum_ge hc oc.tc oc.hxqA hvB (by linarith [oc.hS2])
              (Odd.add_odd oc.hxq_o (mem_filter.mp hv).2.2)
          have hdis : Disjoint A11 (pOO G p q B) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) oc.tc.hAB
          have h1 := card_le_card (union_subset hA11_sub hBoo_sub)
          rw [card_union_of_disjoint hdis] at h1
          have := card_evenOther_le hb xq
          omega
        · -- Both -1 <= fval xp and fval xq <= 1 -> -1 <= fval yp and fval yq <= 1!
          have hfxp_ge : -1 ≤ fval G p q xp := by have := hf_abs xp; omega
          have hfxq_le : fval G p q xq ≤ 1 := by have := hf_abs xq; omega
          have hfyq_le : fval G p q yq ≤ 1 := by linarith only [hfxp_ge, oc.hS1]
          have hfyp_ge : -1 ≤ fval G p q yp := by linarith only [hfxq_le, oc.hS2]
          let B_oe_neg := (pOE G p q B).filter (fun y => fval G p q y = -1)
          let B_oe_pos := pOE G p q B \ B_oe_neg
          let B_eo_pos := (pEO G p q B).filter (fun y => fval G p q y = 1)
          let B_eo_neg := pEO G p q B \ B_eo_pos
          have hBoe_sp : B_oe_neg.card + B_oe_pos.card = (pOE G p q B).card := by
            dsimp only [B_oe_pos]; rw [card_sdiff_of_subset (show B_oe_neg ⊆ pOE G p q B from filter_subset _ _)]
            have : B_oe_neg.card ≤ (pOE G p q B).card := card_le_card (filter_subset _ _); omega
          have hBeo_sp : B_eo_pos.card + B_eo_neg.card = (pEO G p q B).card := by
            dsimp only [B_eo_neg]; rw [card_sdiff_of_subset (show B_eo_pos ⊆ pEO G p q B from filter_subset _ _)]
            have : B_eo_pos.card ≤ (pEO G p q B).card := card_le_card (filter_subset _ _); omega
          have hBoe_pos_val (y : V) (hy : y ∈ B_oe_pos) : fval G p q y = 1 := by
            have hs := mem_sdiff.mp hy
            have hyB := (mem_filter.mp hs.1).1
            have hpo := (mem_filter.mp hs.1).2.1; have hqe := (mem_filter.mp hs.1).2.2
            have h1 := oc.hBpo y hyB hpo; have h2 := oc.hBqe y hyB hqe
            have hne : fval G p q y ≠ -1 := fun h => hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
            unfold fval at h1 h2 hne hfyq_le hfyp_ge ⊢; obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqe; omega
          have hBeo_neg_val (y : V) (hy : y ∈ B_eo_neg) : fval G p q y = -1 := by
            have hs := mem_sdiff.mp hy
            have hyB := (mem_filter.mp hs.1).1
            have hpe := (mem_filter.mp hs.1).2.1; have hqo := (mem_filter.mp hs.1).2.2
            have h1 := oc.hBpe y hyB hpe; have h2 := oc.hBqo y hyB hqo
            have hne : fval G p q y ≠ 1 := fun h => hs.2 (mem_filter.mpr ⟨hs.1, h⟩)
            unfold fval at h1 h2 hne hfyq_le hfyp_ge ⊢; obtain ⟨m1, hm1⟩ := hpe; obtain ⟨m2, hm2⟩ := hqo; omega
          have hboe_pos_a : 0 < B_oe_pos.card → 1 ≤ A_oe_in.card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            have h1 := oc.hBqe y (mem_filter.mp (mem_sdiff.mp hy).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).2.2
            have hfy := hBoe_pos_val y hy
            have hfxp : fval G p q xp = -1 := by linarith only [h1, hfy, hfxp_ge, oc.hS1]
            have hxp_mem : xp ∈ A_oe_in := by
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨oc.hxpA, oc.hxp_o, ?_⟩, by omega⟩
              obtain ⟨m, hm⟩ := oc.hxp_o; unfold fval at hfxp; exact ⟨m + 1, by omega⟩
            exact card_pos.mpr ⟨xp, hxp_mem⟩
          have hbeo_neg_a : 0 < B_eo_neg.card → 1 ≤ A_eo_in.card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            have h1 := oc.hBpe y (mem_filter.mp (mem_sdiff.mp hy).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).2.1
            have hfy := hBeo_neg_val y hy
            have hfxq : fval G p q xq = 1 := by linarith only [h1, hfy, hfxq_le, oc.hS2]
            have hxq_mem : xq ∈ A_eo_in := by
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨oc.hxqA, ?_, oc.hxq_o⟩, by omega⟩
              obtain ⟨m, hm⟩ := oc.hxq_o; unfold fval at hfxq; exact ⟨m + 1, by omega⟩
            exact card_pos.mpr ⟨xq, hxq_mem⟩
          have hboe_pos_beo : 0 < B_oe_pos.card → 0 < B_eo_pos.card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            obtain ⟨m, hmB, hpm, hqm⟩ := exists_B21_of_fval_pos hc hb oc hpq2 hfyq_le
              (mem_filter.mp (mem_sdiff.mp hy).1).1 (hBoe_pos_val y hy)
            exact card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨hmB, by rw [hpm]; exact even_two, by rw [hqm]; exact odd_one⟩,
              by unfold fval; omega⟩⟩
          have hbeo_neg_boe : 0 < B_eo_neg.card → 0 < B_oe_neg.card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            have hfy' : fval G q p y = 1 := by have := hBeo_neg_val y hy; unfold fval at this ⊢; omega
            have hfyq' : fval G q p yp ≤ 1 := by unfold fval at hfyp_ge ⊢; omega
            obtain ⟨m, hmB, hqm, hpm⟩ := exists_B21_of_fval_pos hc hb oc.flipPQ (by rw [SimpleGraph.dist_comm]; exact hpq2) hfyq'
              (mem_filter.mp (mem_sdiff.mp hy).1).1 hfy'
            exact card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨hmB, by rw [hpm]; exact odd_one, by rw [hqm]; exact even_two⟩,
              by unfold fval; omega⟩⟩
          have hm21 : 0 < B_eo_pos.card → A_eo_in.card + U0.card ≤ sA + (pEE G p q A).card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            obtain ⟨m, hmB, hpm, hqm⟩ := exists_B21_of_fval_pos hc hb oc hpq2 hfyq_le
              (mem_filter.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2
            have hsub : insert p (A11 ∪ A_eo_in ∪ U0) ⊆ evenOther G m := by
              intro w hw; simp only [mem_insert, mem_union] at hw
              rcases hw with rfl | (h11 | heo) | hu0
              · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hpB (h ▸ hmB), by rw [SimpleGraph.dist_comm, hpm]; exact even_two⟩
              · have hwA := (mem_filter.mp h11).1; have h1 := (mem_filter.mp h11).2
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm, h1.1, h1.2]; decide
              · have hwA := (mem_filter.mp (mem_filter.mp heo).1).1
                have hpe := (mem_filter.mp (mem_filter.mp heo).1).2.1
                have hqo := (mem_filter.mp (mem_filter.mp heo).1).2.2
                have hge := (mem_filter.mp heo).2
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm]
                unfold fval at hge
                rw [min_eq_right (by omega)]; obtain ⟨t, ht⟩ := hqo; exact ⟨t + 1, by omega⟩
              · have hwA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu0).1).1).1
                have h23 : G.dist p w = 2 ∧ G.dist q w = 3 := by
                  have := hU_type w (mem_filter.mp hu0).1; have := (mem_filter.mp hu0).2; omega
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm, h23.1, h23.2]; decide
            have hd1 : Disjoint A11 A_eo_in := by
              rw [Finset.disjoint_left]; intro w h1 h2
              have h1' := (mem_filter.mp h1).2.1; have h2' := (mem_filter.mp (mem_filter.mp h2).1).2.1
              obtain ⟨t, ht⟩ := h2'; omega
            have hd2 : Disjoint (A11 ∪ A_eo_in) U0 := by
              rw [disjoint_union_left]; constructor
              · rw [Finset.disjoint_left]; intro w h1 h2
                have h1' := (mem_filter.mp h1).2.1; have h2' := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2.1
                obtain ⟨t, ht⟩ := h2'; omega
              · rw [Finset.disjoint_left]; intro w h1 h2
                exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
            have hp_not : p ∉ A11 ∪ A_eo_in ∪ U0 := by
              intro h; simp only [mem_union] at h
              rcases h with (h1 | h2) | h3
              · exact oc.tc.hpA (mem_filter.mp h1).1
              · exact oc.tc.hpA (mem_filter.mp (mem_filter.mp h2).1).1
              · exact oc.tc.hpA (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h3).1).1).1
            have hc' := (card_le_card hsub).trans (card_evenOther_le hb m)
            rw [card_insert_of_notMem hp_not, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc'
            linarith only [hc', hk_le_A11]
          have hm12 : 0 < B_oe_neg.card → A_oe_in.card + W0.card ≤ sA + (pEE G p q A).card := by
            intro hpos
            obtain ⟨y, hy⟩ := card_pos.mp hpos
            have hfy' : fval G q p y = 1 := by have := (mem_filter.mp hy).2; unfold fval at this ⊢; omega
            have hfyq' : fval G q p yp ≤ 1 := by unfold fval at hfyp_ge ⊢; omega
            obtain ⟨m, hmB, hqm, hpm⟩ := exists_B21_of_fval_pos hc hb oc.flipPQ (by rw [SimpleGraph.dist_comm]; exact hpq2) hfyq'
              (mem_filter.mp (mem_filter.mp hy).1).1 hfy'
            have hsub : insert q (A11 ∪ A_oe_in ∪ W0) ⊆ evenOther G m := by
              intro w hw; simp only [mem_insert, mem_union] at hw
              rcases hw with rfl | (h11 | hoe) | hw0
              · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqB (h ▸ hmB), by rw [SimpleGraph.dist_comm, hqm]; exact even_two⟩
              · have hwA := (mem_filter.mp h11).1; have h1 := (mem_filter.mp h11).2
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm, h1.1, h1.2]; decide
              · have hwA := (mem_filter.mp (mem_filter.mp hoe).1).1
                have hpo := (mem_filter.mp (mem_filter.mp hoe).1).2.1
                have hqe := (mem_filter.mp (mem_filter.mp hoe).1).2.2
                have hle := (mem_filter.mp hoe).2
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm]
                unfold fval at hle
                rw [min_eq_left (by omega)]; obtain ⟨t, ht⟩ := hpo; exact ⟨t + 1, by omega⟩
              · have hwA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw0).1).1).1
                have h32 : G.dist p w = 3 ∧ G.dist q w = 2 := by
                  have := hW_type w (mem_filter.mp hw0).1; have := (mem_filter.mp hw0).2; omega
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hmB), ?_⟩
                rw [oc.tc.swap.cut_dist hc hmB hwA, hpm, hqm, h32.1, h32.2]; decide
            have hd1 : Disjoint A11 A_oe_in := by
              rw [Finset.disjoint_left]; intro w h1 h2
              have h1' := (mem_filter.mp h1).2.2; have h2' := (mem_filter.mp (mem_filter.mp h2).1).2.2
              obtain ⟨t, ht⟩ := h2'; omega
            have hd2 : Disjoint (A11 ∪ A_oe_in) W0 := by
              rw [disjoint_union_left]; constructor
              · rw [Finset.disjoint_left]; intro w h1 h2
                have h1' := (mem_filter.mp h1).2.2; have h2' := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2.2
                obtain ⟨t, ht⟩ := h2'; omega
              · rw [Finset.disjoint_left]; intro w h1 h2
                exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
            have hq_not : q ∉ A11 ∪ A_oe_in ∪ W0 := by
              intro h; simp only [mem_union] at h
              rcases h with (h1 | h2) | h3
              · exact oc.tc.hqA (mem_filter.mp h1).1
              · exact oc.tc.hqA (mem_filter.mp (mem_filter.mp h2).1).1
              · exact oc.tc.hqA (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h3).1).1).1
            have hc' := (card_le_card hsub).trans (card_evenOther_le hb m)
            rw [card_insert_of_notMem hq_not, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc'
            linarith only [hc', hk_le_A11]
          -- Apply layer_three_quarter_bound to W0 (r = sB - B_oe_neg.card) and U0 (r = sB - B_eo_pos.card)!
          have hW0_cap : W0.card ≤ if sB - B_oe_neg.card = 0 then 0 else (sB - B_oe_neg.card + 1) * (sB - B_oe_neg.card + 1) / 4 := by
            let P := A.filter (fun z => G.dist p z = 1)
            let L2 := A.filter (fun u => G.dist p u = 2)
            have hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u := by
              intro u hu
              have huA := (mem_filter.mp hu).1
              obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := p) (z := u) (j := 1) (mem_filter.mp hu).2
              have hzA : z ∈ A := by
                rcases oc.tc.hcover z with hA | hB | rfl | rfl
                · exact hA
                · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
                · rw [SimpleGraph.dist_self] at hdz; omega
                · omega
              exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, hzu⟩
            apply layer_three_quarter_bound hc p P L2 W0 (sB - B_oe_neg.card)
            · intro z hz; exact (mem_filter.mp hz).2
            · intro u hu; exact (mem_filter.mp hu).2
            · intro v hv; exact (mem_filter.mp hv).2
            · intro v hv
              have hvA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
              have hvq2 : G.dist q v = 2 := by have := hW_type v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := p) (z := v) (j := 2) (mem_filter.mp hv).2
              have huA : u ∈ A := by
                rcases oc.tc.hcover u with hA | hB | rfl | rfl
                · exact hA
                · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
                · rw [SimpleGraph.dist_self] at hdu; omega
                · have := dist_eq_one_iff_adj.mpr huv; omega
              obtain ⟨z, hzP, hzu⟩ := hL2_pred u (mem_filter.mpr ⟨huA, hdu⟩)
              exact ⟨z, hzP, u, mem_filter.mpr ⟨huA, hdu⟩, hzu, huv⟩
            · exact hL2_pred
            · intro z hz
              have hzA := (mem_filter.mp hz).1; have hdpz := (mem_filter.mp hz).2
              have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc hBoo_type hzA hdpz
              have hBoen_sub : B_oe_neg ⊆ evenOther G z := by
                intro y hy
                have hy1 := (mem_filter.mp hy).1; have hfy := (mem_filter.mp hy).2
                have hyB := (mem_filter.mp hy1).1; have hpo := (mem_filter.mp hy1).2.1
                have hpos := (oc.tc.dist_pos_A hc hzA).2
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hzA (h ▸ hyB), ?_⟩
                rw [oc.tc.cut_dist hc hzA hyB, hdpz]
                unfold fval at hfy
                rw [min_eq_left (by omega)]; obtain ⟨t, ht⟩ := hpo; exact ⟨t + 1, by omega⟩
              have hdisB : Disjoint (pOO G p q B) B_oe_neg := by
                rw [Finset.disjoint_left]; intro y h1 h2
                exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.2) (mem_filter.mp (mem_filter.mp h2).1).2.2
              have hdisA : Disjoint (pOO G p q B ∪ B_oe_neg) (evenOther G z ∩ (P ∪ L2 ∪ W0)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have hxA : x ∈ A := by
                  have h := (mem_inter.mp hx2).2; simp only [mem_union] at h
                  rcases h with (hP | hL) | hW
                  · exact (mem_filter.mp hP).1
                  · exact (mem_filter.mp hL).1
                  · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hW).1).1).1
                rcases mem_union.mp hx1 with h1 | h2
                · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1
                · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp (mem_filter.mp h2).1).1
              have h1 : (pOO G p q B ∪ B_oe_neg ∪ evenOther G z ∩ (P ∪ L2 ∪ W0)).card ≤ (evenOther G z).card :=
                card_le_card (union_subset (union_subset hBoo_sub hBoen_sub) inter_subset_left)
              rw [card_union_of_disjoint hdisA, card_union_of_disjoint hdisB] at h1
              have h2 := card_evenOther_le hb z
              exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by rw [← add_assoc]; exact h1.trans h2))
          have hU0_cap : U0.card ≤ if sB - B_eo_pos.card = 0 then 0 else (sB - B_eo_pos.card + 1) * (sB - B_eo_pos.card + 1) / 4 := by
            let P := A.filter (fun z => G.dist q z = 1)
            let L2 := A.filter (fun u => G.dist q u = 2)
            have hBoo_type' : ∀ y ∈ pOO G q p B, (G.dist q y = 1 ∧ G.dist p y = 1) ∨ (G.dist q y = 3 ∧ G.dist p y = 3) := by
              intro y hy
              have hy' : y ∈ pOO G p q B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
              rcases hBoo_type y hy' with ⟨h1, h2⟩ | ⟨h3, h4⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h4, h3⟩]
            have hBoo_eq : pOO G q p B = pOO G p q B := by ext y; simp only [pOO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
            have hL2_pred : ∀ u ∈ L2, ∃ z ∈ P, G.Adj z u := by
              intro u hu
              have huA := (mem_filter.mp hu).1
              obtain ⟨z, hdz, hzu⟩ := exists_pred hc (x := q) (z := u) (j := 1) (mem_filter.mp hu).2
              have hzA : z ∈ A := by
                rcases oc.tc.hcover z with hA | hB | rfl | rfl
                · exact hA
                · exact False.elim (oc.tc.hno u huA z hB hzu.symm)
                · rw [SimpleGraph.dist_comm] at hdz; omega
                · rw [SimpleGraph.dist_self] at hdz; omega
              exact ⟨z, mem_filter.mpr ⟨hzA, hdz⟩, hzu⟩
            apply layer_three_quarter_bound hc q P L2 U0 (sB - B_eo_pos.card)
            · intro z hz; exact (mem_filter.mp hz).2
            · intro u hu; exact (mem_filter.mp hu).2
            · intro v hv; exact (mem_filter.mp hv).2
            · intro v hv
              have hvA := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
              have hvp2 : G.dist p v = 2 := by have := hU_type v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              obtain ⟨u, hdu, huv⟩ := exists_pred hc (x := q) (z := v) (j := 2) (mem_filter.mp hv).2
              have huA : u ∈ A := by
                rcases oc.tc.hcover u with hA | hB | rfl | rfl
                · exact hA
                · exact False.elim (oc.tc.hno v hvA u hB huv.symm)
                · have := dist_eq_one_iff_adj.mpr huv; omega
                · rw [SimpleGraph.dist_self] at hdu; omega
              obtain ⟨z, hzP, hzu⟩ := hL2_pred u (mem_filter.mpr ⟨huA, hdu⟩)
              exact ⟨z, hzP, u, mem_filter.mpr ⟨huA, hdu⟩, hzu, huv⟩
            · exact hL2_pred
            · intro z hz
              have hzA := (mem_filter.mp hz).1; have hdqz := (mem_filter.mp hz).2
              have hBoo_sub := B_oo_sub_evenOther_of_adj_p hc oc.tc.flipPQ hBoo_type' hzA hdqz
              rw [hBoo_eq] at hBoo_sub
              have hBeop_sub : B_eo_pos ⊆ evenOther G z := by
                intro y hy
                have hy1 := (mem_filter.mp hy).1; have hfy := (mem_filter.mp hy).2
                have hyB := (mem_filter.mp hy1).1; have hqo := (mem_filter.mp hy1).2.2
                have hpos := (oc.tc.dist_pos_A hc hzA).1
                refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hzA (h ▸ hyB), ?_⟩
                rw [oc.tc.cut_dist hc hzA hyB, hdqz]
                unfold fval at hfy
                rw [min_eq_right (by omega)]; obtain ⟨t, ht⟩ := hqo; exact ⟨t + 1, by omega⟩
              have hdisB : Disjoint (pOO G p q B) B_eo_pos := by
                rw [Finset.disjoint_left]; intro y h1 h2
                exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp (mem_filter.mp h2).1).2.1
              have hdisA : Disjoint (pOO G p q B ∪ B_eo_pos) (evenOther G z ∩ (P ∪ L2 ∪ U0)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have hxA : x ∈ A := by
                  have h := (mem_inter.mp hx2).2; simp only [mem_union] at h
                  rcases h with (hP | hL) | hU
                  · exact (mem_filter.mp hP).1
                  · exact (mem_filter.mp hL).1
                  · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hU).1).1).1
                rcases mem_union.mp hx1 with h1 | h2
                · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1
                · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp (mem_filter.mp h2).1).1
              have h1 : (pOO G p q B ∪ B_eo_pos ∪ evenOther G z ∩ (P ∪ L2 ∪ U0)).card ≤ (evenOther G z).card :=
                card_le_card (union_subset (union_subset hBoo_sub hBeop_sub) inter_subset_left)
              rw [card_union_of_disjoint hdisA, card_union_of_disjoint hdisB] at h1
              have h2 := card_evenOther_le hb z
              exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by rw [← add_assoc]; exact h1.trans h2))
          have hL5_cases : (U \ U0).card + (W \ W0).card = 0 ∨ ((U \ U0).card + (W \ W0).card = 1 ∧ 3 ≤ sA) := by
            by_cases h0 : (U \ U0).card + (W \ W0).card = 0
            · exact Or.inl h0
            · exact Or.inr ⟨Nat.le_antisymm hL5_le1 (Nat.pos_of_ne_zero h0), hL5_sA (Nat.pos_of_ne_zero h0)⟩
          have hsB_eq : (pOO G p q B).card + sB = k := Nat.add_sub_of_le hBoo_le
          have hsp_eq : (pEE G p q A).card + (pEO G p q A).card + (pEE G p q B).card + (pEO G p q B).card + sp = k :=
            Nat.add_sub_of_le (by linarith only [hp_bd])
          have hsq_eq : (pEE G p q A).card + (pOE G p q A).card + (pEE G p q B).card + (pOE G p q B).card + sq = k :=
            Nat.add_sub_of_le (by linarith only [hq_bd])
          have he_eq : e = (pEE G p q A).card + (pEE G p q B).card := rfl
          have hbee_le1 : (B_oe_neg.card + B_oe_pos.card) + (B_eo_pos.card + B_eo_neg.card) + (pEE G p q B).card ≤ sB →
              (pEE G p q B).card ≤ 1 := fun hle =>
            card_Bee_le_one_of_Bcard_le hc oc.tc (by linarith only [hle, hBoe_sp, hBeo_sp, hBcard, hsB_eq])
          exact pq0_case3_arith k sB sA (pEE G p q A).card (pEE G p q B).card
            B_oe_neg.card B_oe_pos.card B_eo_pos.card B_eo_neg.card sp sq
            (U \ U0).card (W \ W0).card A_eo_in.card A_oe_in.card U0.card W0.card
            hk hsp1 hsq1 (by linarith only [hslack', he_eq]) hin_le_sA
            (by linarith only [hBoe_sp, hBbounds.1, hsB_eq]) (by linarith only [hBeo_sp, hBbounds.2, hsB_eq])
            hL5_cases
            (by linarith only [hsp_eq, hAeo_card, hU_card, hBeo_sp])
            (by linarith only [hsq_eq, hAoe_card, hW_card, hBoe_sp])
            hU0_cap hW0_cap (by linarith only [hB_ge_add, hBcard, hsB_eq, hBoe_sp, hBeo_sp])
            hbee_le1 hboe_pos_beo hbeo_neg_boe hboe_pos_a hbeo_neg_a hm21 hm12

private lemma branch_3B (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hmin : 3 ≤ G.minDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hBne : (pOO G p q B).Nonempty) : False := by
  by_cases hge2 : ∃ y ∈ pOO G p q B, 2 ≤ fval G p q y
  · obtain ⟨y, hy, hfy⟩ := hge2
    exact branch_3B_ge2 hc hb hk hfloor oc y hy hfy
  · by_cases hle2 : ∃ y ∈ pOO G p q B, fval G p q y ≤ -2
    · obtain ⟨y, hy, hfy⟩ := hle2
      have hy' : y ∈ pOO G q p B := mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2, (mem_filter.mp hy).2.1⟩
      have hfy' : 2 ≤ fval G q p y := by unfold fval at hfy ⊢; omega
      exact branch_3B_ge2 hc hb hk hfloor oc.flipPQ y hy' hfy'
    · push Not at hge2 hle2
      have hf0 : ∀ y ∈ pOO G p q B, fval G p q y = 0 := by
        intro y hy
        have h1 := hge2 y hy; have h2 := hle2 y hy
        obtain ⟨m1, hm1⟩ := (mem_filter.mp hy).2.1
        obtain ⟨m2, hm2⟩ := (mem_filter.mp hy).2.2
        unfold fval at h1 h2 ⊢; omega
      by_cases h11 : ∃ y ∈ pOO G p q B, G.dist p y = 1 ∧ G.dist q y = 1
      · obtain ⟨y0, hy0, hy0_11⟩ := h11
        have hBoo_type : ∀ y ∈ pOO G p q B, (G.dist p y = 1 ∧ G.dist q y = 1) ∨ (G.dist p y = 3 ∧ G.dist q y = 3) := by
          intro y hy
          have h0 := hf0 y hy
          have hyB := (mem_filter.mp hy).1
          have h5 := dist_le_five hc hb p y
          have hne5 : G.dist p y ≠ 5 := by
            intro h5'
            obtain ⟨a0, ha0⟩ := oc.tc.hAne
            have hpos := oc.tc.dist_pos_A hc ha0
            have hd5 := dist_le_five hc hb a0 y
            rw [oc.tc.cut_dist hc ha0 hyB] at hd5
            unfold fval at h0; omega
          obtain ⟨m, hm⟩ := (mem_filter.mp hy).2.1
          unfold fval at h0
          have : G.dist p y = 1 ∨ G.dist p y = 3 := by omega
          rcases this with h1 | h3
          · exact Or.inl ⟨h1, by omega⟩
          · exact Or.inr ⟨h3, by omega⟩
        by_cases hpq : G.Adj p q
        · exact branch_3B_B11_pq1 hc hb hk hmin hfloor oc hBoo_type y0 hy0 hy0_11 hpq
        · exact branch_3B_B11_pq0 hc hb hk hmin hfloor oc hBoo_type y0 hy0 hy0_11 hpq
      · push Not at h11
        exact branch_3B_no_B11 hc hb hk hfloor oc hBne hf0 (fun y hy ⟨h1, h2⟩ => h11 y hy h1 h2)

end Branch3B

section Branch3A

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

-- Step 3A-1: Kill fval yp <= -3 when pOO G p q B = empty
private lemma branch_3A_fval_le3 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hbig : 3 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hB0 : pOO G p q B = ∅)
    (hyp3 : fval G p q yp ≤ -3) : False := by
  classical
  let k := G.secondSmallestDegree
  have hdp5 := dist_le_five hc hb p yp
  have hdq5 := dist_le_five hc hb q yp
  have hpos := oc.tc.swap.dist_pos_A hc oc.hypB
  have hyp_qe : Even (G.dist q yp) := by
    by_contra h
    have hmem : yp ∈ pOO G p q B := mem_filter.mpr ⟨oc.hypB, oc.hyp_o, Nat.not_even_iff_odd.mp h⟩
    rw [hB0] at hmem; simp at hmem
  have hyp14 : G.dist p yp = 1 ∧ G.dist q yp = 4 := by
    unfold fval at hyp3
    obtain ⟨m1, hm1⟩ := oc.hyp_o; obtain ⟨m2, hm2⟩ := hyp_qe; omega
  have hq_mem : q ∈ evenOther G yp := by
    refine mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqB (h ▸ oc.hypB), ?_⟩
    rw [SimpleGraph.dist_comm, hyp14.2]; exact ⟨2, rfl⟩
  let Bad := A.filter (fun u => G.dist p u = 5 ∧ G.dist q u = 1)
  have hBad_le1 : Bad.card ≤ 1 := by
    have hne : p ≠ yp := fun h => oc.tc.hpB (h ▸ oc.hypB)
    have hpair := degree_pair (G := G) p yp hne
    by_cases hphi : k ≤ G.degree p
    · have hsub : Bad ⊆ univ.filter (fun u => G.dist p u = 5) := fun u hu =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1⟩
      exact (card_le_card hsub).trans (card_dist_five_le_one hc hb p hphi)
    · have hyphi : k ≤ G.degree yp := by omega
      have hsub : Bad ⊆ univ.filter (fun u => G.dist yp u = 5) := by
        intro u hu
        have huA := (mem_filter.mp hu).1
        have h51 := (mem_filter.mp hu).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [oc.tc.swap.cut_dist hc oc.hypB huA, hyp14.1, hyp14.2, h51.1, h51.2]; decide
      exact (card_le_card hsub).trans (card_dist_five_le_one hc hb yp hyphi)
  have hcover : A ∪ B ⊆ evenOther G p ∪ evenOther G xp ∪ (evenOther G yp).erase q ∪ Bad := by
    intro w hw
    simp only [mem_union]
    by_cases hpe : Even (G.dist p w)
    · left; left; left
      refine mem_filter.mpr ⟨mem_univ _, ?_, hpe⟩
      intro he; subst he
      rcases mem_union.mp hw with hA | hB
      · exact oc.tc.hpA hA
      · exact oc.tc.hpB hB
    · have hpo : Odd (G.dist p w) := Nat.not_even_iff_odd.mp hpe
      rcases mem_union.mp hw with hA | hB
      · have h5 := dist_le_five hc hb p w
        have hposw := oc.tc.dist_pos_A hc hA
        by_cases hbad : G.dist p w = 5 ∧ G.dist q w = 1
        · right; exact mem_filter.mpr ⟨hA, hbad⟩
        · left; right
          have hle : G.dist p w + 1 ≤ G.dist q w + 4 := by omega
          have hne_q : w ≠ q := fun h => oc.tc.hqA (h ▸ hA)
          refine mem_erase.mpr ⟨hne_q, mem_filter.mpr ⟨mem_univ _,
            fun h => Finset.disjoint_left.mp oc.tc.hAB hA (h ▸ oc.hypB), ?_⟩⟩
          rw [oc.tc.swap.cut_dist hc oc.hypB hA, hyp14.1, hyp14.2, min_eq_left (by omega)]
          obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
      · left; left; right
        have hqe : Even (G.dist q w) := by
          by_contra h
          have hmem : w ∈ pOO G p q B := mem_filter.mpr ⟨hB, hpo, Nat.not_even_iff_odd.mp h⟩
          rw [hB0] at hmem; simp at hmem
        have hle := oc.hBqe w hB hqe
        exact even_cross_of_sum_le hc oc.tc oc.hxpA hB (by linarith [oc.hS1]) (Odd.add_odd oc.hxp_o hpo)
  have hAB : (A ∪ B).card + 2 = Fintype.card V := by
    rw [card_union_of_disjoint oc.tc.hAB]; exact oc.tc.card_sum
  have h1 := card_le_card hcover
  have h2 : (evenOther G p ∪ evenOther G xp ∪ (evenOther G yp).erase q ∪ Bad).card ≤
      (evenOther G p).card + (evenOther G xp).card + ((evenOther G yp).erase q).card + Bad.card := by
    calc _ ≤ (evenOther G p ∪ evenOther G xp ∪ (evenOther G yp).erase q).card + Bad.card := card_union_le _ _
      _ ≤ (evenOther G p ∪ evenOther G xp).card + ((evenOther G yp).erase q).card + Bad.card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (evenOther G p).card + (evenOther G xp).card + ((evenOther G yp).erase q).card + Bad.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have herase : ((evenOther G yp).erase q).card + 1 = (evenOther G yp).card := card_erase_add_one hq_mem
  have hp' := card_evenOther_le hb p
  have hxp' := card_evenOther_le hb xp
  have hyp' := card_evenOther_le hb yp
  omega

-- Step 3A-2: Kill G.dist p q = 2 when pOO G p q B = empty
omit [Nontrivial V] in
private lemma branch_3A_d2 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hB0 : pOO G p q B = ∅)
    (bp bq : V) (hbpB : bp ∈ B) (hbp12 : G.dist p bp = 1 ∧ G.dist q bp = 2)
    (hbqB : bq ∈ B) (hbq21 : G.dist p bq = 2 ∧ G.dist q bq = 1)
    (hpq2 : G.dist p q = 2) : False := by
  classical
  let k := G.secondSmallestDegree
  have hpq_even : Even (G.dist p q) := by rw [hpq2]; exact even_two
  obtain ⟨w, hwp, hwq⟩ := exists_pred hc (x := p) (z := q) (j := 1) hpq2
  have hpw : G.dist p w = 1 := hwp
  have hqw : G.dist q w = 1 := dist_eq_one_iff_adj.mpr hwq.symm
  have hwA : w ∈ A := by
    rcases oc.tc.hcover w with hA | hB | rfl | rfl
    · exact hA
    · exfalso
      have hmem : w ∈ pOO G p q B := mem_filter.mpr ⟨hB, by rw [hpw]; exact odd_one, by rw [hqw]; exact odd_one⟩
      rw [hB0] at hmem; simp at hmem
    · rw [SimpleGraph.dist_self] at hpw; omega
    · rw [SimpleGraph.dist_self] at hqw; omega
  have hf_abs (u : V) : -2 ≤ fval G p q u ∧ fval G p q u ≤ 2 := by
    have h1 := hc.dist_triangle (u := p) (v := q) (w := u)
    have h2 := hc.dist_triangle (u := q) (v := p) (w := u)
    rw [SimpleGraph.dist_comm (u := q) (v := p)] at h2; unfold fval; omega
  let A13 := (pOO G p q A).filter (fun u => fval G p q u = -2)
  let A31 := (pOO G p q A).filter (fun u => fval G p q u = 2)
  let A00 := (pOO G p q A).filter (fun u => fval G p q u = 0)
  have hAoo_eq : pOO G p q A = A13 ∪ A31 ∪ A00 := by
    ext u; simp only [A13, A31, A00, mem_union, mem_filter]
    constructor
    · intro hu
      have habs := hf_abs u
      obtain ⟨m1, hm1⟩ := (mem_filter.mp hu).2.1; obtain ⟨m2, hm2⟩ := (mem_filter.mp hu).2.2
      unfold fval at habs ⊢
      have : (G.dist p u : ℤ) - G.dist q u = -2 ∨ (G.dist p u : ℤ) - G.dist q u = 2 ∨ (G.dist p u : ℤ) - G.dist q u = 0 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hu, h⟩)
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · exact Or.inr ⟨hu, h⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint A13 A31 := by
    rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd2 : Disjoint (A13 ∪ A31) A00 := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    · rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hAoo_card : (pOO G p q A).card = A13.card + A31.card + A00.card := by
    rw [hAoo_eq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  -- (1) E'(bp): insert q (pOE A U A13 U A00) subset evenOther bp
  have hbp_bd : (pOE G p q A).card + A13.card + A00.card + 1 ≤ k := by
    have hsub : insert q (pOE G p q A ∪ A13 ∪ A00) ⊆ evenOther G bp := by
      intro u hu
      simp only [mem_insert, mem_union] at hu
      rcases hu with rfl | (hoe | h13) | h00
      · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqB (h ▸ hbpB), by rw [SimpleGraph.dist_comm, hbp12.2]; exact even_two⟩
      · have huA := (mem_filter.mp hoe).1
        have hpo := (mem_filter.mp hoe).2.1; have hqe := (mem_filter.mp hoe).2.2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2]
        by_cases hle : 1 + G.dist p u ≤ 2 + G.dist q u
        · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
        · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqe; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp (mem_filter.mp h13).1).1
        have hpo := (mem_filter.mp (mem_filter.mp h13).1).2.1
        have hf := (mem_filter.mp h13).2; unfold fval at hf
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2, min_eq_left (by omega)]
        obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp (mem_filter.mp h00).1).1
        have hpo := (mem_filter.mp (mem_filter.mp h00).1).2.1
        have hf := (mem_filter.mp h00).2; unfold fval at hf
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2, min_eq_left (by omega)]
        obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
    have hd_oe_13 : Disjoint (pOE G p q A) A13 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.2) (mem_filter.mp h1).2.2
    have hd_12_00 : Disjoint (pOE G p q A ∪ A13) A00 := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.2) (mem_filter.mp h1).2.2
      · rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hq_not : q ∉ pOE G p q A ∪ A13 ∪ A00 := by
      intro h; simp only [mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact oc.tc.hqA (mem_filter.mp h1).1
      · exact oc.tc.hqA (mem_filter.mp (mem_filter.mp h2).1).1
      · exact oc.tc.hqA (mem_filter.mp (mem_filter.mp h3).1).1
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hq_not, card_union_of_disjoint hd_12_00, card_union_of_disjoint hd_oe_13] at h1
    have := card_evenOther_le hb bp; omega
  -- (2) E'(bq): insert p (pEO A U A31 U A00) subset evenOther bq
  have hbq_bd : (pEO G p q A).card + A31.card + A00.card + 1 ≤ k := by
    have hsub : insert p (pEO G p q A ∪ A31 ∪ A00) ⊆ evenOther G bq := by
      intro u hu
      simp only [mem_insert, mem_union] at hu
      rcases hu with rfl | (heo | h31) | h00
      · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hpB (h ▸ hbqB), by rw [SimpleGraph.dist_comm, hbq21.1]; exact even_two⟩
      · have huA := (mem_filter.mp heo).1
        have hpe := (mem_filter.mp heo).2.1; have hqo := (mem_filter.mp heo).2.2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2]
        by_cases hle : 2 + G.dist p u ≤ 1 + G.dist q u
        · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpe; exact ⟨m + 1, by omega⟩
        · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp (mem_filter.mp h31).1).1
        have hqo := (mem_filter.mp (mem_filter.mp h31).1).2.2
        have hf := (mem_filter.mp h31).2; unfold fval at hf
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, min_eq_right (by omega)]
        obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp (mem_filter.mp h00).1).1
        have hqo := (mem_filter.mp (mem_filter.mp h00).1).2.2
        have hf := (mem_filter.mp h00).2; unfold fval at hf
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, min_eq_right (by omega)]
        obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
    have hd_eo_31 : Disjoint (pEO G p q A) A31 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.1) (mem_filter.mp h1).2.1
    have hd_12_00 : Disjoint (pEO G p q A ∪ A31) A00 := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h2).1).2.1) (mem_filter.mp h1).2.1
      · rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hp_not : p ∉ pEO G p q A ∪ A31 ∪ A00 := by
      intro h; simp only [mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact oc.tc.hpA (mem_filter.mp h1).1
      · exact oc.tc.hpA (mem_filter.mp (mem_filter.mp h2).1).1
      · exact oc.tc.hpA (mem_filter.mp (mem_filter.mp h3).1).1
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hp_not, card_union_of_disjoint hd_12_00, card_union_of_disjoint hd_eo_31] at h1
    have := card_evenOther_le hb bq; omega
  -- (3) E'(w): insert bp (insert bq (A13 U A31)) subset evenOther w
  have hw_bd : A13.card + A31.card + 2 ≤ k := by
    have hbp_ne_bq : bp ≠ bq := fun h => by subst h; omega
    have hsub : insert bp (insert bq (A13 ∪ A31)) ⊆ evenOther G w := by
      intro u hu
      simp only [mem_insert, mem_union] at hu
      rcases hu with rfl | rfl | h13 | h31
      · refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hbpB), ?_⟩
        rw [oc.tc.cut_dist hc hwA hbpB, hpw, hqw, hbp12.1, hbp12.2]; decide
      · refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hbqB), ?_⟩
        rw [oc.tc.cut_dist hc hwA hbqB, hpw, hqw, hbq21.1, hbq21.2]; decide
      · have huA := (mem_filter.mp (mem_filter.mp h13).1).1
        have hpo := (mem_filter.mp (mem_filter.mp h13).1).2.1
        have hf := (mem_filter.mp h13).2; unfold fval at hf
        have htri1 := hc.dist_triangle (u := w) (v := p) (w := u)
        have htri2 := hc.dist_triangle (u := q) (v := w) (w := u)
        rw [SimpleGraph.dist_comm (u := w) (v := p)] at htri1
        have hd : G.dist w u = 1 + G.dist p u := by omega
        refine mem_filter.mpr ⟨mem_univ _, fun h => by subst h; omega, ?_⟩
        rw [hd]; obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp (mem_filter.mp h31).1).1
        have hqo := (mem_filter.mp (mem_filter.mp h31).1).2.2
        have hf := (mem_filter.mp h31).2; unfold fval at hf
        have htri1 := hc.dist_triangle (u := w) (v := q) (w := u)
        have htri2 := hc.dist_triangle (u := p) (v := w) (w := u)
        rw [SimpleGraph.dist_comm (u := w) (v := q)] at htri1
        have hd : G.dist w u = 1 + G.dist q u := by omega
        refine mem_filter.mpr ⟨mem_univ _, fun h => by subst h; omega, ?_⟩
        rw [hd]; obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
    have hnot (b : V) (hbB : b ∈ B) : b ∉ A13 ∪ A31 := by
      intro h; rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp (mem_filter.mp h1).1).1 hbB
      · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp (mem_filter.mp h2).1).1 hbB
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hbp_ne_bq, hnot bp hbpB]),
        card_insert_of_notMem (hnot bq hbqB), card_union_of_disjoint hd1] at h1
    have := card_evenOther_le hb w; omega
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  rw [if_pos hpq_even] at hp_bd hq_bd
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  rw [hB0, card_empty, add_zero] at hBcard
  have hVcard := oc.tc.card_sum
  omega

-- Pure Nat Boolean verifier for Branch 3A, d(p,q) = 3, 7 <= k <= 11
private def ceilDiv (a b : ℕ) : ℕ :=
  if a = 0 then 0 else (a + b - 1) / b

-- mode: 0 = min_x, 1 = min_y, 2 = t32_pos, 3 = t23_pos
private def dValid (k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
    capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb mode : ℕ) : Bool :=
  let cap_x := min a1 capX
  let cap_y := min a2 capY
  let must_be_hi := (mode ≤ 1 && rem_low_D < m) || (rem_low_D = 0)
  (List.range cap_x).any fun x1_0 =>
    let x1 := x1_0 + 1
    (List.range cap_y).any fun y1_0 =>
      let y1 := y1_0 + 1
      (x1 + (m - 1) * cap_x ≥ e1_lb) &&
      (y1 + (m - 1) * cap_y ≥ e2_lb) &&
      (let t23_lo := if mode = 3 then 1 else 0
       let t32_lo := if mode = 2 then 1 else 0
       (List.range (aeo3 + 1)).any fun t23 =>
         (t23 ≥ t23_lo) &&
         (List.range (aoe3 + 1)).any fun t32 =>
           (t32 ≥ t32_lo) &&
           (List.range (a33 + 1)).any fun t33 =>
             let X1 := x1 + t23 + t33
             let Y1 := y1 + t32 + t33
             let d1_is_hi := X1 + Y1 + (m - 1) ≥ k + t33
             (X1 ≤ capX) && (Y1 ≤ capY) &&
             (!must_be_hi || d1_is_hi) &&
             (d1_is_hi || rem_low_D ≥ 1) &&
             (let rem_low_other := if d1_is_hi then rem_low_D else rem_low_D - 1
              (List.range (a14 + 1)).any fun a14_u =>
                let a14_d := a14 - a14_u
                (List.range (a41 + 1)).any fun a41_z =>
                  let a41_d := a41 - a41_z
                  let c1_0 := (boe + Y1 + a14_u + a1) - (k + x1)
                  let c2_0 := (beo + X1 + a41_z + a2) - (k + y1)
                  (bee + 2 + a14_d + a41_d + c1_0 + c2_0 ≤ k) &&
                  (let u1_hi := lA1 < x1
                   let z1_hi := lA2 < y1
                   let c1_hi := min (a1 - x1) (k - (bee + 2 + a14_d + a41_d + c2_0))
                   (List.range (c1_hi + 1 - c1_0)).any fun dc1 =>
                     let c1 := c1_0 + dc1
                     let c2_hi := min (a2 - y1) (k - (bee + 2 + a14_d + a41_d + c1))
                     (List.range (c2_hi + 1 - c2_0)).any fun dc2 =>
                       let c2 := c2_0 + dc2
                       let r1 := a1 - x1 - c1
                       let r2 := a2 - y1 - c2
                       let rem2 := a2 - y1
                       let e_out1 := (rem2 - lA2) * min_dv + min lA2 rem2
                       let m1_min := max (ceilDiv e_out1 cap_y) (if lA2 < rem2 then min_dv else if 0 < rem2 then 1 else 0)
                       let s1_ok :=
                         if rem2 = 0 || boe + Y1 + a14_u + r1 + 2 ≤ k then
                           (!u1_hi) || (a1 - r1 + m + aee_p + aeo3 + a14 ≥ k)
                         else if boe + Y1 + a14_u + r1 = k then
                           (r1 ≥ 1) && (m1_min ≤ m - 1) &&
                           (c1 ≤ (m - 1 - m1_min) * cap_x) &&
                           (x1 + m1_min * min cap_x r1 + (m - 1 - m1_min) * cap_x ≥ e1_lb) &&
                           ((!u1_hi) || (a1 - r1 + (m - m1_min) + aee_p + aeo3 + a14 ≥ k)) &&
                           (let is_low1 := (min capX (r1 + aeo3 + a33) + capY + (m - 1) < k) ||
                                           (mode = 0 && rem_low_D < m && r1 < x1)
                            (!is_low1) || (m1_min ≤ rem_low_other))
                         else -- slack1 = 1
                           if r1 ≥ 1 then
                             (!u1_hi) || (a1 - r1 + m + aee_p + aeo3 + a14 ≥ k)
                           else
                             ((!u1_hi) || (a1 + m + aee_p + aeo3 + a14 ≥ k)) &&
                             ((rem2 ≤ 1) || (m1_min ≤ 1) ||
                              ((m1_min ≤ m - 1) &&
                               (c1 ≤ (m - 1 - m1_min) * cap_x) &&
                               (x1 + m1_min + (m - 1 - m1_min) * cap_x ≥ e1_lb) &&
                               (let is_low1_1 := (min capX (1 + aeo3 + a33) + capY + (m - 1) < k) ||
                                                 (mode = 0 && rem_low_D < m && 1 < x1)
                                (!is_low1_1) || (m1_min ≤ rem_low_other))))
                       let rem1 := a1 - x1
                       let e_out2 := (rem1 - lA1) * min_du + min lA1 rem1
                       let m2_min := max (ceilDiv e_out2 cap_x) (if lA1 < rem1 then min_du else if 0 < rem1 then 1 else 0)
                       let s2_ok :=
                         if rem1 = 0 || beo + X1 + a41_z + r2 + 2 ≤ k then
                           (!z1_hi) || (a2 - r2 + m + aee_q + aoe3 + a41 ≥ k)
                         else if beo + X1 + a41_z + r2 = k then
                           (r2 ≥ 1) && (m2_min ≤ m - 1) &&
                           (c2 ≤ (m - 1 - m2_min) * cap_y) &&
                           (y1 + m2_min * min cap_y r2 + (m - 1 - m2_min) * cap_y ≥ e2_lb) &&
                           ((!z1_hi) || (a2 - r2 + (m - m2_min) + aee_q + aoe3 + a41 ≥ k)) &&
                           (let is_low2 := (capX + min capY (r2 + aoe3 + a33) + (m - 1) < k) ||
                                           (mode = 1 && rem_low_D < m && r2 < y1)
                            (!is_low2) || (m2_min ≤ rem_low_other))
                         else -- slack2 = 1
                           if r2 ≥ 1 then
                             (!z1_hi) || (a2 - r2 + m + aee_q + aoe3 + a41 ≥ k)
                           else
                             ((!z1_hi) || (a2 + m + aee_q + aoe3 + a41 ≥ k)) &&
                             ((rem1 ≤ 1) || (m2_min ≤ 1) ||
                              ((m2_min ≤ m - 1) &&
                               (c2 ≤ (m - 1 - m2_min) * cap_y) &&
                               (y1 + m2_min + (m - 1 - m2_min) * cap_y ≥ e2_lb) &&
                               (let is_low2_1 := (capX + min capY (1 + aoe3 + a33) + (m - 1) < k) ||
                                                 (mode = 1 && rem_low_D < m && 1 < y1)
                                (!is_low2_1) || (m2_min ≤ rem_low_other))))
                       s1_ok && s2_ok)))

private def d3Cap (m b a k : ℕ) : ℕ :=
  if 2 ≤ m ∧ k < b + a then k - b - 1 else k - b

private def d3LowB (a33 l5p l5q Bc bee boe beo k : ℕ) : ℕ :=
  (if a33 = 1 ∨ l5p + l5q = 1 then 1 else 0) +
  (if Bc ≤ k then bee else 0) +
  (if Bc < k then boe + beo else 0)

private def d3LowEe (a44 ap aq a1 a2 ar aeo3 aoe3 aeo aoe a33 l5p l5q k : ℕ) : ℕ :=
  a44 +
  (if 0 < ap ∧ a1 + (ar - 1) + aeo3 + aoe + a33 + l5p < k then ap else 0) +
  (if 0 < aq ∧ a2 + (ar - 1) + aoe3 + aeo + a33 + l5q < k then aq else 0)

private def d3Low14 (a14 a1 ap aeo3 aoe k : ℕ) : ℕ :=
  if 0 < a14 ∧ a1 + ap + aeo3 + aoe < k then a14 else 0

private def d3WinD (a33 ar aeo3 aoe3 : ℕ) : ℕ :=
  if a33 = 1 then 3 - (ar + aeo3 + aoe3) else 0

private def d3Elb (a l md : ℕ) : ℕ :=
  (a - l) * md + l

private def d3MaxSum (w a cap m cap_a : ℕ) : ℕ :=
  w * min a (cap - 1) + (m - w) * cap_a

private def check3A_leaf (k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 l5p l5q
    aoe aeo m rem_ee aee_p aee_q capX capY rem_low lA1 lA2 lOE3 lEO3 : ℕ) : Bool :=
  let min_du := max 1 (k - (a1 + aee_p + aeo3 + a14))
  let min_dv := max 1 (k - (a2 + aee_q + aoe3 + a41))
  let w_in_D := d3WinD a33 rem_ee aeo3 aoe3
  let max_sum_x := d3MaxSum w_in_D a1 capX m (min a1 capX)
  let max_sum_y := d3MaxSum w_in_D a2 capY m (min a2 capY)
  let rem_low_D := rem_low - lA1 - lA2 - lOE3 - lEO3
  let e1_lb := d3Elb a1 lA1 min_du
  let e2_lb := d3Elb a2 lA2 min_dv
  let maxX := min capX (a1 + aeo3 + a33)
  let maxY := min capY (a2 + aoe3 + a33)
  let ok :=
    (e1_lb ≤ max_sum_x) && (e2_lb ≤ max_sum_y) &&
    (m ≤ rem_low_D || maxX + maxY + (m - 1) ≥ k) &&
    dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
      capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 0 &&
    dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
      capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 1 &&
    (!(lOE3 < aoe3 && a2 + rem_ee + aeo + (aoe - 1) + a33 + (l5p + l5q) < k) ||
      dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
        capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 2) &&
    (!(lEO3 < aeo3 && a1 + rem_ee + aoe + (aeo - 1) + a33 + (l5p + l5q) < k) ||
      dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
        capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 3)
  !ok

private def check3A_s3 (k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 l5p l5q
    aoe aeo m rem_ee capX capY low_B aee_p aee_q : ℕ) : Bool :=
  let aee_44 := rem_ee - aee_p - aee_q
  let low_fixed := low_B + d3LowEe aee_44 aee_p aee_q a1 a2 rem_ee aeo3 aoe3 aeo aoe a33 l5p l5q k +
    d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k
  if low_fixed > 1 then true else
  let rem_low := 1 - low_fixed
  (List.range (rem_low + 1)).all fun lA1 =>
    (List.range (rem_low - lA1 + 1)).all fun lA2 =>
      (List.range (min aoe3 (rem_low - lA1 - lA2) + 1)).all fun lOE3 =>
        (List.range (min aeo3 (rem_low - lA1 - lA2 - lOE3) + 1)).all fun lEO3 =>
          check3A_leaf k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 l5p l5q
            aoe aeo m rem_ee aee_p aee_q capX capY rem_low lA1 lA2 lOE3 lEO3

private def check3A_s2 (k aee bee aeo aoe a33 l5p l5q a1 a2 boe beo low_B a14 a41 : ℕ) : Bool :=
  let aoe3 := aoe - a14
  let aeo3 := aeo - a41
  if a1 + a2 + boe + beo + bee + 2 + a14 + a41 > 3 * k then true else
  (List.range aee).all fun m0 =>
    let m := m0 + 1
    let rem_ee := aee - m
    if (l5p + l5q = 1 && rem_ee + aeo3 + aoe3 < 3) || (a33 = 1 && aee + aeo3 + aoe3 < 3) then true else
    let capX := d3Cap m beo a1 k
    let capY := d3Cap m boe a2 k
    if min a1 capX < 1 || min a2 capY < 1 then true else
    (List.range (rem_ee + 1)).all fun aee_p =>
      (List.range (rem_ee - aee_p + 1)).all fun aee_q =>
        check3A_s3 k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 l5p l5q
          aoe aeo m rem_ee capX capY low_B aee_p aee_q

private def check3A_s1 (k sp sq s1 s2 aee bee aeo aoe a33 l5p l5q : ℕ) : Bool :=
  let ok_base :=
    (a33 = 0 || aee + aeo + aoe ≥ 3) &&
    (1 + s1 + aoe + a33 + l5p ≤ k) &&
    (1 + s2 + aeo + a33 + l5q ≤ k) &&
    (sq + aee + bee + aoe ≤ k) &&
    (sp + aee + bee + aeo ≤ k)
  if !ok_base then true else
  let a1 := k - 1 - s1 - aoe - a33 - l5p
  let a2 := k - 1 - s2 - aeo - a33 - l5q
  let boe := k - sq - aee - bee - aoe
  let beo := k - sp - aee - bee - aeo
  let low_B := d3LowB a33 l5p l5q (boe + beo + bee) bee boe beo k
  if low_B > 1 then true else
  (List.range (aoe + 1)).all fun a14 =>
    (List.range (aeo + 1)).all fun a41 =>
      check3A_s2 k aee bee aeo aoe a33 l5p l5q a1 a2 boe beo low_B a14 a41

private def check3A_d3_ok : Bool :=
  (List.range 5).all fun dk =>
    (List.range 6).all fun sp =>
      (List.range (6 - sp)).all fun sq =>
        (List.range (6 - sp - sq)).all fun s1 =>
          (List.range (6 - sp - sq - s1)).all fun s2 =>
            (List.range (5 - (sp + sq + s1 + s2))).all fun aee0 =>
              (List.range (6 - (sp + sq + s1 + s2) - (aee0 + 1))).all fun bee =>
                (List.range (6 - (sp + sq + s1 + s2) - (aee0 + 1) - bee)).all fun aeo =>
                  (List.range (6 - (sp + sq + s1 + s2) - (aee0 + 1) - bee - aeo)).all fun aoe =>
                    (List.range (min 2 (6 - (sp + sq + s1 + s2) - (aee0 + 1) - bee - aeo - aoe))).all fun a33 =>
                      (List.range (if a33 = 1 then 1 else 2)).all fun l5p =>
                        (List.range (if a33 = 1 || l5p = 1 then 1 else 2)).all fun l5q =>
                          check3A_s1 (7 + dk) sp sq s1 s2 (aee0 + 1) bee aeo aoe a33 l5p l5q

private theorem check3A_d3_true : check3A_d3_ok = true := by decide

private lemma all_range_apply {n : ℕ} {f : ℕ → Bool}
    (h : (List.range n).all f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private lemma d3_check_contra
    (k sp sq s1 s2 aee bee aeo aoe boe beo a1 a2 a33 l5p l5q Bcard
      a14 aoe3 a41 aeo3 m aee_rem aee_p aee_q aee_44 lA1 lA2 lOE3 lEO3 : ℕ)
    (hk7 : 7 ≤ k) (hk11 : k ≤ 11) (haee_pos : 1 ≤ aee)
    (hST : sp + sq + s1 + s2 + (aee + bee + aeo + aoe + a33) ≤ 5)
    (hspec : a33 + l5p + l5q ≤ 1)
    (ha1 : 1 + s1 + aoe + a33 + l5p + a1 = k)
    (ha2 : 1 + s2 + aeo + a33 + l5q + a2 = k)
    (hboe : sq + aee + bee + aoe + boe = k)
    (hbeo : sp + aee + bee + aeo + beo = k)
    (hBc : boe + beo + bee = Bcard)
    (haoe_s : a14 + aoe3 = aoe) (haeo_s : a41 + aeo3 = aeo)
    (hcov3 : a1 + a2 + boe + beo + bee + 2 + a14 + a41 ≤ 3 * k)
    (hm_pos : 1 ≤ m) (hrem_s : m + aee_rem = aee)
    (hrem_p : aee_p + aee_q + aee_44 = aee_rem)
    (hL5 : l5p + l5q = 1 → 3 ≤ aee_rem + aeo3 + aoe3)
    (hA33 : a33 = 1 → 3 ≤ aee + aeo3 + aoe3)
    (hcx_pos : 1 ≤ min a1 (d3Cap m beo a1 k))
    (hcy_pos : 1 ≤ min a2 (d3Cap m boe a2 k))
    (hlow_b : d3LowB a33 l5p l5q Bcard bee boe beo k +
      d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
      d3Low14 a14 a1 aee_p aeo3 aoe k +
      d3Low14 a41 a2 aee_q aoe3 aeo k + lA1 + lA2 + lOE3 + lEO3 ≤ 1)
    (hlOE3_le : lOE3 ≤ aoe3) (hlEO3_le : lEO3 ≤ aeo3)
    (he1 : d3Elb a1 lA1 (max 1 (k - (a1 + aee_p + aeo3 + a14))) ≤
      d3MaxSum (d3WinD a33 aee_rem aeo3 aoe3) a1 (d3Cap m beo a1 k) m (min a1 (d3Cap m beo a1 k)))
    (he2 : d3Elb a2 lA2 (max 1 (k - (a2 + aee_q + aoe3 + a41))) ≤
      d3MaxSum (d3WinD a33 aee_rem aeo3 aoe3) a2 (d3Cap m boe a2 k) m (min a2 (d3Cap m boe a2 k)))
    (hD_hi : m ≤ 1 - (d3LowB a33 l5p l5q Bcard bee boe beo k +
        d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
        d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k) - lA1 - lA2 - lOE3 - lEO3 ∨
      k ≤ min (d3Cap m beo a1 k) (a1 + aeo3 + a33) + min (d3Cap m boe a2 k) (a2 + aoe3 + a33) + (m - 1))
    (hm0 : dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
      (d3Cap m beo a1 k) (d3Cap m boe a2 k)
      (1 - (d3LowB a33 l5p l5q Bcard bee boe beo k +
        d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
        d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k) - lA1 - lA2 - lOE3 - lEO3)
      lA1 lA2 (max 1 (k - (a1 + aee_p + aeo3 + a14))) (max 1 (k - (a2 + aee_q + aoe3 + a41)))
      (d3Elb a1 lA1 (max 1 (k - (a1 + aee_p + aeo3 + a14))))
      (d3Elb a2 lA2 (max 1 (k - (a2 + aee_q + aoe3 + a41)))) 0 = true)
    (hm1 : dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
      (d3Cap m beo a1 k) (d3Cap m boe a2 k)
      (1 - (d3LowB a33 l5p l5q Bcard bee boe beo k +
        d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
        d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k) - lA1 - lA2 - lOE3 - lEO3)
      lA1 lA2 (max 1 (k - (a1 + aee_p + aeo3 + a14))) (max 1 (k - (a2 + aee_q + aoe3 + a41)))
      (d3Elb a1 lA1 (max 1 (k - (a1 + aee_p + aeo3 + a14))))
      (d3Elb a2 lA2 (max 1 (k - (a2 + aee_q + aoe3 + a41)))) 1 = true)
    (hm2 : lOE3 < aoe3 ∧ a2 + aee_rem + aeo + (aoe - 1) + a33 + (l5p + l5q) < k →
      dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
        (d3Cap m beo a1 k) (d3Cap m boe a2 k)
        (1 - (d3LowB a33 l5p l5q Bcard bee boe beo k +
          d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
          d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k) - lA1 - lA2 - lOE3 - lEO3)
        lA1 lA2 (max 1 (k - (a1 + aee_p + aeo3 + a14))) (max 1 (k - (a2 + aee_q + aoe3 + a41)))
        (d3Elb a1 lA1 (max 1 (k - (a1 + aee_p + aeo3 + a14))))
        (d3Elb a2 lA2 (max 1 (k - (a2 + aee_q + aoe3 + a41)))) 2 = true)
    (hm3 : lEO3 < aeo3 ∧ a1 + aee_rem + aoe + (aeo - 1) + a33 + (l5p + l5q) < k →
      dValid k a1 a2 boe beo bee a14 aoe3 a41 aeo3 a33 aee_p aee_q m
        (d3Cap m beo a1 k) (d3Cap m boe a2 k)
        (1 - (d3LowB a33 l5p l5q Bcard bee boe beo k +
          d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
          d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k) - lA1 - lA2 - lOE3 - lEO3)
        lA1 lA2 (max 1 (k - (a1 + aee_p + aeo3 + a14))) (max 1 (k - (a2 + aee_q + aoe3 + a41)))
        (d3Elb a1 lA1 (max 1 (k - (a1 + aee_p + aeo3 + a14))))
        (d3Elb a2 lA2 (max 1 (k - (a2 + aee_q + aoe3 + a41)))) 3 = true) : False := by
  have b1 : k - 7 < 5 := by clear * - hk7 hk11; omega
  have b2 : sp < 6 := by clear * - hST; omega
  have b3 : sq < 6 - sp := by clear * - hST; omega
  have b4 : s1 < 6 - sp - sq := by clear * - hST; omega
  have b5 : s2 < 6 - sp - sq - s1 := by clear * - hST; omega
  have b6 : aee - 1 < 5 - (sp + sq + s1 + s2) := by clear * - hST haee_pos; omega
  have haee_rw : aee - 1 + 1 = aee := by clear * - haee_pos; omega
  have hk_rw : 7 + (k - 7) = k := by clear * - hk7; omega
  have b7 : bee < 6 - (sp + sq + s1 + s2) - (aee - 1 + 1) := by clear * - hST haee_pos; omega
  have b8 : aeo < 6 - (sp + sq + s1 + s2) - (aee - 1 + 1) - bee := by clear * - hST haee_pos; omega
  have b9 : aoe < 6 - (sp + sq + s1 + s2) - (aee - 1 + 1) - bee - aeo := by clear * - hST haee_pos; omega
  have b10 : a33 < min 2 (6 - (sp + sq + s1 + s2) - (aee - 1 + 1) - bee - aeo - aoe) := by clear * - hST haee_pos hspec; omega
  have b11 : l5p < if a33 = 1 then 1 else 2 := by clear * - hspec; split_ifs <;> omega
  have b12 : l5q < if a33 = 1 || l5p = 1 then 1 else 2 := by clear * - hspec; simp only [Bool.or_eq_true, decide_eq_true_eq]; split_ifs <;> omega
  have hok_base : ((decide (a33 = 0) || decide (aee + aeo + aoe ≥ 3)) &&
      decide (1 + s1 + aoe + a33 + l5p ≤ k) &&
      decide (1 + s2 + aeo + a33 + l5q ≤ k) &&
      decide (sq + aee + bee + aoe ≤ k) &&
      decide (sp + aee + bee + aeo ≤ k)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, by clear * - ha1; omega⟩, by clear * - ha2; omega⟩, by clear * - hboe; omega⟩, by clear * - hbeo; omega⟩
    by_cases h33 : a33 = 0
    · exact Or.inl h33
    · right; have h33' := hA33 (by clear * - hspec h33; omega); clear * - h33' haoe_s haeo_s; omega
  have ha1_eq : k - 1 - s1 - aoe - a33 - l5p = a1 := by clear * - ha1; omega
  have ha2_eq : k - 1 - s2 - aeo - a33 - l5q = a2 := by clear * - ha2; omega
  have hboe_eq : k - sq - aee - bee - aoe = boe := by clear * - hboe; omega
  have hbeo_eq : k - sp - aee - bee - aeo = beo := by clear * - hbeo; omega
  have hlowB_ok : ¬(d3LowB a33 l5p l5q Bcard bee boe beo k > 1) := by clear * - hlow_b; omega
  have b13 : a14 < aoe + 1 := by clear * - haoe_s; omega
  have b14 : a41 < aeo + 1 := by clear * - haeo_s; omega
  have haoe3_eq : aoe - a14 = aoe3 := by clear * - haoe_s; omega
  have haeo3_eq : aeo - a41 = aeo3 := by clear * - haeo_s; omega
  have hcov3_ok : ¬(a1 + a2 + boe + beo + bee + 2 + a14 + a41 > 3 * k) := by clear * - hcov3; omega
  have b15 : m - 1 < aee := by clear * - hm_pos hrem_s; omega
  have hm_rw : m - 1 + 1 = m := by clear * - hm_pos; omega
  have hrem_eq : aee - m = aee_rem := by clear * - hrem_s; omega
  have hbad_l5_33 : ¬(((decide (l5p + l5q = 1) && decide (aee_rem + aeo3 + aoe3 < 3)) ||
      (decide (a33 = 1) && decide (aee + aeo3 + aoe3 < 3))) = true) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_lt]
    exact ⟨hL5, hA33⟩
  have hcap_ge1 : ¬((decide (min a1 (d3Cap m beo a1 k) < 1) || decide (min a2 (d3Cap m boe a2 k) < 1)) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hcx_pos, hcy_pos⟩
  have b16 : aee_p < aee_rem + 1 := by clear * - hrem_p; omega
  have b17 : aee_q < aee_rem - aee_p + 1 := by clear * - hrem_p; omega
  have haee44_eq : aee_rem - aee_p - aee_q = aee_44 := by clear * - hrem_p; omega
  have hlowf_ok : ¬(d3LowB a33 l5p l5q Bcard bee boe beo k +
      d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
      d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k > 1) := by clear * - hlow_b; omega
  let low_f := d3LowB a33 l5p l5q Bcard bee boe beo k +
      d3LowEe aee_44 aee_p aee_q a1 a2 aee_rem aeo3 aoe3 aeo aoe a33 l5p l5q k +
      d3Low14 a14 a1 aee_p aeo3 aoe k + d3Low14 a41 a2 aee_q aoe3 aeo k
  have b18 : lA1 < 1 - low_f + 1 := by clear * - hlow_b; omega
  have b19 : lA2 < 1 - low_f - lA1 + 1 := by clear * - hlow_b; omega
  have b20 : lOE3 < min aoe3 (1 - low_f - lA1 - lA2) + 1 := by clear * - hlow_b hlOE3_le; omega
  have b21 : lEO3 < min aeo3 (1 - low_f - lA1 - lA2 - lOE3) + 1 := by clear * - hlow_b hlEO3_le; omega
  have h : check3A_d3_ok = true := check3A_d3_true
  unfold check3A_d3_ok at h
  replace h := all_range_apply h b1
  replace h := all_range_apply h b2
  replace h := all_range_apply h b3
  replace h := all_range_apply h b4
  replace h := all_range_apply h b5
  replace h := all_range_apply h b6
  replace h := all_range_apply h b7
  replace h := all_range_apply h b8
  replace h := all_range_apply h b9
  replace h := all_range_apply h b10
  replace h := all_range_apply h b11
  replace h := all_range_apply h b12
  rw [hk_rw, haee_rw] at h
  unfold check3A_s1 at h
  dsimp only [] at h
  rw [if_neg (by simp [hok_base]), ha1_eq, ha2_eq, hboe_eq, hbeo_eq, hBc, if_neg hlowB_ok] at h
  replace h := all_range_apply h b13
  replace h := all_range_apply h b14
  unfold check3A_s2 at h
  dsimp only [] at h
  rw [haoe3_eq, haeo3_eq, if_neg hcov3_ok] at h
  replace h := all_range_apply h b15
  rw [hm_rw, hrem_eq, if_neg hbad_l5_33, if_neg hcap_ge1] at h
  replace h := all_range_apply h b16
  replace h := all_range_apply h b17
  unfold check3A_s3 at h
  dsimp only [] at h
  rw [haee44_eq, if_neg hlowf_ok] at h
  replace h := all_range_apply h b18
  replace h := all_range_apply h b19
  replace h := all_range_apply h b20
  replace h := all_range_apply h b21
  unfold check3A_leaf at h
  dsimp only [] at h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with (((((hc | hc) | ⟨h1', h2'⟩) | hc) | hc) | ⟨⟨h1', h2'⟩, h3'⟩) | ⟨⟨h1', h2'⟩, h3'⟩
  · exact hc he1
  · exact hc he2
  · rcases hD_hi with hd1 | hd2
    · exact h1' hd1
    · exact h2' hd2
  · rw [hm0] at hc; exact Bool.noConfusion hc
  · rw [hm1] at hc; exact Bool.noConfusion hc
  · rw [hm2 ⟨h1', h2'⟩] at h3'; exact Bool.noConfusion h3'
  · rw [hm3 ⟨h1', h2'⟩] at h3'; exact Bool.noConfusion h3'


-- Helper: when d(p, q) = 3 and pOO B = empty, every vertex in A(3,5) or A(5,3) has degree < k.
private lemma d3_l5_low_deg (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    (bq : V) (hbqB : bq ∈ B) (hbq21 : G.dist p bq = 2 ∧ G.dist q bq = 1)
    {u : V} (huA : u ∈ A) (hpu : G.dist p u = 3) (hqu : G.dist q u = 5) :
    G.degree u < G.secondSmallestDegree := by
  have h1 := five_endpoints hc hb q u hqu
  have hd : G.dist bq u = 5 := by
    rw [tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, hpu, hqu]; decide
  have h2 := five_endpoints hc hb bq u hd
  have hne : bq ≠ q := fun h => tc.hqB (h ▸ hbqB)
  have hpair := degree_pair (G := G) bq q hne
  omega

-- Helper: in Branch 3A d(p,q)=3, every u in A(1,3) has B_oe subset evenOther u.
omit [Nontrivial V] in
private lemma d3_Boe_sub_evenOther_A1 (hc : G.Connected)
    {A B : Finset V} {p q xp xq yp yq : V} (oc : OrientedCut G A B p q xp xq yp yq)
    (_hyp1 : fval G p q yp = -1) (hyq1 : fval G p q yq = 1)
    {u : V} (huA : u ∈ A) (hpu : G.dist p u = 1) (hqu : G.dist q u = 3) :
    pOE G p q B ⊆ evenOther G u := by
  intro y hy
  have hyB := (mem_filter.mp hy).1
  have hpo := (mem_filter.mp hy).2.1
  have hqe := (mem_filter.mp hy).2.2
  have hle := oc.hBqe y hyB hqe
  unfold fval at hle hyq1
  refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hyB), ?_⟩
  rw [oc.tc.cut_dist hc huA hyB, hpu, hqu, min_eq_left (by omega)]
  obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩

-- Helper: in Branch 3A d(p,q)=3, every z in A(3,1) has B_eo subset evenOther z.
omit [Nontrivial V] in
private lemma d3_Beo_sub_evenOther_A2 (hc : G.Connected)
    {A B : Finset V} {p q xp xq yp yq : V} (oc : OrientedCut G A B p q xp xq yp yq)
    (hyp1 : fval G p q yp = -1) (_hyq1 : fval G p q yq = 1)
    {z : V} (hzA : z ∈ A) (hpz : G.dist p z = 3) (hqz : G.dist q z = 1) :
    pEO G p q B ⊆ evenOther G z := by
  intro y hy
  have hyB := (mem_filter.mp hy).1
  have hpe := (mem_filter.mp hy).2.1
  have hqo := (mem_filter.mp hy).2.2
  have hge := oc.hBpe y hyB hpe
  unfold fval at hge hyp1
  refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hzA (h ▸ hyB), ?_⟩
  rw [oc.tc.cut_dist hc hzA hyB, hpz, hqz, min_eq_right (by omega)]
  obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩

-- Helper: in Branch 3A d(p,q)=3, every d in A(2,2) has insert p (insert q B_ee) subset evenOther d.
omit [Nontrivial V] in
private lemma d3_Bee_pq_sub_evenOther_D (hc : G.Connected)
    {A B : Finset V} {p q : V} (tc : TwoCut G A B p q)
    {d : V} (hdA : d ∈ A) (hpd : G.dist p d = 2) (hqd : G.dist q d = 2) :
    insert p (insert q (pEE G p q B)) ⊆ evenOther G d := by
  intro x hx
  simp only [mem_insert] at hx
  rcases hx with rfl | rfl | hy
  · exact mem_filter.mpr ⟨mem_univ _, fun h => tc.hpA (h ▸ hdA), by rw [SimpleGraph.dist_comm, hpd]; exact even_two⟩
  · exact mem_filter.mpr ⟨mem_univ _, fun h => tc.hqA (h ▸ hdA), by rw [SimpleGraph.dist_comm, hqd]; exact even_two⟩
  · have hyB := (mem_filter.mp hy).1
    have hpe := (mem_filter.mp hy).2.1; have hqe := (mem_filter.mp hy).2.2
    refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp tc.hAB hdA (h ▸ hyB), ?_⟩
    rw [tc.cut_dist hc hdA hyB, hpd, hqd]
    by_cases hle : 2 + G.dist p x ≤ 2 + G.dist q x
    · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpe; exact ⟨m + 1, by omega⟩
    · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqe; exact ⟨m + 1, by omega⟩

-- Helper: A(1,2) and A(2,1) are empty in Branch 3A d(p,q)=3 for all k >= 7.
omit [Nontrivial V] in
private lemma d3_no_A12 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (_hk : 7 ≤ G.secondSmallestDegree)
    {A B : Finset V} {p q xp xq yp yq : V} (oc : OrientedCut G A B p q xp xq yp yq)
    (hpq3 : G.dist p q = 3)
    (hsum : 2 * G.secondSmallestDegree + 1 ≤
      (A.filter (fun u => G.dist p u = 1 ∧ G.dist q u = 3)).card +
      (A.filter (fun v => G.dist p v = 3 ∧ G.dist q v = 1)).card +
      (pOE G p q B).card + (pEO G p q B).card + 2)
    (w : V) (hwA : w ∈ A) (hpw : G.dist p w = 1) (hqw : G.dist q w = 2) : False := by
  classical
  let k := G.secondSmallestDegree
  obtain ⟨zw, hqzw, hzw_w⟩ := exists_pred hc (x := q) (z := w) (j := 1) hqw
  have hzwA : zw ∈ A := by
    rcases oc.tc.hcover zw with hA | hB | rfl | rfl
    · exact hA
    · exact False.elim (oc.tc.hno w hwA zw hB hzw_w.symm)
    · rw [SimpleGraph.dist_comm] at hqzw; omega
    · rw [SimpleGraph.dist_self] at hqzw; omega
  have hpzw : G.dist p zw = 2 := by
    have h1 := hzw_w.diff_dist_adj (u := p)
    have h2 := hc.dist_triangle (u := p) (v := zw) (w := q)
    rw [SimpleGraph.dist_comm (u := zw) (v := q)] at h2; omega
  let A1 := A.filter (fun u => G.dist p u = 1 ∧ G.dist q u = 3)
  let A2 := A.filter (fun v => G.dist p v = 3 ∧ G.dist q v = 1)
  have hsub : A1 ∪ A2 ∪ pOE G p q B ∪ pEO G p q B ∪ {p, q} ⊆ evenOther G w ∪ evenOther G zw := by
    intro x hx
    simp only [mem_union, mem_insert, mem_singleton] at hx
    rw [mem_union]
    rcases hx with (((h1 | h2) | hboe) | hbeo) | (rfl | rfl)
    · have hxA := (mem_filter.mp h1).1; have hpx := (mem_filter.mp h1).2.1; have hqx := (mem_filter.mp h1).2.2
      have hne_w : x ≠ w := fun h => by subst h; omega
      have hne_zw : x ≠ zw := fun h => by subst h; omega
      by_cases hadj : G.Adj w x
      · right
        have hna : ¬G.Adj zw x := fun ha => by have := ha.diff_dist_adj (u := q); omega
        exact mem_filter.mpr ⟨mem_univ _, hne_zw,
          by rw [dist_two_of_common hc hzw_w hadj hne_zw.symm hna]; exact even_two⟩
      · left
        have hwp' : G.Adj w p := (dist_eq_one_iff_adj.mp hpw).symm
        have hpx' : G.Adj p x := dist_eq_one_iff_adj.mp hpx
        exact mem_filter.mpr ⟨mem_univ _, hne_w,
          by rw [dist_two_of_common hc hwp' hpx' hne_w.symm hadj]; exact even_two⟩
    · have hxA := (mem_filter.mp h2).1; have hpx := (mem_filter.mp h2).2.1; have hqx := (mem_filter.mp h2).2.2
      have hne_w : x ≠ w := fun h => by subst h; omega
      have hne_zw : x ≠ zw := fun h => by subst h; omega
      by_cases hadj : G.Adj zw x
      · left
        have hna : ¬G.Adj w x := fun ha => by have := ha.diff_dist_adj (u := p); omega
        exact mem_filter.mpr ⟨mem_univ _, hne_w,
          by rw [dist_two_of_common hc hzw_w.symm hadj hne_w.symm hna]; exact even_two⟩
      · right
        have hzq' : G.Adj zw q := (dist_eq_one_iff_adj.mp hqzw).symm
        have hqx' : G.Adj q x := dist_eq_one_iff_adj.mp hqx
        exact mem_filter.mpr ⟨mem_univ _, hne_zw,
          by rw [dist_two_of_common hc hzq' hqx' hne_zw.symm hadj]; exact even_two⟩
    · left
      have hxB := (mem_filter.mp hboe).1
      have hpo := (mem_filter.mp hboe).2.1; have hqe := (mem_filter.mp hboe).2.2
      refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hwA (h ▸ hxB), ?_⟩
      rw [oc.tc.cut_dist hc hwA hxB, hpw, hqw]
      by_cases hle : 1 + G.dist p x ≤ 2 + G.dist q x
      · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
      · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqe; exact ⟨m + 1, by omega⟩
    · right
      have hxB := (mem_filter.mp hbeo).1
      have hpe := (mem_filter.mp hbeo).2.1; have hqo := (mem_filter.mp hbeo).2.2
      refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB hzwA (h ▸ hxB), ?_⟩
      rw [oc.tc.cut_dist hc hzwA hxB, hpzw, hqzw]
      by_cases hle : 2 + G.dist p x ≤ 1 + G.dist q x
      · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpe; exact ⟨m + 1, by omega⟩
      · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
    · right
      exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hpA (h ▸ hzwA), by rw [SimpleGraph.dist_comm, hpzw]; exact even_two⟩
    · left
      exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqA (h ▸ hwA), by rw [SimpleGraph.dist_comm, hqw]; exact even_two⟩
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro x h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hd3 : Disjoint (A1 ∪ A2) (pOE G p q B) :=
    Disjoint.mono (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _) oc.tc.hAB
  have hd4 : Disjoint (A1 ∪ A2 ∪ pOE G p q B) (pEO G p q B) := by
    rw [disjoint_union_left]; constructor
    · exact Disjoint.mono (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _) oc.tc.hAB
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
  have hd5 : Disjoint (A1 ∪ A2 ∪ pOE G p q B ∪ pEO G p q B) ({p, q} : Finset V) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx2
    simp only [mem_union] at hx1
    rcases hx2 with rfl | rfl
    · rcases hx1 with ((h | h) | h) | h
      · exact oc.tc.hpA (mem_filter.mp h).1
      · exact oc.tc.hpA (mem_filter.mp h).1
      · exact oc.tc.hpB (mem_filter.mp h).1
      · exact oc.tc.hpB (mem_filter.mp h).1
    · rcases hx1 with ((h | h) | h) | h
      · exact oc.tc.hqA (mem_filter.mp h).1
      · exact oc.tc.hqA (mem_filter.mp h).1
      · exact oc.tc.hqB (mem_filter.mp h).1
      · exact oc.tc.hqB (mem_filter.mp h).1
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd5, card_union_of_disjoint hd4, card_union_of_disjoint hd3,
      card_union_of_disjoint hd12, card_pair oc.tc.hpq] at h1
  have hw' := card_evenOther_le hb w
  have hzw' := card_evenOther_le hb zw
  dsimp only [A1, A2] at h1
  omega

-- Main Branch 3A, d(p,q) = 3 lemma
private lemma ceilDiv_le_of_le_mul (a b c : ℕ) (hb : 0 < b) (h : a ≤ c * b) :
    ceilDiv a b ≤ c := by
  unfold ceilDiv; split_ifs with ha
  · exact Nat.zero_le _
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega))

private lemma sum_swap_le {a b m c1 c2 : ℕ} (hba : b ≤ a) (ham : a ≤ m) (hc : c1 ≤ c2) :
    a * c1 + (m - a) * c2 ≤ b * c1 + (m - b) * c2 := by
  have h1 : (a - b) * c1 ≤ (a - b) * c2 := Nat.mul_le_mul_left _ hc
  have h2 : a * c1 = b * c1 + (a - b) * c1 := by rw [← add_mul, Nat.add_sub_of_le hba]
  have h3 : (m - b) * c2 = (m - a) * c2 + (a - b) * c2 := by rw [← add_mul]; congr 1; omega
  rw [h2, h3]; linarith only [h1]

omit [Nontrivial V] in
private noncomputable def edgeSum (S T : Finset V) : ℕ :=
  ∑ s ∈ S, (G.neighborFinset s ∩ T).card

omit [Nontrivial V] in
private lemma edgeSum_comm (S T : Finset V) : edgeSum (G := G) S T = edgeSum (G := G) T S := by
  classical
  have h1 (A' B' : Finset V) : edgeSum (G := G) A' B' = ∑ a ∈ A', ∑ b ∈ B', if G.Adj a b then 1 else 0 := by
    unfold edgeSum
    refine sum_congr rfl fun a _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext b; simp [G.mem_neighborFinset, and_comm]
  rw [h1 S T, h1 T S, sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  by_cases h : G.Adj s t
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

set_option maxHeartbeats 600000 in
omit [Nontrivial V] in
private lemma d3_hdValid (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hyp1 : fval G p q yp = -1) (hyq1 : fval G p q yq = 1)
    (A1 A2 A33 D A14 A41 A23 A32 Low : Finset V)
    (aee_p aee_q aeo3 aoe3 capX capY rem_low_D min_du min_dv e1_lb e2_lb : ℕ)
    (hA1_mem : ∀ u ∈ A1, u ∈ A ∧ G.dist p u = 1 ∧ G.dist q u = 3)
    (hA2_mem : ∀ v ∈ A2, v ∈ A ∧ G.dist p v = 3 ∧ G.dist q v = 1)
    (hA33_mem : ∀ w ∈ A33, w ∈ A ∧ G.dist p w = 3 ∧ G.dist q w = 3)
    (hD_mem : ∀ d ∈ D, d ∈ A ∧ G.dist p d = 2 ∧ G.dist q d = 2)
    (hA23_mem : ∀ w ∈ A23, w ∈ A ∧ G.dist p w = 2 ∧ G.dist q w = 3)
    (hA32_mem : ∀ w ∈ A32, w ∈ A ∧ G.dist p w = 3 ∧ G.dist q w = 2)
    (hA23_le : A23.card ≤ aeo3) (hA32_le : A32.card ≤ aoe3)
    (hA14_sub : A14 ⊆ A) (hA41_sub : A41 ⊆ A)
    (hA14_type : ∀ w ∈ A14, G.dist p w = 1 ∧ G.dist q w = 4)
    (hA41_type : ∀ w ∈ A41, G.dist p w = 4 ∧ G.dist q w = 1)
    (hLow_iff : ∀ v, v ∈ Low ↔ G.degree v < G.secondSmallestDegree)
    (hD_has_A1 : ∀ d ∈ D, ∃ u ∈ A1, G.Adj d u)
    (hD_has_A2 : ∀ d ∈ D, ∃ v ∈ A2, G.Adj d v)
    (hA1_has_D : ∀ u ∈ A1, ∃ d ∈ D, G.Adj u d)
    (hA2_has_D : ∀ v ∈ A2, ∃ d ∈ D, G.Adj v d)
    (hX_le_capX : ∀ d ∈ D, (G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33)).card ≤ capX)
    (hY_le_capY : ∀ d ∈ D, (G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33)).card ≤ capY)
    (hX_split : ∀ d, (G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33)).card =
      (G.neighborFinset d ∩ A1).card + (G.neighborFinset d ∩ A23).card + (G.neighborFinset d ∩ A33).card)
    (hY_split : ∀ d, (G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33)).card =
      (G.neighborFinset d ∩ A2).card + (G.neighborFinset d ∩ A32).card + (G.neighborFinset d ∩ A33).card)
    (hXset_sub_Ez : ∀ d z, d ∈ D → z ∈ A2 → G.Adj d z → G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33) ⊆ evenOther G z)
    (hYset_sub_Eu : ∀ d u, d ∈ D → u ∈ A1 → G.Adj d u → G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33) ⊆ evenOther G u)
    (hxd_le : ∀ d ∈ D, (G.neighborFinset d ∩ A1).card ≤ min A1.card capX)
    (hyd_le : ∀ d ∈ D, (G.neighborFinset d ∩ A2).card ≤ min A2.card capY)
    (hdeg_D : ∀ d ∈ D, G.degree d ≤ (G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33)).card +
      (G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33)).card - (G.neighborFinset d ∩ A33).card + (D.card - 1))
    (hdeg_A1 : ∀ u ∈ A1, G.degree u ≤ 1 + (A1 ∩ G.neighborFinset u).card +
      (G.neighborFinset u ∩ D).card + aee_p + aeo3 + A14.card)
    (hdeg_A2 : ∀ v ∈ A2, G.degree v ≤ 1 + (A2 ∩ G.neighborFinset v).card +
      (G.neighborFinset v ∩ D).card + aee_q + aoe3 + A41.card)
    (hdu_ge : ∀ u ∈ A1, (if u ∈ Low then 1 else min_du) ≤ (G.neighborFinset u ∩ D).card)
    (hdv_ge : ∀ v ∈ A2, (if v ∈ Low then 1 else min_dv) ≤ (G.neighborFinset v ∩ D).card)
    (he1_lb_le : e1_lb ≤ edgeSum (G := G) D A1)
    (he2_lb_le : e2_lb ≤ edgeSum (G := G) D A2)
    (htriple_bd : ∀ d1 u1 z1, d1 ∈ D → u1 ∈ A1 → z1 ∈ A2 → G.Adj d1 u1 → G.Adj d1 z1 →
      (pEE G p q B).card + 2 + (A14 ∩ G.neighborFinset u1).card + (A41 ∩ G.neighborFinset z1).card +
      ((A1 \ G.neighborFinset d1) ∩ G.neighborFinset u1).card +
      ((A2 \ G.neighborFinset d1) ∩ G.neighborFinset z1).card ≤ G.secondSmallestDegree)
    (hlD_le : (D ∩ Low).card ≤ rem_low_D)
    (hmin_du : 1 ≤ min_du) (hmin_dv : 1 ≤ min_dv)
    (d1 : V) (hd1 : d1 ∈ D) (mode : ℕ)
    (hmode_hi : (mode ≤ 1 ∧ rem_low_D < D.card) ∨ rem_low_D = 0 → G.secondSmallestDegree ≤ G.degree d1)
    (hmode_minx : mode = 0 → rem_low_D < D.card → ∀ d ∈ D, G.secondSmallestDegree ≤ G.degree d →
      (G.neighborFinset d1 ∩ A1).card ≤ (G.neighborFinset d ∩ A1).card)
    (hmode_miny : mode = 1 → rem_low_D < D.card → ∀ d ∈ D, G.secondSmallestDegree ≤ G.degree d →
      (G.neighborFinset d1 ∩ A2).card ≤ (G.neighborFinset d ∩ A2).card)
    (hmode_t32 : mode = 2 → 1 ≤ (G.neighborFinset d1 ∩ A32).card)
    (hmode_t23 : mode = 3 → 1 ≤ (G.neighborFinset d1 ∩ A23).card) :
    dValid G.secondSmallestDegree A1.card A2.card (pOE G p q B).card (pEO G p q B).card (pEE G p q B).card
      A14.card aoe3 A41.card aeo3 A33.card aee_p aee_q D.card
      capX capY rem_low_D (A1 ∩ Low).card (A2 ∩ Low).card min_du min_dv e1_lb e2_lb mode = true := by
  classical
  let k := G.secondSmallestDegree
  let boe := (pOE G p q B).card
  let beo := (pEO G p q B).card
  let bee := (pEE G p q B).card
  let cap_x := min A1.card capX
  let cap_y := min A2.card capY
  let lA1 := (A1 ∩ Low).card
  let lA2 := (A2 ∩ Low).card
  let lD := (D ∩ Low).card
  let Xset (d : V) : Finset V := G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33)
  let Yset (d : V) : Finset V := G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33)
  let x1 := (G.neighborFinset d1 ∩ A1).card
  let y1 := (G.neighborFinset d1 ∩ A2).card
  let t23 := (G.neighborFinset d1 ∩ A23).card
  let t32 := (G.neighborFinset d1 ∩ A32).card
  let t33 := (G.neighborFinset d1 ∩ A33).card
  have hx1_pos : 1 ≤ x1 := by
    obtain ⟨u, hu, hdu⟩ := hD_has_A1 d1 hd1
    exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d1 u).mpr hdu, hu⟩⟩
  have hy1_pos : 1 ≤ y1 := by
    obtain ⟨v, hv, hdv⟩ := hD_has_A2 d1 hd1
    exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d1 v).mpr hdv, hv⟩⟩
  have hx1_le : x1 ≤ cap_x := hxd_le d1 hd1
  have hy1_le : y1 ≤ cap_y := hyd_le d1 hd1
  have ht23_le : t23 ≤ aeo3 := (card_le_card inter_subset_right).trans hA23_le
  have ht32_le : t32 ≤ aoe3 := (card_le_card inter_subset_right).trans hA32_le
  have ht33_le : t33 ≤ A33.card := card_le_card inter_subset_right
  have hX1_eq : (Xset d1).card = x1 + t23 + t33 := hX_split d1
  have hY1_eq : (Yset d1).card = y1 + t32 + t33 := hY_split d1
  have hX1_le : x1 + t23 + t33 ≤ capX := by rw [← hX1_eq]; exact hX_le_capX d1 hd1
  have hY1_le : y1 + t32 + t33 ≤ capY := by rw [← hY1_eq]; exact hY_le_capY d1 hd1
  have hsum_x1 : e1_lb ≤ x1 + (D.card - 1) * cap_x := by
    have h1 : edgeSum (G := G) D A1 = x1 + ∑ d ∈ D.erase d1, (G.neighborFinset d ∩ A1).card :=
      (add_sum_erase D (fun d => (G.neighborFinset d ∩ A1).card) hd1).symm
    have h2 : (∑ d ∈ D.erase d1, (G.neighborFinset d ∩ A1).card) ≤ (D.card - 1) * cap_x := by
      calc _ ≤ ∑ _d ∈ D.erase d1, cap_x := sum_le_sum fun d hd => hxd_le d (mem_of_mem_erase hd)
        _ = (D.erase d1).card * cap_x := by simp
        _ = (D.card - 1) * cap_x := by rw [card_erase_of_mem hd1]
    exact he1_lb_le.trans (h1.le.trans (Nat.add_le_add_left h2 x1))
  have hsum_y1 : e2_lb ≤ y1 + (D.card - 1) * cap_y := by
    have h1 : edgeSum (G := G) D A2 = y1 + ∑ d ∈ D.erase d1, (G.neighborFinset d ∩ A2).card :=
      (add_sum_erase D (fun d => (G.neighborFinset d ∩ A2).card) hd1).symm
    have h2 : (∑ d ∈ D.erase d1, (G.neighborFinset d ∩ A2).card) ≤ (D.card - 1) * cap_y := by
      calc _ ≤ ∑ _d ∈ D.erase d1, cap_y := sum_le_sum fun d hd => hyd_le d (mem_of_mem_erase hd)
        _ = (D.erase d1).card * cap_y := by simp
        _ = (D.card - 1) * cap_y := by rw [card_erase_of_mem hd1]
    exact he2_lb_le.trans (h1.le.trans (Nat.add_le_add_left h2 y1))
  have hdeg1 : G.degree d1 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) - t33 + (D.card - 1) := by
    have := hdeg_D d1 hd1; dsimp only [Xset, Yset] at hX1_eq hY1_eq; rw [hX1_eq, hY1_eq] at this; exact this
  -- Pick u1 in N(d1) cap A1 (high-deg if lA1 < x1) and z1 in N(d1) cap A2 (high-deg if lA2 < y1)!
  have hu1_ex : ∃ u1 ∈ A1, G.Adj d1 u1 ∧ (lA1 < x1 → k ≤ G.degree u1) := by
    by_cases hlt : lA1 < x1
    · have hne : ((G.neighborFinset d1 ∩ A1) \ Low).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hsub : G.neighborFinset d1 ∩ A1 ⊆ A1 ∩ Low := fun u hu =>
          mem_inter.mpr ⟨(mem_inter.mp hu).2, (sdiff_eq_empty_iff_subset.mp hemp) hu⟩
        have := card_le_card hsub; omega
      obtain ⟨u1, hu1⟩ := hne
      have hu1m := (mem_sdiff.mp hu1).1; have hu1n := (mem_sdiff.mp hu1).2
      refine ⟨u1, (mem_inter.mp hu1m).2, (G.mem_neighborFinset d1 u1).mp (mem_inter.mp hu1m).1, fun _ => ?_⟩
      by_contra! hlow; exact hu1n ((hLow_iff u1).mpr hlow)
    · obtain ⟨u1, hu1, hdu1⟩ := hD_has_A1 d1 hd1
      exact ⟨u1, hu1, hdu1, fun h => False.elim (hlt h)⟩
  have hz1_ex : ∃ z1 ∈ A2, G.Adj d1 z1 ∧ (lA2 < y1 → k ≤ G.degree z1) := by
    by_cases hlt : lA2 < y1
    · have hne : ((G.neighborFinset d1 ∩ A2) \ Low).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hsub : G.neighborFinset d1 ∩ A2 ⊆ A2 ∩ Low := fun z hz =>
          mem_inter.mpr ⟨(mem_inter.mp hz).2, (sdiff_eq_empty_iff_subset.mp hemp) hz⟩
        have := card_le_card hsub; omega
      obtain ⟨z1, hz1⟩ := hne
      have hz1m := (mem_sdiff.mp hz1).1; have hz1n := (mem_sdiff.mp hz1).2
      refine ⟨z1, (mem_inter.mp hz1m).2, (G.mem_neighborFinset d1 z1).mp (mem_inter.mp hz1m).1, fun _ => ?_⟩
      by_contra! hlow; exact hz1n ((hLow_iff z1).mpr hlow)
    · obtain ⟨z1, hz1, hdz1⟩ := hD_has_A2 d1 hd1
      exact ⟨z1, hz1, hdz1, fun h => False.elim (hlt h)⟩
  obtain ⟨u1, hu1, hdu1, hu1_hi⟩ := hu1_ex
  obtain ⟨z1, hz1, hdz1, hz1_hi⟩ := hz1_ex
  have htr := htriple_bd d1 u1 z1 hd1 hu1 hz1 hdu1 hdz1
  let C1 := G.neighborFinset u1 ∩ (A1 \ G.neighborFinset d1)
  let R1 := (A1 \ G.neighborFinset d1) \ G.neighborFinset u1
  let C2 := G.neighborFinset z1 ∩ (A2 \ G.neighborFinset d1)
  let R2 := (A2 \ G.neighborFinset d1) \ G.neighborFinset z1
  let A14_u := A14 \ G.neighborFinset u1
  let A14_d := A14 ∩ G.neighborFinset u1
  let A41_z := A41 \ G.neighborFinset z1
  let A41_d := A41 ∩ G.neighborFinset z1
  have hA1_sp : x1 + (A1 \ G.neighborFinset d1).card = A1.card := by
    dsimp only [x1]; rw [inter_comm]; exact card_inter_add_card_sdiff A1 _
  have hA2_sp : y1 + (A2 \ G.neighborFinset d1).card = A2.card := by
    dsimp only [y1]; rw [inter_comm]; exact card_inter_add_card_sdiff A2 _
  have hCR1 : C1.card + R1.card = (A1 \ G.neighborFinset d1).card := by
    dsimp only [C1, R1]; rw [inter_comm]; exact card_inter_add_card_sdiff _ _
  have hCR2 : C2.card + R2.card = (A2 \ G.neighborFinset d1).card := by
    dsimp only [C2, R2]; rw [inter_comm]; exact card_inter_add_card_sdiff _ _
  have h14_sp : A14_d.card + A14_u.card = A14.card := card_inter_add_card_sdiff _ _
  have h41_sp : A41_d.card + A41_z.card = A41.card := card_inter_add_card_sdiff _ _
  -- Prove low-deg budget for D.erase d1
  have hd1_low_rem : (D.erase d1 ∩ Low).card ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1 := by
    split_ifs with hhi
    · exact (card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)).trans hlD_le
    · have hd1L : d1 ∈ D ∩ Low := mem_inter.mpr ⟨hd1, (hLow_iff d1).mpr (by omega)⟩
      have h1 : (D.erase d1 ∩ Low) = (D ∩ Low).erase d1 := by
        ext x; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [h1, card_erase_of_mem hd1L]; omega
  -- Helper: u1 degree with non-neighbors R1 (and optional excluded D_out subset D)
  have hdeg_u1_ex (Dout : Finset V) (hDout_sub : Dout ⊆ D) (hDout_nadj : ∀ d ∈ Dout, ¬G.Adj u1 d) :
      G.degree u1 ≤ (A1.card - R1.card) + (D.card - Dout.card) + aee_p + aeo3 + A14.card := by
    have h1 := hdeg_A1 u1 hu1
    have hA1_nd : (A1 ∩ G.neighborFinset u1).card + 1 ≤ A1.card - R1.card := by
      have hsub : A1 ∩ G.neighborFinset u1 ⊆ (A1 \ R1).erase u1 := by
        intro w hw
        have hw1 := (mem_inter.mp hw).1; have huw := (G.mem_neighborFinset u1 w).mp (mem_inter.mp hw).2
        exact mem_erase.mpr ⟨huw.ne.symm, mem_sdiff.mpr ⟨hw1, fun hR => (mem_sdiff.mp hR).2 (mem_inter.mp hw).2⟩⟩
      have hu1_in : u1 ∈ A1 \ R1 := mem_sdiff.mpr ⟨hu1, fun hR => (mem_sdiff.mp (mem_sdiff.mp hR).1).2 ((G.mem_neighborFinset d1 u1).mpr hdu1)⟩
      have hR1_sub : R1 ⊆ A1 := sdiff_subset.trans sdiff_subset
      have h2 := card_le_card hsub; have h3 := card_erase_add_one hu1_in; have h4 := card_sdiff_of_subset hR1_sub; omega
    have hD_nd : (G.neighborFinset u1 ∩ D).card ≤ D.card - Dout.card := by
      have hsub : G.neighborFinset u1 ∩ D ⊆ D \ Dout := by
        intro d hd; exact mem_sdiff.mpr ⟨(mem_inter.mp hd).2, fun hdo => hDout_nadj d hdo ((G.mem_neighborFinset u1 d).mp (mem_inter.mp hd).1)⟩
      have := card_le_card hsub; rw [card_sdiff_of_subset hDout_sub] at this; exact this
    omega
  have hdeg_z1_ex (Dout : Finset V) (hDout_sub : Dout ⊆ D) (hDout_nadj : ∀ d ∈ Dout, ¬G.Adj z1 d) :
      G.degree z1 ≤ (A2.card - R2.card) + (D.card - Dout.card) + aee_q + aoe3 + A41.card := by
    have h1 := hdeg_A2 z1 hz1
    have hA2_nd : (A2 ∩ G.neighborFinset z1).card + 1 ≤ A2.card - R2.card := by
      have hsub : A2 ∩ G.neighborFinset z1 ⊆ (A2 \ R2).erase z1 := by
        intro w hw
        have hw2 := (mem_inter.mp hw).1; have hzw := (G.mem_neighborFinset z1 w).mp (mem_inter.mp hw).2
        exact mem_erase.mpr ⟨hzw.ne.symm, mem_sdiff.mpr ⟨hw2, fun hR => (mem_sdiff.mp hR).2 (mem_inter.mp hw).2⟩⟩
      have hz1_in : z1 ∈ A2 \ R2 := mem_sdiff.mpr ⟨hz1, fun hR => (mem_sdiff.mp (mem_sdiff.mp hR).1).2 ((G.mem_neighborFinset d1 z1).mpr hdz1)⟩
      have hR2_sub : R2 ⊆ A2 := sdiff_subset.trans sdiff_subset
      have h2 := card_le_card hsub; have h3 := card_erase_add_one hz1_in; have h4 := card_sdiff_of_subset hR2_sub; omega
    have hD_nd : (G.neighborFinset z1 ∩ D).card ≤ D.card - Dout.card := by
      have hsub : G.neighborFinset z1 ∩ D ⊆ D \ Dout := by
        intro d hd; exact mem_sdiff.mpr ⟨(mem_inter.mp hd).2, fun hdo => hDout_nadj d hdo ((G.mem_neighborFinset z1 d).mp (mem_inter.mp hd).1)⟩
      have := card_le_card hsub; rw [card_sdiff_of_subset hDout_sub] at this; exact this
    omega
  -- Define D_out1 and prove |D_out1| >= m1_min!
  let A2_rem := A2 \ G.neighborFinset d1
  let Dout1 := (D.erase d1).filter (fun d => (G.neighborFinset d ∩ A2_rem).Nonempty)
  have hDout1_sub : Dout1 ⊆ D.erase d1 := filter_subset _ _
  have hA2_rem_c : A2_rem.card = A2.card - y1 := by
    have h := card_sdiff_add_card_inter A2 (G.neighborFinset d1)
    rw [inter_comm] at h; exact Nat.eq_sub_of_add_eq h
  have hm1_ge : max (ceilDiv ((A2.card - y1 - lA2) * min_dv + min lA2 (A2.card - y1)) cap_y)
      (if lA2 < A2.card - y1 then min_dv else if 0 < A2.card - y1 then 1 else 0) ≤ Dout1.card := by
    have hnb_sub (v : V) (hv : v ∈ A2_rem) : G.neighborFinset v ∩ D ⊆ Dout1 := by
      intro d hd
      have hvd := (G.mem_neighborFinset v d).mp (mem_inter.mp hd).1
      have hdD := (mem_inter.mp hd).2
      have hne : d ≠ d1 := fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset d1 v).mpr (h ▸ hvd.symm))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hdD⟩, ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hvd.symm, hv⟩⟩⟩
    have hpart1 : ceilDiv ((A2.card - y1 - lA2) * min_dv + min lA2 (A2.card - y1)) cap_y ≤ Dout1.card := by
      let lrem := (A2_rem ∩ Low).card
      have hlrem_le1 : lrem ≤ lA2 := card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
      have hlrem_le2 : lrem ≤ A2_rem.card := card_le_card inter_subset_left
      have hsum_ge : (A2_rem.card - lrem) * min_dv + lrem ≤ ∑ v ∈ A2_rem, (G.neighborFinset v ∩ D).card := by
        calc _ = ∑ v ∈ A2_rem, if v ∈ Low then 1 else min_dv := by
              rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
              have h1 : (A2_rem.filter (fun v => v ∈ Low)) = A2_rem ∩ Low := by ext v; simp
              have h2 : (A2_rem.filter (fun v => v ∉ Low)).card + lrem = A2_rem.card := by
                have := card_filter_add_card_filter_not (s := A2_rem) (p := fun v => v ∈ Low)
                rw [h1] at this; dsimp only [lrem]; exact Nat.add_comm _ _ ▸ this
              have h3 : (A2_rem.filter (fun v => v ∉ Low)).card = A2_rem.card - lrem :=
                Nat.eq_sub_of_add_eq h2
              rw [h1, h3]; dsimp only [lrem]; exact Nat.add_comm _ _
          _ ≤ ∑ v ∈ A2_rem, (G.neighborFinset v ∩ D).card := sum_le_sum fun v hv => hdv_ge v (mem_sdiff.mp hv).1
      have hsum_le : (∑ v ∈ A2_rem, (G.neighborFinset v ∩ D).card) ≤ Dout1.card * cap_y := by
        calc _ ≤ edgeSum (G := G) A2_rem Dout1 :=
              sum_le_sum fun v hv => card_le_card (fun d hd => mem_inter.mpr ⟨(mem_inter.mp hd).1, hnb_sub v hv hd⟩)
          _ = edgeSum (G := G) Dout1 A2_rem := edgeSum_comm A2_rem Dout1
          _ ≤ ∑ _d ∈ Dout1, cap_y := sum_le_sum fun d hd =>
              (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans (hyd_le d (mem_of_mem_erase (hDout1_sub hd)))
          _ = Dout1.card * cap_y := by simp
      have hmono : (A2.card - y1 - lA2) * min_dv + min lA2 (A2.card - y1) ≤ (A2_rem.card - lrem) * min_dv + lrem := by
        have h1 : 1 ≤ min_dv := hmin_dv
        have h2 : min lA2 (A2.card - y1) - lrem ≤ (min lA2 (A2.card - y1) - lrem) * min_dv := Nat.le_mul_of_pos_right _ (by omega)
        have h3 : A2_rem.card - lrem = (A2.card - y1 - min lA2 (A2.card - y1)) + (min lA2 (A2.card - y1) - lrem) := by omega
        have h4 : A2.card - y1 - lA2 = A2.card - y1 - min lA2 (A2.card - y1) := by omega
        have h5 : lrem ≤ min lA2 (A2.card - y1) := by omega
        rw [h4, h3, add_mul]
        linarith only [h2, h5, Nat.add_sub_of_le h5]
      have he_le : (A2.card - y1 - lA2) * min_dv + min lA2 (A2.card - y1) ≤ Dout1.card * cap_y :=
        hmono.trans (hsum_ge.trans hsum_le)
      have hcy_pos : 0 < cap_y := by
        obtain ⟨v, hv, hdv⟩ := hD_has_A2 d1 hd1
        have h1 : 1 ≤ (G.neighborFinset d1 ∩ A2).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d1 v).mpr hdv, hv⟩⟩
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (h1.trans (hyd_le d1 hd1))
      exact ceilDiv_le_of_le_mul _ _ _ hcy_pos he_le
    have hpart2 : (if lA2 < A2.card - y1 then min_dv else if 0 < A2.card - y1 then 1 else 0) ≤ Dout1.card := by
      split_ifs with h1 h2
      · have hne : (A2_rem \ Low).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro hemp
          have hsub : A2_rem ⊆ A2 ∩ Low := fun v hv => mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (sdiff_eq_empty_iff_subset.mp hemp) hv⟩
          have := card_le_card hsub; omega
        obtain ⟨v, hv⟩ := hne
        have hvm := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
        have hge := hdv_ge v (mem_sdiff.mp hvm).1
        rw [if_neg hvn] at hge
        exact hge.trans (card_le_card (hnb_sub v hvm))
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A2_rem.card)
        have hge := hdv_ge v (mem_sdiff.mp hv).1
        have h1' : 1 ≤ (G.neighborFinset v ∩ D).card := by split_ifs at hge <;> omega
        exact h1'.trans (card_le_card (hnb_sub v hv))
      · exact Nat.zero_le _
    exact max_le hpart1 hpart2
  -- Define D_out2 and prove |D_out2| >= m2_min!
  let A1_rem := A1 \ G.neighborFinset d1
  let Dout2 := (D.erase d1).filter (fun d => (G.neighborFinset d ∩ A1_rem).Nonempty)
  have hDout2_sub : Dout2 ⊆ D.erase d1 := filter_subset _ _
  have hA1_rem_c : A1_rem.card = A1.card - x1 := by
    have h := card_sdiff_add_card_inter A1 (G.neighborFinset d1)
    rw [inter_comm] at h; exact Nat.eq_sub_of_add_eq h
  have hm2_ge : max (ceilDiv ((A1.card - x1 - lA1) * min_du + min lA1 (A1.card - x1)) cap_x)
      (if lA1 < A1.card - x1 then min_du else if 0 < A1.card - x1 then 1 else 0) ≤ Dout2.card := by
    have hnb_sub (u : V) (hu : u ∈ A1_rem) : G.neighborFinset u ∩ D ⊆ Dout2 := by
      intro d hd
      have hud := (G.mem_neighborFinset u d).mp (mem_inter.mp hd).1
      have hdD := (mem_inter.mp hd).2
      have hne : d ≠ d1 := fun h => (mem_sdiff.mp hu).2 ((G.mem_neighborFinset d1 u).mpr (h ▸ hud.symm))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hdD⟩, ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hud.symm, hu⟩⟩⟩
    have hpart1 : ceilDiv ((A1.card - x1 - lA1) * min_du + min lA1 (A1.card - x1)) cap_x ≤ Dout2.card := by
      let lrem := (A1_rem ∩ Low).card
      have hlrem_le1 : lrem ≤ lA1 := card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
      have hlrem_le2 : lrem ≤ A1_rem.card := card_le_card inter_subset_left
      have hsum_ge : (A1_rem.card - lrem) * min_du + lrem ≤ ∑ u ∈ A1_rem, (G.neighborFinset u ∩ D).card := by
        calc _ = ∑ u ∈ A1_rem, if u ∈ Low then 1 else min_du := by
              rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
              have h1 : (A1_rem.filter (fun u => u ∈ Low)) = A1_rem ∩ Low := by ext u; simp
              have h2 : (A1_rem.filter (fun u => u ∉ Low)).card + lrem = A1_rem.card := by
                have := card_filter_add_card_filter_not (s := A1_rem) (p := fun u => u ∈ Low)
                rw [h1] at this; dsimp only [lrem]; exact Nat.add_comm _ _ ▸ this
              have h3 : (A1_rem.filter (fun u => u ∉ Low)).card = A1_rem.card - lrem :=
                Nat.eq_sub_of_add_eq h2
              rw [h1, h3]; dsimp only [lrem]; exact Nat.add_comm _ _
          _ ≤ ∑ u ∈ A1_rem, (G.neighborFinset u ∩ D).card := sum_le_sum fun u hu => hdu_ge u (mem_sdiff.mp hu).1
      have hsum_le : (∑ u ∈ A1_rem, (G.neighborFinset u ∩ D).card) ≤ Dout2.card * cap_x := by
        calc _ ≤ edgeSum (G := G) A1_rem Dout2 :=
              sum_le_sum fun u hu => card_le_card (fun d hd => mem_inter.mpr ⟨(mem_inter.mp hd).1, hnb_sub u hu hd⟩)
          _ = edgeSum (G := G) Dout2 A1_rem := edgeSum_comm A1_rem Dout2
          _ ≤ ∑ _d ∈ Dout2, cap_x := sum_le_sum fun d hd =>
              (card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans (hxd_le d (mem_of_mem_erase (hDout2_sub hd)))
          _ = Dout2.card * cap_x := by simp
      have hmono : (A1.card - x1 - lA1) * min_du + min lA1 (A1.card - x1) ≤ (A1_rem.card - lrem) * min_du + lrem := by
        have h1 : 1 ≤ min_du := hmin_du
        have h2 : min lA1 (A1.card - x1) - lrem ≤ (min lA1 (A1.card - x1) - lrem) * min_du := Nat.le_mul_of_pos_right _ (by omega)
        have h3 : A1_rem.card - lrem = (A1.card - x1 - min lA1 (A1.card - x1)) + (min lA1 (A1.card - x1) - lrem) := by omega
        have h4 : A1.card - x1 - lA1 = A1.card - x1 - min lA1 (A1.card - x1) := by omega
        have h5 : lrem ≤ min lA1 (A1.card - x1) := by omega
        rw [h4, h3, add_mul]
        linarith only [h2, h5, Nat.add_sub_of_le h5]
      have he_le : (A1.card - x1 - lA1) * min_du + min lA1 (A1.card - x1) ≤ Dout2.card * cap_x :=
        hmono.trans (hsum_ge.trans hsum_le)
      have hcx_pos : 0 < cap_x := by
        obtain ⟨u, hu, hdu⟩ := hD_has_A1 d1 hd1
        have h1 : 1 ≤ (G.neighborFinset d1 ∩ A1).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d1 u).mpr hdu, hu⟩⟩
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (h1.trans (hxd_le d1 hd1))
      exact ceilDiv_le_of_le_mul _ _ _ hcx_pos he_le
    have hpart2 : (if lA1 < A1.card - x1 then min_du else if 0 < A1.card - x1 then 1 else 0) ≤ Dout2.card := by
      split_ifs with h1 h2
      · have hne : (A1_rem \ Low).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro hemp
          have hsub : A1_rem ⊆ A1 ∩ Low := fun u hu => mem_inter.mpr ⟨(mem_sdiff.mp hu).1, (sdiff_eq_empty_iff_subset.mp hemp) hu⟩
          have := card_le_card hsub; omega
        obtain ⟨u, hu⟩ := hne
        have hum := (mem_sdiff.mp hu).1; have hun := (mem_sdiff.mp hu).2
        have hge := hdu_ge u (mem_sdiff.mp hum).1
        rw [if_neg hun] at hge
        exact hge.trans (card_le_card (hnb_sub u hum))
      · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < A1_rem.card)
        have hge := hdu_ge u (mem_sdiff.mp hu).1
        have h1' : 1 ≤ (G.neighborFinset u ∩ D).card := by split_ifs at hge <;> omega
        exact h1'.trans (card_le_card (hnb_sub u hu))
      · exact Nat.zero_le _
    exact max_le hpart1 hpart2
  -- Prove the 3 extra disjoint sets E1, E2, E3 in evenOther u1 \ Base1 (and symmetric for z1)!
  let Base1 := pOE G p q B ∪ Yset d1 ∪ A14_u ∪ R1
  have hBase1_sub : Base1 ⊆ evenOther G u1 := by
    have hu1A := (hA1_mem u1 hu1).1; have hu113 := (hA1_mem u1 hu1).2
    refine union_subset (union_subset (union_subset (d3_Boe_sub_evenOther_A1 hc oc hyp1 hyq1 hu1A hu113.1 hu113.2)
      (hYset_sub_Eu d1 u1 hd1 hu1 hdu1)) ?_) ?_
    · intro w hw
      have hw14 := (mem_sdiff.mp hw).1; have hna : ¬G.Adj u1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset u1 w).mpr ha)
      have h14t := hA14_type w hw14; have hne : u1 ≠ w := fun h => by subst h; omega
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hu113.1).symm (dist_eq_one_iff_adj.mp h14t.1) hne hna]; exact even_two⟩
    · intro w hw
      have hw1 := (mem_sdiff.mp (mem_sdiff.mp hw).1).1; have hna : ¬G.Adj u1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset u1 w).mpr ha)
      have hne : u1 ≠ w := fun h => by subst h; exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 ((G.mem_neighborFinset d1 u1).mpr hdu1)
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hu113.1).symm (dist_eq_one_iff_adj.mp (hA1_mem w hw1).2.1) hne hna]; exact even_two⟩
  have hBase1_card : Base1.card = boe + (Yset d1).card + A14_u.card + R1.card := by
    have hd12 : Disjoint (pOE G p q B) (Yset d1) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA : x ∈ A := by
        have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · exact (hA2_mem x h).1
        · exact (hA32_mem x h).1
        · exact (hA33_mem x h).1
      exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
    have hd123 : Disjoint (pOE G p q B ∪ Yset d1) A14_u := by
      rw [disjoint_union_left]; constructor
      · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans hA14_sub) oc.tc.hAB.symm
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have h14 := hA14_type x (mem_sdiff.mp hx2).1; have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA2_mem x h).2.1; omega
        · have := (hA32_mem x h).2.1; omega
        · have := (hA33_mem x h).2.1; omega
    have hd1234 : Disjoint (pOE G p q B ∪ Yset d1 ∪ A14_u) R1 := by
      rw [disjoint_union_left]; constructor
      · rw [disjoint_union_left]; constructor
        · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans (sdiff_subset.trans (fun z hz => (hA1_mem z hz).1))) oc.tc.hAB.symm
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h13 := (hA1_mem x (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
          have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h
          · have := (hA2_mem x h).2.1; omega
          · have := (hA32_mem x h).2.1; omega
          · have := (hA33_mem x h).2.1; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have h14 := hA14_type x (mem_sdiff.mp hx1).1; have h13 := (hA1_mem x (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2; omega
    dsimp only [Base1]; rw [card_union_of_disjoint hd1234, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
  let E1 := evenOther G u1 ∩ A2_rem
  let E2 := evenOther G u1 ∩ Dout1
  let E3 := evenOther G u1 ∩ (G.neighborFinset d1 ∩ A1)
  have hE123_bd : Base1.card + E1.card + E2.card + E3.card ≤ k := by
    have hdB1 : Disjoint Base1 E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hrem := (mem_inter.mp hx2).2
      have hx2' := (mem_sdiff.mp hrem).1; have hnd1 := (mem_sdiff.mp hrem).2
      simp only [Base1, mem_union] at hx1
      rcases hx1 with ((hB | hY) | h14) | hR
      · exact Finset.disjoint_left.mp oc.tc.hAB (hA2_mem x hx2').1 (mem_filter.mp hB).1
      · exact hnd1 (mem_inter.mp hY).1
      · have := hA14_type x (mem_sdiff.mp h14).1; have := (hA2_mem x hx2').2; omega
      · have := (hA1_mem x (mem_sdiff.mp (mem_sdiff.mp hR).1).1).2; have := (hA2_mem x hx2').2; omega
    have hdB2 : Disjoint (Base1 ∪ E1) E2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hd' := mem_of_mem_erase (hDout1_sub (mem_inter.mp hx2).2)
      have h22 := (hD_mem x hd').2
      simp only [Base1, E1, mem_union] at hx1
      rcases hx1 with (((hB | hY) | h14) | hR) | hE1
      · exact Finset.disjoint_left.mp oc.tc.hAB (hD_mem x hd').1 (mem_filter.mp hB).1
      · have hm := (mem_inter.mp hY).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA2_mem x h).2.1; omega
        · have := (hA32_mem x h).2.1; omega
        · have := (hA33_mem x h).2.1; omega
      · have := hA14_type x (mem_sdiff.mp h14).1; omega
      · have := (hA1_mem x (mem_sdiff.mp (mem_sdiff.mp hR).1).1).2; omega
      · have := (hA2_mem x (mem_sdiff.mp (mem_inter.mp hE1).2).1).2; omega
    have hdB3 : Disjoint (Base1 ∪ E1 ∪ E2) E3 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA1 := (mem_inter.mp (mem_inter.mp hx2).2).2
      have hxd1 := (mem_inter.mp (mem_inter.mp hx2).2).1
      have h13 := (hA1_mem x hxA1).2
      simp only [Base1, E1, E2, mem_union] at hx1
      rcases hx1 with ((((hB | hY) | h14) | hR) | hE1) | hE2
      · exact Finset.disjoint_left.mp oc.tc.hAB (hA1_mem x hxA1).1 (mem_filter.mp hB).1
      · have hm := (mem_inter.mp hY).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA2_mem x h).2.1; omega
        · have := (hA32_mem x h).2.1; omega
        · have := (hA33_mem x h).2.1; omega
      · have := hA14_type x (mem_sdiff.mp h14).1; omega
      · exact (mem_sdiff.mp (mem_sdiff.mp hR).1).2 hxd1
      · have := (hA2_mem x (mem_sdiff.mp (mem_inter.mp hE1).2).1).2; omega
      · have := (hD_mem x (mem_of_mem_erase (hDout1_sub (mem_inter.mp hE2).2))).2; omega
    have hsub : Base1 ∪ E1 ∪ E2 ∪ E3 ⊆ evenOther G u1 :=
      union_subset (union_subset (union_subset hBase1_sub inter_subset_left) inter_subset_left) inter_subset_left
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdB3, card_union_of_disjoint hdB2, card_union_of_disjoint hdB1] at h1
    have := card_evenOther_le hb u1; omega
  -- Key implication for any d in Dout1:
  have hDout1_dich (d : V) (hd : d ∈ Dout1) :
      (G.Adj u1 d ∧ ∀ v ∈ G.neighborFinset d ∩ A2_rem, v ∈ E1) ∨
      (¬G.Adj u1 d ∧ (d ∈ E2 ∨ ∀ u ∈ G.neighborFinset d ∩ A1, u ∈ R1 ∪ E3)) := by
    have hdD := mem_of_mem_erase (hDout1_sub hd)
    have hu113 := (hA1_mem u1 hu1).2
    by_cases hadj : G.Adj u1 d
    · left; refine ⟨hadj, fun v hv => mem_inter.mpr ⟨?_, (mem_inter.mp hv).2⟩⟩
      have hdv := (G.mem_neighborFinset d v).mp (mem_inter.mp hv).1
      have hv2 := (mem_sdiff.mp (mem_inter.mp hv).2).1
      have hne : u1 ≠ v := fun h => by have := (hA2_mem v hv2).2.1; rw [← h] at this; omega
      have hna : ¬G.Adj u1 v := fun ha => by have := ha.diff_dist_adj (u := p); have := (hA2_mem v hv2).2.1; omega
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hadj hdv hne hna]; exact even_two⟩
    · right; refine ⟨hadj, ?_⟩
      by_cases hhit : ∃ u ∈ G.neighborFinset d ∩ A1, G.Adj u1 u
      · left
        obtain ⟨u, hu, huu1⟩ := hhit
        have hdu := (G.mem_neighborFinset d u).mp (mem_inter.mp hu).1
        have hne : u1 ≠ d := fun h => by have := (hD_mem d hdD).2.1; rw [← h] at this; omega
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc huu1 hdu.symm hne hadj]; exact even_two⟩, hd⟩
      · right; intro u hu
        push Not at hhit
        have hna : ¬G.Adj u1 u := hhit u hu
        have huA1 := (mem_inter.mp hu).2
        have hdu := (G.mem_neighborFinset d u).mp (mem_inter.mp hu).1
        have hne : u1 ≠ u := fun h => by subst h; exact hadj hdu.symm
        rw [mem_union]; by_cases hd1u : u ∈ G.neighborFinset d1
        · right
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne.symm, ?_⟩, mem_inter.mpr ⟨hd1u, huA1⟩⟩
          rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hu113.1).symm (dist_eq_one_iff_adj.mp (hA1_mem u huA1).2.1) hne hna]
          exact even_two
        · left
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨huA1, hd1u⟩, fun hu1u => hna ((G.mem_neighborFinset u1 u).mp hu1u)⟩
  -- Same for Side 2 (symmetric with z1, A1_rem, Dout2)!
  let Base2 := pEO G p q B ∪ Xset d1 ∪ A41_z ∪ R2
  have hBase2_sub : Base2 ⊆ evenOther G z1 := by
    have hz1A := (hA2_mem z1 hz1).1; have hz131 := (hA2_mem z1 hz1).2
    refine union_subset (union_subset (union_subset (d3_Beo_sub_evenOther_A2 hc oc hyp1 hyq1 hz1A hz131.1 hz131.2)
      (hXset_sub_Ez d1 z1 hd1 hz1 hdz1)) ?_) ?_
    · intro w hw
      have hw41 := (mem_sdiff.mp hw).1; have hna : ¬G.Adj z1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z1 w).mpr ha)
      have h41t := hA41_type w hw41; have hne : z1 ≠ w := fun h => by subst h; omega
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hz131.2).symm (dist_eq_one_iff_adj.mp h41t.2) hne hna]; exact even_two⟩
    · intro w hw
      have hw2 := (mem_sdiff.mp (mem_sdiff.mp hw).1).1; have hna : ¬G.Adj z1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z1 w).mpr ha)
      have hne : z1 ≠ w := fun h => by subst h; exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 ((G.mem_neighborFinset d1 z1).mpr hdz1)
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hz131.2).symm (dist_eq_one_iff_adj.mp (hA2_mem w hw2).2.2) hne hna]; exact even_two⟩
  have hBase2_card : Base2.card = beo + (Xset d1).card + A41_z.card + R2.card := by
    have hd12 : Disjoint (pEO G p q B) (Xset d1) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA : x ∈ A := by
        have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · exact (hA1_mem x h).1
        · exact (hA23_mem x h).1
        · exact (hA33_mem x h).1
      exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
    have hd123 : Disjoint (pEO G p q B ∪ Xset d1) A41_z := by
      rw [disjoint_union_left]; constructor
      · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans hA41_sub) oc.tc.hAB.symm
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have h41 := hA41_type x (mem_sdiff.mp hx2).1; have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA1_mem x h).2.2; omega
        · have := (hA23_mem x h).2.2; omega
        · have := (hA33_mem x h).2.2; omega
    have hd1234 : Disjoint (pEO G p q B ∪ Xset d1 ∪ A41_z) R2 := by
      rw [disjoint_union_left]; constructor
      · rw [disjoint_union_left]; constructor
        · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans (sdiff_subset.trans (fun z hz => (hA2_mem z hz).1))) oc.tc.hAB.symm
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h31 := (hA2_mem x (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
          have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h
          · have := (hA1_mem x h).2.2; omega
          · have := (hA23_mem x h).2.2; omega
          · have := (hA33_mem x h).2.2; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        have h41 := hA41_type x (mem_sdiff.mp hx1).1; have h31 := (hA2_mem x (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2; omega
    dsimp only [Base2]; rw [card_union_of_disjoint hd1234, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
  let F1 := evenOther G z1 ∩ A1_rem
  let F2 := evenOther G z1 ∩ Dout2
  let F3 := evenOther G z1 ∩ (G.neighborFinset d1 ∩ A2)
  have hF123_bd : Base2.card + F1.card + F2.card + F3.card ≤ k := by
    have hdB1 : Disjoint Base2 F1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hrem := (mem_inter.mp hx2).2
      have hx1' := (mem_sdiff.mp hrem).1; have hnd1 := (mem_sdiff.mp hrem).2
      simp only [Base2, mem_union] at hx1
      rcases hx1 with ((hB | hX) | h41) | hR
      · exact Finset.disjoint_left.mp oc.tc.hAB (hA1_mem x hx1').1 (mem_filter.mp hB).1
      · exact hnd1 (mem_inter.mp hX).1
      · have := hA41_type x (mem_sdiff.mp h41).1; have := (hA1_mem x hx1').2; omega
      · have := (hA2_mem x (mem_sdiff.mp (mem_sdiff.mp hR).1).1).2; have := (hA1_mem x hx1').2; omega
    have hdB2 : Disjoint (Base2 ∪ F1) F2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hd' := mem_of_mem_erase (hDout2_sub (mem_inter.mp hx2).2)
      have h22 := (hD_mem x hd').2
      simp only [Base2, F1, mem_union] at hx1
      rcases hx1 with (((hB | hX) | h41) | hR) | hF1
      · exact Finset.disjoint_left.mp oc.tc.hAB (hD_mem x hd').1 (mem_filter.mp hB).1
      · have hm := (mem_inter.mp hX).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA1_mem x h).2.2; omega
        · have := (hA23_mem x h).2.2; omega
        · have := (hA33_mem x h).2.2; omega
      · have := hA41_type x (mem_sdiff.mp h41).1; omega
      · have := (hA2_mem x (mem_sdiff.mp (mem_sdiff.mp hR).1).1).2; omega
      · have := (hA1_mem x (mem_sdiff.mp (mem_inter.mp hF1).2).1).2; omega
    have hdB3 : Disjoint (Base2 ∪ F1 ∪ F2) F3 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA2 := (mem_inter.mp (mem_inter.mp hx2).2).2
      have hxd1 := (mem_inter.mp (mem_inter.mp hx2).2).1
      have h31 := (hA2_mem x hxA2).2
      simp only [Base2, F1, F2, mem_union] at hx1
      rcases hx1 with ((((hB | hX) | h41) | hR) | hF1) | hF2
      · exact Finset.disjoint_left.mp oc.tc.hAB (hA2_mem x hxA2).1 (mem_filter.mp hB).1
      · have hm := (mem_inter.mp hX).2; simp only [mem_union] at hm
        rcases hm with (h | h) | h
        · have := (hA1_mem x h).2.2; omega
        · have := (hA23_mem x h).2.2; omega
        · have := (hA33_mem x h).2.2; omega
      · have := hA41_type x (mem_sdiff.mp h41).1; omega
      · exact (mem_sdiff.mp (mem_sdiff.mp hR).1).2 hxd1
      · have := (hA1_mem x (mem_sdiff.mp (mem_inter.mp hF1).2).1).2; omega
      · have := (hD_mem x (mem_of_mem_erase (hDout2_sub (mem_inter.mp hF2).2))).2; omega
    have hsub : Base2 ∪ F1 ∪ F2 ∪ F3 ⊆ evenOther G z1 :=
      union_subset (union_subset (union_subset hBase2_sub inter_subset_left) inter_subset_left) inter_subset_left
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdB3, card_union_of_disjoint hdB2, card_union_of_disjoint hdB1] at h1
    have := card_evenOther_le hb z1; omega
  have hDout2_dich (d : V) (hd : d ∈ Dout2) :
      (G.Adj z1 d ∧ ∀ u ∈ G.neighborFinset d ∩ A1_rem, u ∈ F1) ∨
      (¬G.Adj z1 d ∧ (d ∈ F2 ∨ ∀ v ∈ G.neighborFinset d ∩ A2, v ∈ R2 ∪ F3)) := by
    have hdD := mem_of_mem_erase (hDout2_sub hd)
    have hz131 := (hA2_mem z1 hz1).2
    by_cases hadj : G.Adj z1 d
    · left; refine ⟨hadj, fun u hu => mem_inter.mpr ⟨?_, (mem_inter.mp hu).2⟩⟩
      have hdu := (G.mem_neighborFinset d u).mp (mem_inter.mp hu).1
      have hu1' := (mem_sdiff.mp (mem_inter.mp hu).2).1
      have hne : z1 ≠ u := fun h => by have := (hA1_mem u hu1').2.2; rw [← h] at this; omega
      have hna : ¬G.Adj z1 u := fun ha => by have := ha.diff_dist_adj (u := q); have := (hA1_mem u hu1').2.2; omega
      exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hadj hdu hne hna]; exact even_two⟩
    · right; refine ⟨hadj, ?_⟩
      by_cases hhit : ∃ v ∈ G.neighborFinset d ∩ A2, G.Adj z1 v
      · left
        obtain ⟨v, hv, hvz1⟩ := hhit
        have hdv := (G.mem_neighborFinset d v).mp (mem_inter.mp hv).1
        have hne : z1 ≠ d := fun h => by have := (hD_mem d hdD).2.2; rw [← h] at this; omega
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc hvz1 hdv.symm hne hadj]; exact even_two⟩, hd⟩
      · right; intro v hv
        push Not at hhit
        have hna : ¬G.Adj z1 v := hhit v hv
        have hvA2 := (mem_inter.mp hv).2
        have hdv := (G.mem_neighborFinset d v).mp (mem_inter.mp hv).1
        have hne : z1 ≠ v := fun h => by subst h; exact hadj hdv.symm
        rw [mem_union]; by_cases hd1v : v ∈ G.neighborFinset d1
        · right
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne.symm, ?_⟩, mem_inter.mpr ⟨hd1v, hvA2⟩⟩
          rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hz131.2).symm (dist_eq_one_iff_adj.mp (hA2_mem v hvA2).2.2) hne hna]
          exact even_two
        · left
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA2, hd1v⟩, fun hz1v => hna ((G.mem_neighborFinset z1 v).mp hz1v)⟩
  -- Helper: if every d in Dout1 has (N(d) cap A1) disjoint from C1 and card <= bnd:
  have hDout1_conseq (bnd : ℕ) (hdisC1 : ∀ d ∈ Dout1, ∀ u ∈ C1, ¬G.Adj d u)
      (hbnd : ∀ d ∈ Dout1, (G.neighborFinset d ∩ A1).card ≤ bnd) :
      let m1_min := max (ceilDiv ((A2.card - y1 - lA2) * min_dv + min lA2 (A2.card - y1)) cap_y)
          (if lA2 < A2.card - y1 then min_dv else if 0 < A2.card - y1 then 1 else 0)
      m1_min ≤ D.card - 1 ∧
      C1.card ≤ (D.card - 1 - m1_min) * cap_x ∧
      e1_lb ≤ x1 + m1_min * min cap_x bnd + (D.card - 1 - m1_min) * cap_x ∧
      ((min capX (bnd + aeo3 + A33.card) + capY + (D.card - 1) < k ∨ (mode = 0 ∧ rem_low_D < D.card ∧ bnd < x1)) →
        m1_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1) := by
    intro m1_min
    have hm1_le_m : Dout1.card ≤ D.card - 1 := by
      have := card_le_card hDout1_sub; rw [card_erase_of_mem hd1] at this; exact this
    refine ⟨hm1_ge.trans hm1_le_m, ?_, ?_, ?_⟩
    · -- C1 is covered by (D.erase d1) \ Dout1!
      let Din := D.erase d1 \ Dout1
      have hC1_sub : C1 ⊆ Din.biUnion (fun d => G.neighborFinset d ∩ A1) := by
        intro u hu
        have huA1 := (mem_sdiff.mp (mem_inter.mp hu).2).1
        have hnd1 := (mem_sdiff.mp (mem_inter.mp hu).2).2
        obtain ⟨d, hd, hud⟩ := hA1_has_D u huA1
        have hne : d ≠ d1 := fun h => hnd1 ((G.mem_neighborFinset d1 u).mpr (h ▸ hud.symm))
        have hnout : d ∉ Dout1 := fun hdo => hdisC1 d hdo u hu hud.symm
        exact mem_biUnion.mpr ⟨d, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, hnout⟩, mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hud.symm, huA1⟩⟩
      have h1 : C1.card ≤ Din.card * cap_x := by
        calc C1.card ≤ ∑ d ∈ Din, (G.neighborFinset d ∩ A1).card := (card_le_card hC1_sub).trans card_biUnion_le
          _ ≤ ∑ _d ∈ Din, cap_x := sum_le_sum fun d hd => hxd_le d (mem_of_mem_erase (mem_sdiff.mp hd).1)
          _ = Din.card * cap_x := by simp
      have hDin_c : Din.card = D.card - 1 - Dout1.card := by
        rw [card_sdiff_of_subset hDout1_sub, card_erase_of_mem hd1]
      have hle : D.card - 1 - Dout1.card ≤ D.card - 1 - m1_min := by omega
      exact h1.trans (by rw [hDin_c]; exact Nat.mul_le_mul_right cap_x hle)
    · -- Sum of x_d over D <= x1 + Dout1.card * min cap_x bnd + (D.card - 1 - Dout1.card) * cap_x
      let Din := D.erase d1 \ Dout1
      have hsum_eq : edgeSum (G := G) D A1 =
          x1 + (∑ d ∈ Dout1, (G.neighborFinset d ∩ A1).card) + ∑ d ∈ Din, (G.neighborFinset d ∩ A1).card := by
        unfold edgeSum
        rw [← add_sum_erase D (fun d => (G.neighborFinset d ∩ A1).card) hd1]
        have hpart : D.erase d1 = Dout1 ∪ Din := (union_sdiff_of_subset hDout1_sub).symm
        rw [hpart, sum_union disjoint_sdiff_self_right, Nat.add_assoc]
      have h1 : (∑ d ∈ Dout1, (G.neighborFinset d ∩ A1).card) ≤ Dout1.card * min cap_x bnd := by
        calc _ ≤ ∑ _d ∈ Dout1, min cap_x bnd := sum_le_sum fun d hd =>
              le_min (hxd_le d (mem_of_mem_erase (hDout1_sub hd))) (hbnd d hd)
          _ = Dout1.card * min cap_x bnd := by simp
      have h2 : (∑ d ∈ Din, (G.neighborFinset d ∩ A1).card) ≤ (D.card - 1 - Dout1.card) * cap_x := by
        calc _ ≤ ∑ _d ∈ Din, cap_x := sum_le_sum fun d hd => hxd_le d (mem_of_mem_erase (mem_sdiff.mp hd).1)
          _ = Din.card * cap_x := by simp
          _ = (D.card - 1 - Dout1.card) * cap_x := by rw [card_sdiff_of_subset hDout1_sub, card_erase_of_mem hd1]
      have hDout1_le : Dout1.card ≤ D.card - 1 := by
        have := card_le_card hDout1_sub; rw [card_erase_of_mem hd1] at this; exact this
      have hmono := sum_swap_le hm1_ge hDout1_le (min_le_left cap_x bnd)
      rw [Nat.add_assoc]
      exact he1_lb_le.trans (hsum_eq.le.trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left ((Nat.add_le_add h1 h2).trans hmono) x1))
    · intro hlow_cond
      have hsub : Dout1 ⊆ D.erase d1 ∩ Low := by
        intro d hd
        refine mem_inter.mpr ⟨hDout1_sub hd, (hLow_iff d).mpr ?_⟩
        have hdD := mem_of_mem_erase (hDout1_sub hd)
        rcases hlow_cond with hdeg_lt | ⟨hm0, hlt, hb_lt⟩
        · have h1 := hdeg_D d hdD; have h2 := hX_le_capX d hdD; have h3 := hX_split d
          have h4 := hY_le_capY d hdD; have h5 := hbnd d hd
          have h6 : (G.neighborFinset d ∩ A23).card ≤ aeo3 := (card_le_card inter_subset_right).trans hA23_le
          have h7 : (G.neighborFinset d ∩ A33).card ≤ A33.card := card_le_card inter_subset_right
          omega
        · by_contra! hhi
          have := hmode_minx hm0 hlt d hdD hhi
          have := hbnd d hd
          omega
      exact hm1_ge.trans ((card_le_card hsub).trans hd1_low_rem)
  -- Symmetric helper for Dout2:
  have hDout2_conseq (bnd : ℕ) (hdisC2 : ∀ d ∈ Dout2, ∀ v ∈ C2, ¬G.Adj d v)
      (hbnd : ∀ d ∈ Dout2, (G.neighborFinset d ∩ A2).card ≤ bnd) :
      let m2_min := max (ceilDiv ((A1.card - x1 - lA1) * min_du + min lA1 (A1.card - x1)) cap_x)
          (if lA1 < A1.card - x1 then min_du else if 0 < A1.card - x1 then 1 else 0)
      m2_min ≤ D.card - 1 ∧
      C2.card ≤ (D.card - 1 - m2_min) * cap_y ∧
      e2_lb ≤ y1 + m2_min * min cap_y bnd + (D.card - 1 - m2_min) * cap_y ∧
      ((capX + min capY (bnd + aoe3 + A33.card) + (D.card - 1) < k ∨ (mode = 1 ∧ rem_low_D < D.card ∧ bnd < y1)) →
        m2_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1) := by
    intro m2_min
    have hm2_le_m : Dout2.card ≤ D.card - 1 := by
      have := card_le_card hDout2_sub; rw [card_erase_of_mem hd1] at this; exact this
    refine ⟨hm2_ge.trans hm2_le_m, ?_, ?_, ?_⟩
    · let Din := D.erase d1 \ Dout2
      have hC2_sub : C2 ⊆ Din.biUnion (fun d => G.neighborFinset d ∩ A2) := by
        intro v hv
        have hvA2 := (mem_sdiff.mp (mem_inter.mp hv).2).1
        have hnd1 := (mem_sdiff.mp (mem_inter.mp hv).2).2
        obtain ⟨d, hd, hvd⟩ := hA2_has_D v hvA2
        have hne : d ≠ d1 := fun h => hnd1 ((G.mem_neighborFinset d1 v).mpr (h ▸ hvd.symm))
        have hnout : d ∉ Dout2 := fun hdo => hdisC2 d hdo v hv hvd.symm
        exact mem_biUnion.mpr ⟨d, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, hnout⟩, mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hvd.symm, hvA2⟩⟩
      have h1 : C2.card ≤ Din.card * cap_y := by
        calc C2.card ≤ ∑ d ∈ Din, (G.neighborFinset d ∩ A2).card := (card_le_card hC2_sub).trans card_biUnion_le
          _ ≤ ∑ _d ∈ Din, cap_y := sum_le_sum fun d hd => hyd_le d (mem_of_mem_erase (mem_sdiff.mp hd).1)
          _ = Din.card * cap_y := by simp
      have hDin_c : Din.card = D.card - 1 - Dout2.card := by
        rw [card_sdiff_of_subset hDout2_sub, card_erase_of_mem hd1]
      have hle : D.card - 1 - Dout2.card ≤ D.card - 1 - m2_min := by omega
      exact h1.trans (by rw [hDin_c]; exact Nat.mul_le_mul_right cap_y hle)
    · let Din := D.erase d1 \ Dout2
      have hsum_eq : edgeSum (G := G) D A2 =
          y1 + (∑ d ∈ Dout2, (G.neighborFinset d ∩ A2).card) + ∑ d ∈ Din, (G.neighborFinset d ∩ A2).card := by
        unfold edgeSum
        rw [← add_sum_erase D (fun d => (G.neighborFinset d ∩ A2).card) hd1]
        have hpart : D.erase d1 = Dout2 ∪ Din := (union_sdiff_of_subset hDout2_sub).symm
        rw [hpart, sum_union disjoint_sdiff_self_right, Nat.add_assoc]
      have h1 : (∑ d ∈ Dout2, (G.neighborFinset d ∩ A2).card) ≤ Dout2.card * min cap_y bnd := by
        calc _ ≤ ∑ _d ∈ Dout2, min cap_y bnd := sum_le_sum fun d hd =>
              le_min (hyd_le d (mem_of_mem_erase (hDout2_sub hd))) (hbnd d hd)
          _ = Dout2.card * min cap_y bnd := by simp
      have h2 : (∑ d ∈ Din, (G.neighborFinset d ∩ A2).card) ≤ (D.card - 1 - Dout2.card) * cap_y := by
        calc _ ≤ ∑ _d ∈ Din, cap_y := sum_le_sum fun d hd => hyd_le d (mem_of_mem_erase (mem_sdiff.mp hd).1)
          _ = Din.card * cap_y := by simp
          _ = (D.card - 1 - Dout2.card) * cap_y := by rw [card_sdiff_of_subset hDout2_sub, card_erase_of_mem hd1]
      have hDout2_le : Dout2.card ≤ D.card - 1 := by
        have := card_le_card hDout2_sub; rw [card_erase_of_mem hd1] at this; exact this
      have hmono := sum_swap_le hm2_ge hDout2_le (min_le_left cap_y bnd)
      rw [Nat.add_assoc]
      exact he2_lb_le.trans (hsum_eq.le.trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left ((Nat.add_le_add h1 h2).trans hmono) y1))
    · intro hlow_cond
      have hsub : Dout2 ⊆ D.erase d1 ∩ Low := by
        intro d hd
        refine mem_inter.mpr ⟨hDout2_sub hd, (hLow_iff d).mpr ?_⟩
        have hdD := mem_of_mem_erase (hDout2_sub hd)
        rcases hlow_cond with hdeg_lt | ⟨hm1, hlt, hb_lt⟩
        · have h1 := hdeg_D d hdD; have h2 := hY_le_capY d hdD; have h3 := hY_split d
          have h4 := hX_le_capX d hdD; have h5 := hbnd d hd
          have h6 : (G.neighborFinset d ∩ A32).card ≤ aoe3 := (card_le_card inter_subset_right).trans hA32_le
          have h7 : (G.neighborFinset d ∩ A33).card ≤ A33.card := card_le_card inter_subset_right
          omega
        · by_contra! hhi
          have := hmode_miny hm1 hlt d hdD hhi
          have := hbnd d hd
          omega
      exact hm2_ge.trans ((card_le_card hsub).trans hd1_low_rem)
  -- Verify s1_ok and s2_ok propositions!
  have hs1_prop :
      let rem2 := A2.card - y1
      let m1_min := max (ceilDiv ((rem2 - lA2) * min_dv + min lA2 rem2) cap_y) (if lA2 < rem2 then min_dv else if 0 < rem2 then 1 else 0)
      if rem2 = 0 ∨ boe + (y1 + t32 + t33) + A14_u.card + R1.card + 2 ≤ k then
        ¬(lA1 < x1) ∨ k ≤ A1.card - R1.card + D.card + aee_p + aeo3 + A14.card
      else if boe + (y1 + t32 + t33) + A14_u.card + R1.card = k then
        1 ≤ R1.card ∧ m1_min ≤ D.card - 1 ∧ C1.card ≤ (D.card - 1 - m1_min) * cap_x ∧
        e1_lb ≤ x1 + m1_min * min cap_x R1.card + (D.card - 1 - m1_min) * cap_x ∧
        (¬(lA1 < x1) ∨ k ≤ A1.card - R1.card + (D.card - m1_min) + aee_p + aeo3 + A14.card) ∧
        ((min capX (R1.card + aeo3 + A33.card) + capY + (D.card - 1) < k ∨ (mode = 0 ∧ rem_low_D < D.card ∧ R1.card < x1)) →
          m1_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1)
      else
        if 1 ≤ R1.card then
          ¬(lA1 < x1) ∨ k ≤ A1.card - R1.card + D.card + aee_p + aeo3 + A14.card
        else
          (¬(lA1 < x1) ∨ k ≤ A1.card + D.card + aee_p + aeo3 + A14.card) ∧
          (rem2 ≤ 1 ∨ m1_min ≤ 1 ∨
            (m1_min ≤ D.card - 1 ∧ C1.card ≤ (D.card - 1 - m1_min) * cap_x ∧
             e1_lb ≤ x1 + m1_min + (D.card - 1 - m1_min) * cap_x ∧
             ((min capX (1 + aeo3 + A33.card) + capY + (D.card - 1) < k ∨ (mode = 0 ∧ rem_low_D < D.card ∧ 1 < x1)) →
               m1_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1))) := by
    dsimp only
    by_cases hcase1 : A2.card - y1 = 0 ∨ boe + (y1 + t32 + t33) + A14_u.card + R1.card + 2 ≤ k
    · rw [if_pos hcase1]
      by_cases hlt : lA1 < x1
      · right; have := hu1_hi hlt; have := hdeg_u1_ex ∅ (empty_subset _) (by simp); simp at this; omega
      · left; exact hlt
    · rw [if_neg hcase1]
      by_cases hcase2 : boe + (y1 + t32 + t33) + A14_u.card + R1.card = k
      · rw [if_pos hcase2]
        -- slack1 = 0: E1 = E2 = E3 = empty!
        have hE10 : E1.card = 0 := by omega
        have hE20 : E2.card = 0 := by omega
        have hE30 : E3.card = 0 := by omega
        have hDout1_nadj (d : V) (hd : d ∈ Dout1) : ¬G.Adj u1 d := by
          rcases hDout1_dich d hd with ⟨_, hE1⟩ | ⟨hna, _⟩
          · obtain ⟨v, hv⟩ := (mem_filter.mp hd).2
            have := card_pos.mpr ⟨v, hE1 v hv⟩; omega
          · exact hna
        have hDout1_in_R1 (d : V) (hd : d ∈ Dout1) : G.neighborFinset d ∩ A1 ⊆ R1 := by
          rcases hDout1_dich d hd with ⟨_, hE1⟩ | ⟨_, h2 | h3⟩
          · obtain ⟨v, hv⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨v, hE1 v hv⟩; omega
          · have := card_pos.mpr ⟨d, h2⟩; omega
          · intro u hu; rcases mem_union.mp (h3 u hu) with hR | hE3
            · exact hR
            · have := card_pos.mpr ⟨u, hE3⟩; omega
        have hR1_pos : 1 ≤ R1.card := by
          have hrem_pos : 0 < A2_rem.card := by omega
          obtain ⟨v, hv⟩ := card_pos.mp hrem_pos
          obtain ⟨d, hd, hvd⟩ := hA2_has_D v (mem_sdiff.mp hv).1
          have hne : d ≠ d1 := fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset d1 v).mpr (h ▸ hvd.symm))
          have hdout : d ∈ Dout1 := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hvd.symm, hv⟩⟩⟩
          obtain ⟨u, hu, hdu⟩ := hD_has_A1 d hd
          exact card_pos.mpr ⟨u, hDout1_in_R1 d hdout (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, hu⟩)⟩
        have hc := hDout1_conseq R1.card
          (fun d hd u hu hdu => (mem_sdiff.mp (hDout1_in_R1 d hd (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, (mem_sdiff.mp (mem_inter.mp hu).2).1⟩))).2 (mem_inter.mp hu).1)
          (fun d hd => card_le_card (hDout1_in_R1 d hd))
        refine ⟨hR1_pos, hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2⟩
        by_cases hlt : lA1 < x1
        · right
          have h1 := hu1_hi hlt
          have h2 := hdeg_u1_ex Dout1 (hDout1_sub.trans (erase_subset _ _)) hDout1_nadj
          omega
        · left; exact hlt
      · rw [if_neg hcase2]
        by_cases hr : 1 ≤ R1.card
        · rw [if_pos hr]
          by_cases hlt : lA1 < x1
          · right; have := hu1_hi hlt; have := hdeg_u1_ex ∅ (empty_subset _) (by simp); simp at this; omega
          · left; exact hlt
        · rw [if_neg hr]
          -- slack1 = 1 AND R1.card = 0!
          have hR10 : R1.card = 0 := by omega
          have hEsum : E1.card + E2.card + E3.card ≤ 1 := by omega
          refine ⟨?_, ?_⟩
          · by_cases hlt : lA1 < x1
            · right; have := hu1_hi hlt; have := hdeg_u1_ex ∅ (empty_subset _) (by simp); simp at this; omega
            · left; exact hlt
          · by_cases hE1_1 : E1.card = 1
            · -- E2 = E3 = 0, so EVERY d in Dout1 has G.Adj u1 d, hence A2_rem subset E1 => rem2 <= 1!
              left
              have hE20 : E2.card = 0 := by omega
              have hE30 : E3.card = 0 := by omega
              have hsub : A2_rem ⊆ E1 := by
                intro v hv
                obtain ⟨d, hd, hvd⟩ := hA2_has_D v (mem_sdiff.mp hv).1
                have hne : d ≠ d1 := fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset d1 v).mpr (h ▸ hvd.symm))
                have hdout : d ∈ Dout1 := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hvd.symm, hv⟩⟩⟩
                rcases hDout1_dich d hdout with ⟨_, hE1⟩ | ⟨_, h2 | h3⟩
                · exact hE1 v (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hvd.symm, hv⟩)
                · have := card_pos.mpr ⟨d, h2⟩; omega
                · obtain ⟨u, hu, hdu⟩ := hD_has_A1 d hd
                  rcases mem_union.mp (h3 u (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, hu⟩)) with hR | hE3
                  · have := card_pos.mpr ⟨u, hR⟩; omega
                  · have := card_pos.mpr ⟨u, hE3⟩; omega
              have := card_le_card hsub; omega
            · by_cases hE2_1 : E2.card = 1
              · -- E1 = E3 = 0, so Dout1 subset E2 => Dout1.card <= 1 => m1_min <= 1!
                right; left
                have hE10 : E1.card = 0 := by omega
                have hE30 : E3.card = 0 := by omega
                have hsub : Dout1 ⊆ E2 := by
                  intro d hd
                  rcases hDout1_dich d hd with ⟨_, hE1⟩ | ⟨_, h2 | h3⟩
                  · obtain ⟨v, hv⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨v, hE1 v hv⟩; omega
                  · exact h2
                  · obtain ⟨u, hu, hdu⟩ := hD_has_A1 d (mem_of_mem_erase (hDout1_sub hd))
                    rcases mem_union.mp (h3 u (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, hu⟩)) with hR | hE3
                    · have := card_pos.mpr ⟨u, hR⟩; omega
                    · have := card_pos.mpr ⟨u, hE3⟩; omega
                have := card_le_card hsub; omega
              · -- E1 = E2 = 0, E3.card <= 1! Every d in Dout1 has N(d) cap A1 subset E3 (disjoint from C1, card <= 1)!
                right; right
                have hE10 : E1.card = 0 := by omega
                have hE20 : E2.card = 0 := by omega
                have hE3_le1 : E3.card ≤ 1 := by omega
                have hDout1_in_E3 (d : V) (hd : d ∈ Dout1) : G.neighborFinset d ∩ A1 ⊆ E3 := by
                  rcases hDout1_dich d hd with ⟨_, hE1⟩ | ⟨_, h2 | h3⟩
                  · obtain ⟨v, hv⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨v, hE1 v hv⟩; omega
                  · have := card_pos.mpr ⟨d, h2⟩; omega
                  · intro u hu; rcases mem_union.mp (h3 u hu) with hR | hE3
                    · have := card_pos.mpr ⟨u, hR⟩; omega
                    · exact hE3
                have hc := hDout1_conseq 1
                  (fun d hd u hu hdu =>
                    (mem_sdiff.mp (mem_inter.mp hu).2).2 (mem_inter.mp (mem_inter.mp (hDout1_in_E3 d hd
                      (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, (mem_sdiff.mp (mem_inter.mp hu).2).1⟩))).2).1)
                  (fun d hd => (card_le_card (hDout1_in_E3 d hd)).trans hE3_le1)
                have hmin1 : min cap_x 1 = 1 := by dsimp only [cap_x]; omega
                dsimp only [cap_x] at hmin1 hc; rw [hmin1, mul_one] at hc
                exact hc
  -- Symmetric hs2_prop!
  have hs2_prop :
      let rem1 := A1.card - x1
      let m2_min := max (ceilDiv ((rem1 - lA1) * min_du + min lA1 rem1) cap_x) (if lA1 < rem1 then min_du else if 0 < rem1 then 1 else 0)
      if rem1 = 0 ∨ beo + (x1 + t23 + t33) + A41_z.card + R2.card + 2 ≤ k then
        ¬(lA2 < y1) ∨ k ≤ A2.card - R2.card + D.card + aee_q + aoe3 + A41.card
      else if beo + (x1 + t23 + t33) + A41_z.card + R2.card = k then
        1 ≤ R2.card ∧ m2_min ≤ D.card - 1 ∧ C2.card ≤ (D.card - 1 - m2_min) * cap_y ∧
        e2_lb ≤ y1 + m2_min * min cap_y R2.card + (D.card - 1 - m2_min) * cap_y ∧
        (¬(lA2 < y1) ∨ k ≤ A2.card - R2.card + (D.card - m2_min) + aee_q + aoe3 + A41.card) ∧
        ((capX + min capY (R2.card + aoe3 + A33.card) + (D.card - 1) < k ∨ (mode = 1 ∧ rem_low_D < D.card ∧ R2.card < y1)) →
          m2_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1)
      else
        if 1 ≤ R2.card then
          ¬(lA2 < y1) ∨ k ≤ A2.card - R2.card + D.card + aee_q + aoe3 + A41.card
        else
          (¬(lA2 < y1) ∨ k ≤ A2.card + D.card + aee_q + aoe3 + A41.card) ∧
          (rem1 ≤ 1 ∨ m2_min ≤ 1 ∨
            (m2_min ≤ D.card - 1 ∧ C2.card ≤ (D.card - 1 - m2_min) * cap_y ∧
             e2_lb ≤ y1 + m2_min + (D.card - 1 - m2_min) * cap_y ∧
             ((capX + min capY (1 + aoe3 + A33.card) + (D.card - 1) < k ∨ (mode = 1 ∧ rem_low_D < D.card ∧ 1 < y1)) →
               m2_min ≤ if k + t33 ≤ (x1 + t23 + t33) + (y1 + t32 + t33) + (D.card - 1) then rem_low_D else rem_low_D - 1))) := by
    dsimp only
    by_cases hcase1 : A1.card - x1 = 0 ∨ beo + (x1 + t23 + t33) + A41_z.card + R2.card + 2 ≤ k
    · rw [if_pos hcase1]
      by_cases hlt : lA2 < y1
      · right; have := hz1_hi hlt; have := hdeg_z1_ex ∅ (empty_subset _) (by simp); simp at this; omega
      · left; exact hlt
    · rw [if_neg hcase1]
      by_cases hcase2 : beo + (x1 + t23 + t33) + A41_z.card + R2.card = k
      · rw [if_pos hcase2]
        have hF10 : F1.card = 0 := by omega
        have hF20 : F2.card = 0 := by omega
        have hF30 : F3.card = 0 := by omega
        have hDout2_nadj (d : V) (hd : d ∈ Dout2) : ¬G.Adj z1 d := by
          rcases hDout2_dich d hd with ⟨_, hF1⟩ | ⟨hna, _⟩
          · obtain ⟨u, hu⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨u, hF1 u hu⟩; omega
          · exact hna
        have hDout2_in_R2 (d : V) (hd : d ∈ Dout2) : G.neighborFinset d ∩ A2 ⊆ R2 := by
          rcases hDout2_dich d hd with ⟨_, hF1⟩ | ⟨_, h2 | h3⟩
          · obtain ⟨u, hu⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨u, hF1 u hu⟩; omega
          · have := card_pos.mpr ⟨d, h2⟩; omega
          · intro v hv; rcases mem_union.mp (h3 v hv) with hR | hF3
            · exact hR
            · have := card_pos.mpr ⟨v, hF3⟩; omega
        have hR2_pos : 1 ≤ R2.card := by
          have hrem_pos : 0 < A1_rem.card := by omega
          obtain ⟨u, hu⟩ := card_pos.mp hrem_pos
          obtain ⟨d, hd, hud⟩ := hA1_has_D u (mem_sdiff.mp hu).1
          have hne : d ≠ d1 := fun h => (mem_sdiff.mp hu).2 ((G.mem_neighborFinset d1 u).mpr (h ▸ hud.symm))
          have hdout : d ∈ Dout2 := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hud.symm, hu⟩⟩⟩
          obtain ⟨v, hv, hdv⟩ := hD_has_A2 d hd
          exact card_pos.mpr ⟨v, hDout2_in_R2 d hdout (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, hv⟩)⟩
        have hc := hDout2_conseq R2.card
          (fun d hd v hv hdv => (mem_sdiff.mp (hDout2_in_R2 d hd (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, (mem_sdiff.mp (mem_inter.mp hv).2).1⟩))).2 (mem_inter.mp hv).1)
          (fun d hd => card_le_card (hDout2_in_R2 d hd))
        refine ⟨hR2_pos, hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2⟩
        by_cases hlt : lA2 < y1
        · right; have h1 := hz1_hi hlt; have h2 := hdeg_z1_ex Dout2 (hDout2_sub.trans (erase_subset _ _)) hDout2_nadj; omega
        · left; exact hlt
      · rw [if_neg hcase2]
        by_cases hr : 1 ≤ R2.card
        · rw [if_pos hr]
          by_cases hlt : lA2 < y1
          · right; have := hz1_hi hlt; have := hdeg_z1_ex ∅ (empty_subset _) (by simp); simp at this; omega
          · left; exact hlt
        · rw [if_neg hr]
          have hR20 : R2.card = 0 := by omega
          have hFsum : F1.card + F2.card + F3.card ≤ 1 := by omega
          refine ⟨?_, ?_⟩
          · by_cases hlt : lA2 < y1
            · right; have := hz1_hi hlt; have := hdeg_z1_ex ∅ (empty_subset _) (by simp); simp at this; omega
            · left; exact hlt
          · by_cases hF1_1 : F1.card = 1
            · left
              have hF20 : F2.card = 0 := by omega
              have hF30 : F3.card = 0 := by omega
              have hsub : A1_rem ⊆ F1 := by
                intro u hu
                obtain ⟨d, hd, hud⟩ := hA1_has_D u (mem_sdiff.mp hu).1
                have hne : d ≠ d1 := fun h => (mem_sdiff.mp hu).2 ((G.mem_neighborFinset d1 u).mpr (h ▸ hud.symm))
                have hdout : d ∈ Dout2 := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hd⟩, ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hud.symm, hu⟩⟩⟩
                rcases hDout2_dich d hdout with ⟨_, hF1⟩ | ⟨_, h2 | h3⟩
                · exact hF1 u (mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hud.symm, hu⟩)
                · have := card_pos.mpr ⟨d, h2⟩; omega
                · obtain ⟨v, hv, hdv⟩ := hD_has_A2 d hd
                  rcases mem_union.mp (h3 v (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, hv⟩)) with hR | hF3
                  · have := card_pos.mpr ⟨v, hR⟩; omega
                  · have := card_pos.mpr ⟨v, hF3⟩; omega
              have := card_le_card hsub; omega
            · by_cases hF2_1 : F2.card = 1
              · right; left
                have hF10 : F1.card = 0 := by omega
                have hF30 : F3.card = 0 := by omega
                have hsub : Dout2 ⊆ F2 := by
                  intro d hd
                  rcases hDout2_dich d hd with ⟨_, hF1⟩ | ⟨_, h2 | h3⟩
                  · obtain ⟨u, hu⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨u, hF1 u hu⟩; omega
                  · exact h2
                  · obtain ⟨v, hv, hdv⟩ := hD_has_A2 d (mem_of_mem_erase (hDout2_sub hd))
                    rcases mem_union.mp (h3 v (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, hv⟩)) with hR | hF3
                    · have := card_pos.mpr ⟨v, hR⟩; omega
                    · have := card_pos.mpr ⟨v, hF3⟩; omega
                have := card_le_card hsub; omega
              · right; right
                have hF10 : F1.card = 0 := by omega
                have hF20 : F2.card = 0 := by omega
                have hF3_le1 : F3.card ≤ 1 := by omega
                have hDout2_in_F3 (d : V) (hd : d ∈ Dout2) : G.neighborFinset d ∩ A2 ⊆ F3 := by
                  rcases hDout2_dich d hd with ⟨_, hF1⟩ | ⟨_, h2 | h3⟩
                  · obtain ⟨u, hu⟩ := (mem_filter.mp hd).2; have := card_pos.mpr ⟨u, hF1 u hu⟩; omega
                  · have := card_pos.mpr ⟨d, h2⟩; omega
                  · intro v hv; rcases mem_union.mp (h3 v hv) with hR | hF3
                    · have := card_pos.mpr ⟨v, hR⟩; omega
                    · exact hF3
                have hc := hDout2_conseq 1
                  (fun d hd v hv hdv =>
                    (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_inter.mp (mem_inter.mp (hDout2_in_F3 d hd
                      (mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, (mem_sdiff.mp (mem_inter.mp hv).2).1⟩))).2).1)
                  (fun d hd => (card_le_card (hDout2_in_F3 d hd)).trans hF3_le1)
                have hmin1 : min cap_y 1 = 1 := by dsimp only [cap_y]; omega
                dsimp only [cap_y] at hmin1 hc; rw [hmin1, mul_one] at hc
                exact hc
  -- Finally instantiate the existential witnesses in dValid!
  have hx1_rw : x1 - 1 + 1 = x1 := by clear * - hx1_pos; omega
  have hy1_rw : y1 - 1 + 1 = y1 := by clear * - hy1_pos; omega
  have hCR1' : C1.card + R1.card = A1.card - x1 := by
    have h1 := hCR1; have h2 := hA1_rem_c; dsimp only [A1_rem] at h2; linarith only [h1, h2]
  have hCR2' : C2.card + R2.card = A2.card - y1 := by
    have h1 := hCR2; have h2 := hA2_rem_c; dsimp only [A2_rem] at h2; linarith only [h1, h2]
  have hc1_0_le : (boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1) ≤ C1.card := by
    clear * - hBase1_card hE123_bd hY1_eq hCR1'; omega
  have hc2_0_le : (beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1) ≤ C2.card := by
    clear * - hBase2_card hF123_bd hX1_eq hCR2'; omega
  have h14d_eq : A14.card - A14_u.card = A14_d.card := by clear * - h14_sp; omega
  have h41d_eq : A41.card - A41_z.card = A41_d.card := by clear * - h41_sp; omega
  have hC1_le : C1.card ≤ A1.card - x1 := by clear * - hCR1'; omega
  have hC2_le : C2.card ≤ A2.card - y1 := by clear * - hCR2'; omega
  have h14u_le : A14_u.card ≤ A14.card := by clear * - h14_sp; omega
  have h41z_le : A41_z.card ≤ A41.card := by clear * - h41_sp; omega
  have htr' : bee + 2 + A14_d.card + A41_d.card + C1.card + C2.card ≤ k := by
    have h1 : C1 = (A1 \ G.neighborFinset d1) ∩ G.neighborFinset u1 := inter_comm _ _
    have h2 : C2 = (A2 \ G.neighborFinset d1) ∩ G.neighborFinset z1 := inter_comm _ _
    have h3 : A14_d = A14 ∩ G.neighborFinset u1 := rfl
    have h4 : A41_d = A41 ∩ G.neighborFinset z1 := rfl
    rw [h1, h2, h3, h4]; exact htr
  have htr_c0 : bee + 2 + (A14.card - A14_u.card) + (A41.card - A41_z.card) +
      ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)) +
      ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)) ≤ k := by
    clear * - htr' h14d_eq h41d_eq hc1_0_le hc2_0_le; omega
  have hc1_bd : C1.card - ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)) <
      min (A1.card - x1) (k - (bee + 2 + (A14.card - A14_u.card) + (A41.card - A41_z.card) +
        ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)))) + 1 -
        ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)) := by
    clear * - htr' h14d_eq h41d_eq hc1_0_le hc2_0_le hC1_le; omega
  have hc2_bd : C2.card - ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)) <
      min (A2.card - y1) (k - (bee + 2 + (A14.card - A14_u.card) + (A41.card - A41_z.card) +
        (((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)) +
          (C1.card - ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)))))) + 1 -
        ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)) := by
    clear * - htr' h14d_eq h41d_eq hc1_0_le hc2_0_le hC2_le; omega
  have hc1_rw : ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)) +
      (C1.card - ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1))) = C1.card :=
    Nat.add_sub_of_le hc1_0_le
  have hc2_rw : ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)) +
      (C2.card - ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1))) = C2.card :=
    Nat.add_sub_of_le hc2_0_le
  have hr1_rw : A1.card - x1 - C1.card = R1.card := by clear * - hCR1'; omega
  have hr2_rw : A2.card - y1 - C2.card = R2.card := by clear * - hCR2'; omega
  unfold dValid
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨x1 - 1, by clear * - hx1_pos hx1_le; dsimp only [cap_x] at hx1_le; omega,
    y1 - 1, by clear * - hy1_pos hy1_le; dsimp only [cap_y] at hy1_le; omega,
    ⟨⟨by rw [hx1_rw]; exact hsum_x1, by rw [hy1_rw]; exact hsum_y1⟩,
      t23, by clear * - ht23_le; omega, ?_, t32, by clear * - ht32_le; omega, ?_, t33, by clear * - ht33_le; omega, ?_⟩⟩
  · split_ifs with h; exact hmode_t23 h; exact Nat.zero_le _
  · split_ifs with h; exact hmode_t32 h; exact Nat.zero_le _
  · simp only [hx1_rw, hy1_rw]
    refine ⟨⟨⟨⟨hX1_le, hY1_le⟩, ?_⟩, ?_⟩,
      A14_u.card, by clear * - h14u_le; omega,
      A41_z.card, by clear * - h41z_le; omega,
      htr_c0,
      C1.card - ((boe + (y1 + t32 + t33) + A14_u.card + A1.card) - (k + x1)), hc1_bd,
      C2.card - ((beo + (x1 + t23 + t33) + A41_z.card + A2.card) - (k + y1)), hc2_bd,
      ?_, ?_⟩
    · by_cases hhi : k + t33 ≤ x1 + t23 + t33 + (y1 + t32 + t33) + (D.card - 1)
      · exact Or.inr hhi
      · left
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨?_, fun h0 => ?_⟩
        · by_cases hle : mode ≤ 1
          · right; intro hlt; have h1 := hmode_hi (Or.inl ⟨hle, hlt⟩); clear * - h1 hdeg1 hhi; omega
          · exact Or.inl hle
        · have h1 := hmode_hi (Or.inr h0); clear * - h1 hdeg1 hhi; omega
    · by_cases hhi : k + t33 ≤ x1 + t23 + t33 + (y1 + t32 + t33) + (D.card - 1)
      · exact Or.inl hhi
      · right
        have hd1L : d1 ∈ D ∩ Low := mem_inter.mpr ⟨hd1, (hLow_iff d1).mpr (by clear * - hdeg1 hhi; omega)⟩
        have hpos : 1 ≤ lD := card_pos.mpr ⟨d1, hd1L⟩
        clear * - hpos hlD_le; omega
    · dsimp only [boe] at hc1_rw
      rw [hc1_rw, hr1_rw]
      by_cases h1 : A2.card - y1 = 0 ∨ boe + (y1 + t32 + t33) + A14_u.card + R1.card + 2 ≤ k
      · rw [if_pos h1] at hs1_prop
        rw [if_pos h1]
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact hs1_prop
      · rw [if_neg h1] at hs1_prop
        rw [if_neg h1]
        by_cases h2 : boe + (y1 + t32 + t33) + A14_u.card + R1.card = k
        · rw [if_pos h2] at hs1_prop
          rw [if_pos h2]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          rcases hs1_prop with ⟨p1, p2, p3, p4, p5, p6⟩
          refine ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, ?_⟩
          by_cases hlow : min capX (R1.card + aeo3 + A33.card) + capY + (D.card - 1) < k ∨
              (mode = 0 ∧ rem_low_D < D.card ∧ R1.card < x1)
          · exact Or.inr (p6 hlow)
          · left; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            push Not at hlow
            refine ⟨Nat.not_lt_of_ge hlow.1, ?_⟩
            by_cases hm0 : mode = 0
            · by_cases hlt : rem_low_D < D.card
              · exact Or.inr (Nat.not_lt_of_ge (hlow.2 hm0 hlt))
              · exact Or.inl (Or.inr hlt)
            · exact Or.inl (Or.inl hm0)
        · rw [if_neg h2] at hs1_prop
          rw [if_neg h2]
          by_cases h3 : 1 ≤ R1.card
          · rw [if_pos h3] at hs1_prop
            rw [if_pos h3]
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            exact hs1_prop
          · rw [if_neg h3] at hs1_prop
            rw [if_neg h3]
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            rcases hs1_prop with ⟨q1, q2 | q2 | ⟨r1, r2, r3, r4⟩⟩
            · exact ⟨q1, Or.inl (Or.inl q2)⟩
            · exact ⟨q1, Or.inl (Or.inr q2)⟩
            · refine ⟨q1, Or.inr ⟨⟨⟨r1, r2⟩, r3⟩, ?_⟩⟩
              by_cases hlow : min capX (1 + aeo3 + A33.card) + capY + (D.card - 1) < k ∨
                  (mode = 0 ∧ rem_low_D < D.card ∧ 1 < x1)
              · exact Or.inr (r4 hlow)
              · left; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                push Not at hlow
                refine ⟨Nat.not_lt_of_ge hlow.1, ?_⟩
                by_cases hm0 : mode = 0
                · by_cases hlt : rem_low_D < D.card
                  · exact Or.inr (Nat.not_lt_of_ge (hlow.2 hm0 hlt))
                  · exact Or.inl (Or.inr hlt)
                · exact Or.inl (Or.inl hm0)
    · dsimp only [beo] at hc2_rw
      rw [hc2_rw, hr2_rw]
      by_cases h1 : A1.card - x1 = 0 ∨ beo + (x1 + t23 + t33) + A41_z.card + R2.card + 2 ≤ k
      · rw [if_pos h1] at hs2_prop
        rw [if_pos h1]
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact hs2_prop
      · rw [if_neg h1] at hs2_prop
        rw [if_neg h1]
        by_cases h2 : beo + (x1 + t23 + t33) + A41_z.card + R2.card = k
        · rw [if_pos h2] at hs2_prop
          rw [if_pos h2]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          rcases hs2_prop with ⟨p1, p2, p3, p4, p5, p6⟩
          refine ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, ?_⟩
          by_cases hlow : capX + min capY (R2.card + aoe3 + A33.card) + (D.card - 1) < k ∨
              (mode = 1 ∧ rem_low_D < D.card ∧ R2.card < y1)
          · exact Or.inr (p6 hlow)
          · left; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            push Not at hlow
            refine ⟨Nat.not_lt_of_ge hlow.1, ?_⟩
            by_cases hm1 : mode = 1
            · by_cases hlt : rem_low_D < D.card
              · exact Or.inr (Nat.not_lt_of_ge (hlow.2 hm1 hlt))
              · exact Or.inl (Or.inr hlt)
            · exact Or.inl (Or.inl hm1)
        · rw [if_neg h2] at hs2_prop
          rw [if_neg h2]
          by_cases h3 : 1 ≤ R2.card
          · rw [if_pos h3] at hs2_prop
            rw [if_pos h3]
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            exact hs2_prop
          · rw [if_neg h3] at hs2_prop
            rw [if_neg h3]
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            rcases hs2_prop with ⟨q1, q2 | q2 | ⟨r1, r2, r3, r4⟩⟩
            · exact ⟨q1, Or.inl (Or.inl q2)⟩
            · exact ⟨q1, Or.inl (Or.inr q2)⟩
            · refine ⟨q1, Or.inr ⟨⟨⟨r1, r2⟩, r3⟩, ?_⟩⟩
              by_cases hlow : capX + min capY (1 + aoe3 + A33.card) + (D.card - 1) < k ∨
                  (mode = 1 ∧ rem_low_D < D.card ∧ 1 < y1)
              · exact Or.inr (r4 hlow)
              · left; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                push Not at hlow
                refine ⟨Nat.not_lt_of_ge hlow.1, ?_⟩
                by_cases hm1 : mode = 1
                · by_cases hlt : rem_low_D < D.card
                  · exact Or.inr (Nat.not_lt_of_ge (hlow.2 hm1 hlt))
                  · exact Or.inl (Or.inr hlt)
                · exact Or.inl (Or.inl hm1)

set_option maxHeartbeats 2000000 in
private lemma branch_3A_d3 (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hmin : 3 ≤ G.minDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hB0 : pOO G p q B = ∅)
    (hyp1 : fval G p q yp = -1) (hyq1 : fval G p q yq = 1)
    (bp bq : V) (hbpB : bp ∈ B) (hbp12 : G.dist p bp = 1 ∧ G.dist q bp = 2)
    (hbqB : bq ∈ B) (hbq21 : G.dist p bq = 2 ∧ G.dist q bq = 1)
    (hpq3 : G.dist p q = 3) : False := by
  classical
  let k := G.secondSmallestDegree
  have hpq_nEven : ¬Even (G.dist p q) := by rw [hpq3]; decide
  have hf_abs (u : V) : -3 ≤ fval G p q u ∧ fval G p q u ≤ 3 := by
    have h1 := hc.dist_triangle (u := p) (v := q) (w := u)
    have h2 := hc.dist_triangle (u := q) (v := p) (w := u)
    rw [SimpleGraph.dist_comm (u := q) (v := p)] at h2; unfold fval; omega
  -- Define core A sets
  let A1 := A.filter (fun u => G.dist p u = 1 ∧ G.dist q u = 3)
  let A2 := A.filter (fun v => G.dist p v = 3 ∧ G.dist q v = 1)
  let A33 := A.filter (fun w => G.dist p w = 3 ∧ G.dist q w = 3)
  let L5p := A.filter (fun u => G.dist p u = 3 ∧ G.dist q u = 5)
  let L5q := A.filter (fun v => G.dist p v = 5 ∧ G.dist q v = 3)
  let A13 := A1 ∪ L5p
  let A31 := A2 ∪ L5q
  have hd_A1_L5p : Disjoint A1 L5p := by
    rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hd_A2_L5q : Disjoint A2 L5q := by
    rw [Finset.disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hAoo_eq : pOO G p q A = A13 ∪ A31 ∪ A33 := by
    ext u; simp only [pOO, A13, A31, A1, A2, A33, L5p, L5q, mem_union, mem_filter]
    constructor
    · rintro ⟨huA, hpo, hqo⟩
      have habs := hf_abs u; have hpos := oc.tc.dist_pos_A hc huA
      have h5p := dist_le_five hc hb p u; have h5q := dist_le_five hc hb q u
      have h5bp := dist_le_five hc hb bp u
      rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2] at h5bp
      have htri := hc.dist_triangle (u := p) (v := u) (w := q)
      rw [SimpleGraph.dist_comm (u := u) (v := q)] at htri
      unfold fval at habs
      obtain ⟨m1, hm1⟩ := hpo; obtain ⟨m2, hm2⟩ := hqo
      have hcases : (G.dist p u = 1 ∧ G.dist q u = 3) ∨ (G.dist p u = 3 ∧ G.dist q u = 5) ∨
          (G.dist p u = 3 ∧ G.dist q u = 1) ∨ (G.dist p u = 5 ∧ G.dist q u = 3) ∨
          (G.dist p u = 3 ∧ G.dist q u = 3) := by omega
      rcases hcases with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨huA, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨huA, h⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨huA, h⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨huA, h⟩))
      · exact Or.inr ⟨huA, h⟩
    · rintro ((((⟨huA, h1, h2⟩ | ⟨huA, h1, h2⟩) | (⟨huA, h1, h2⟩ | ⟨huA, h1, h2⟩)) | ⟨huA, h1, h2⟩))
      · exact ⟨huA, by rw [h1]; exact odd_one, by rw [h2]; exact ⟨1, by omega⟩⟩
      · exact ⟨huA, by rw [h1]; exact ⟨1, by omega⟩, by rw [h2]; exact ⟨2, by omega⟩⟩
      · exact ⟨huA, by rw [h1]; exact ⟨1, by omega⟩, by rw [h2]; exact odd_one⟩
      · exact ⟨huA, by rw [h1]; exact ⟨2, by omega⟩, by rw [h2]; exact ⟨1, by omega⟩⟩
      · exact ⟨huA, by rw [h1]; exact ⟨1, by omega⟩, by rw [h2]; exact ⟨1, by omega⟩⟩
  have hd_13_31 : Disjoint A13 A31 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have hf1 : fval G p q u = -2 := by
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; unfold fval; omega)
    have hf2 : fval G p q u = 2 := by
      rcases mem_union.mp h2 with h | h <;> (have := (mem_filter.mp h).2; unfold fval; omega)
    omega
  have hd_12_33 : Disjoint (A13 ∪ A31) A33 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have h33 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> rcases mem_union.mp h with h' | h' <;>
      (have := (mem_filter.mp h').2; omega)
  have hAoo_card : (pOO G p q A).card = A1.card + L5p.card + A2.card + L5q.card + A33.card := by
    rw [hAoo_eq, card_union_of_disjoint hd_12_33, card_union_of_disjoint hd_13_31,
        card_union_of_disjoint hd_A1_L5p, card_union_of_disjoint hd_A2_L5q]; omega
  -- Basic bounds from p, q, bp, bq
  have hp_bd := evenOther_p_bound hb oc.tc
  have hq_bd := evenOther_q_bound hb oc.tc
  rw [if_neg hpq_nEven, add_zero] at hp_bd hq_bd
  have hbp_bd : (pOE G p q A).card + A13.card + A33.card + 1 ≤ k := by
    have hsub : insert q (pOE G p q A ∪ A13 ∪ A33) ⊆ evenOther G bp := by
      intro u hu; simp only [A13, mem_insert, mem_union] at hu
      rcases hu with rfl | (hoe | (h1 | h5)) | h33
      · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hqB (h ▸ hbpB), by rw [SimpleGraph.dist_comm, hbp12.2]; exact even_two⟩
      · have huA := (mem_filter.mp hoe).1
        have hpo := (mem_filter.mp hoe).2.1; have hqe := (mem_filter.mp hoe).2.2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2]
        by_cases hle : 1 + G.dist p u ≤ 2 + G.dist q u
        · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpo; exact ⟨m + 1, by omega⟩
        · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqe; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp h1).1; have h13 := (mem_filter.mp h1).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2, h13.1, h13.2]; decide
      · have huA := (mem_filter.mp h5).1; have h35 := (mem_filter.mp h5).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2, h35.1, h35.2]; decide
      · have huA := (mem_filter.mp h33).1; have h3 := (mem_filter.mp h33).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbpB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbpB huA, hbp12.1, hbp12.2, h3.1, h3.2]; decide
    have hd1 : Disjoint (pOE G p q A) A13 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hqe := (mem_filter.mp h1).2.2
      rcases mem_union.mp h2 with h | h <;> (have := (mem_filter.mp h).2.2; obtain ⟨m, hm⟩ := hqe; omega)
    have hd2 : Disjoint (pOE G p q A ∪ A13) A33 := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro u h1 h2
        have hqe := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; obtain ⟨m, hm⟩ := hqe; omega
      · rw [Finset.disjoint_left]; intro u h1 h2
        have h3 := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hq_not : q ∉ pOE G p q A ∪ A13 ∪ A33 := by
      intro h; simp only [A13, mem_union] at h
      rcases h with (h1 | (h2 | h2)) | h3
      · exact oc.tc.hqA (mem_filter.mp h1).1
      · exact oc.tc.hqA (mem_filter.mp h2).1
      · exact oc.tc.hqA (mem_filter.mp h2).1
      · exact oc.tc.hqA (mem_filter.mp h3).1
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hq_not, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h1
    have := card_evenOther_le hb bp; omega
  have hbq_bd : (pEO G p q A).card + A31.card + A33.card + 1 ≤ k := by
    have hsub : insert p (pEO G p q A ∪ A31 ∪ A33) ⊆ evenOther G bq := by
      intro u hu; simp only [A31, mem_insert, mem_union] at hu
      rcases hu with rfl | (heo | (h1 | h5)) | h33
      · exact mem_filter.mpr ⟨mem_univ _, fun h => oc.tc.hpB (h ▸ hbqB), by rw [SimpleGraph.dist_comm, hbq21.1]; exact even_two⟩
      · have huA := (mem_filter.mp heo).1
        have hpe := (mem_filter.mp heo).2.1; have hqo := (mem_filter.mp heo).2.2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2]
        by_cases hle : 2 + G.dist p u ≤ 1 + G.dist q u
        · rw [min_eq_left hle]; obtain ⟨m, hm⟩ := hpe; exact ⟨m + 1, by omega⟩
        · rw [min_eq_right (by omega)]; obtain ⟨m, hm⟩ := hqo; exact ⟨m + 1, by omega⟩
      · have huA := (mem_filter.mp h1).1; have h31 := (mem_filter.mp h1).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, h31.1, h31.2]; decide
      · have huA := (mem_filter.mp h5).1; have h53 := (mem_filter.mp h5).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, h53.1, h53.2]; decide
      · have huA := (mem_filter.mp h33).1; have h3 := (mem_filter.mp h33).2
        refine mem_filter.mpr ⟨mem_univ _, fun h => Finset.disjoint_left.mp oc.tc.hAB huA (h ▸ hbqB), ?_⟩
        rw [oc.tc.swap.cut_dist hc hbqB huA, hbq21.1, hbq21.2, h3.1, h3.2]; decide
    have hd1 : Disjoint (pEO G p q A) A31 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hpe := (mem_filter.mp h1).2.1
      rcases mem_union.mp h2 with h | h <;> (have := (mem_filter.mp h).2.1; obtain ⟨m, hm⟩ := hpe; omega)
    have hd2 : Disjoint (pEO G p q A ∪ A31) A33 := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro u h1 h2
        have hpe := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; obtain ⟨m, hm⟩ := hpe; omega
      · rw [Finset.disjoint_left]; intro u h1 h2
        have h3 := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hp_not : p ∉ pEO G p q A ∪ A31 ∪ A33 := by
      intro h; simp only [A31, mem_union] at h
      rcases h with (h1 | (h2 | h2)) | h3
      · exact oc.tc.hpA (mem_filter.mp h1).1
      · exact oc.tc.hpA (mem_filter.mp h2).1
      · exact oc.tc.hpA (mem_filter.mp h2).1
      · exact oc.tc.hpA (mem_filter.mp h3).1
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hp_not, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h1
    have := card_evenOther_le hb bq; omega
  have hA13_card : A13.card = A1.card + L5p.card := card_union_of_disjoint hd_A1_L5p
  have hA31_card : A31.card = A2.card + L5q.card := card_union_of_disjoint hd_A2_L5q
  have hAcard := card_parity_partition (G := G) p q A
  have hBcard := card_parity_partition (G := G) p q B
  rw [hB0, card_empty, add_zero] at hBcard
  have hVcard := oc.tc.card_sum
  let aee := (pEE G p q A).card
  let bee := (pEE G p q B).card
  let aeo := (pEO G p q A).card
  let aoe := (pOE G p q A).card
  let beo := (pEO G p q B).card
  let boe := (pOE G p q B).card
  let sp := k - (aee + aeo + bee + beo)
  let sq := k - (aee + aoe + bee + boe)
  let s1 := k - (aoe + A13.card + A33.card + 1)
  let s2 := k - (aeo + A31.card + A33.card + 1)
  have hST : sp + sq + s1 + s2 + (aee + bee + aeo + aoe + A33.card) ≤ 5 := by omega
  -- Low-degree properties of L5p, L5q, A33!
  have hL5p_low (u : V) (hu : u ∈ L5p) : G.degree u < k :=
    d3_l5_low_deg hc hb oc.tc bq hbqB hbq21 (mem_filter.mp hu).1 (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
  have hL5q_low (v : V) (hv : v ∈ L5q) : G.degree v < k :=
    d3_l5_low_deg hc hb oc.tc.flipPQ bp hbpB ⟨hbp12.2, hbp12.1⟩ (mem_filter.mp hv).1 (mem_filter.mp hv).2.2 (mem_filter.mp hv).2.1
  have hA33_low (w : V) (hw : w ∈ A33) : G.degree w < k := by
    have hwA := (mem_filter.mp hw).1; have hw3 := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ pEE G p q A ∪ pEO G p q A ∪ pOE G p q A ∪ A33.erase w ∪ L5p ∪ L5q := by
      intro z hz
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno w hwA z hB hwz)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p z)
      · by_cases hqe : Even (G.dist q z)
        · left; left; left; left; left; exact mem_filter.mpr ⟨hzA, hpe, hqe⟩
        · left; left; left; left; right; exact mem_filter.mpr ⟨hzA, hpe, Nat.not_even_iff_odd.mp hqe⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q z)
        · left; left; left; right; exact mem_filter.mpr ⟨hzA, hpo, hqe⟩
        · have hmem : z ∈ pOO G p q A := mem_filter.mpr ⟨hzA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem
          simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · exfalso; have := (mem_filter.mp h1).2.1; omega
          · left; right; exact h5p
          · exfalso; have := (mem_filter.mp h2).2.2; omega
          · right; exact h5q
          · left; left; right; exact mem_erase.mpr ⟨hwz.ne.symm, h33'⟩
    have h1 := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    have h2 : (pEE G p q A ∪ pEO G p q A ∪ pOE G p q A ∪ A33.erase w ∪ L5p ∪ L5q).card ≤
        aee + aeo + aoe + (A33.erase w).card + L5p.card + L5q.card := by
      calc _ ≤ (pEE G p q A ∪ pEO G p q A ∪ pOE G p q A ∪ A33.erase w ∪ L5p).card + L5q.card := card_union_le _ _
        _ ≤ (pEE G p q A ∪ pEO G p q A ∪ pOE G p q A ∪ A33.erase w).card + L5p.card + L5q.card :=
            Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (pEE G p q A ∪ pEO G p q A ∪ pOE G p q A).card + (A33.erase w).card + L5p.card + L5q.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (pEE G p q A ∪ pEO G p q A).card + aoe + (A33.erase w).card + L5p.card + L5q.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ aee + aeo + aoe + (A33.erase w).card + L5p.card + L5q.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
    have hL5_le1 : L5p.card + L5q.card ≤ 1 := by
      have hd : Disjoint L5p L5q := by
        rw [Finset.disjoint_left]; intro z h1' h2'; have := (mem_filter.mp h1').2.1; have := (mem_filter.mp h2').2.1; omega
      rw [← card_union_of_disjoint hd]
      refine (card_le_card ?_).trans (card_low_univ_le_one (G := G))
      intro z hz; rcases mem_union.mp hz with h | h
      · exact mem_filter.mpr ⟨mem_univ _, hL5p_low z h⟩
      · exact mem_filter.mpr ⟨mem_univ _, hL5q_low z h⟩
    have herase : (A33.erase w).card + 1 = A33.card := card_erase_add_one hw
    omega
  -- Hence A33.card + L5p.card + L5q.card <= 1!
  have hd_A33_L5p : Disjoint A33 L5p := by
    rw [Finset.disjoint_left]; intro z h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hd_A33L5p_L5q : Disjoint (A33 ∪ L5p) L5q := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro z h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    · rw [Finset.disjoint_left]; intro z h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hspec_le1 : A33.card + L5p.card + L5q.card ≤ 1 := by
    have hsub : A33 ∪ L5p ∪ L5q ⊆ univ.filter (fun v => G.degree v < k) := by
      intro z hz; simp only [mem_union] at hz
      rcases hz with (h | h) | h
      · exact mem_filter.mpr ⟨mem_univ _, hA33_low z h⟩
      · exact mem_filter.mpr ⟨mem_univ _, hL5p_low z h⟩
      · exact mem_filter.mpr ⟨mem_univ _, hL5q_low z h⟩
    have h1 := (card_le_card hsub).trans (card_low_univ_le_one (G := G))
    rw [card_union_of_disjoint hd_A33L5p_L5q, card_union_of_disjoint hd_A33_L5p] at h1
    exact h1
  -- A(1,2) = empty and A(2,1) = empty!
  have hno12 (w : V) (hwA : w ∈ A) : ¬(G.dist p w = 1 ∧ G.dist q w = 2) := by
    rintro ⟨h1, h2⟩
    have hsum' : 2 * k + 1 ≤
        (A.filter (fun u => G.dist p u = 1 ∧ G.dist q u = 3)).card +
        (A.filter (fun v => G.dist p v = 3 ∧ G.dist q v = 1)).card +
        (pOE G p q B).card + (pEO G p q B).card + 2 := by
      change 2 * k + 1 ≤ A1.card + A2.card + (pOE G p q B).card + (pEO G p q B).card + 2
      omega
    exact d3_no_A12 hc hb hk oc hpq3 hsum' w hwA h1 h2
  have hno21 (w : V) (hwA : w ∈ A) : ¬(G.dist p w = 2 ∧ G.dist q w = 1) := by
    rintro ⟨h1, h2⟩
    have hsum' : 2 * k + 1 ≤
        (A.filter (fun u => G.dist q u = 1 ∧ G.dist p u = 3)).card +
        (A.filter (fun v => G.dist q v = 3 ∧ G.dist p v = 1)).card +
        (pOE G q p B).card + (pEO G q p B).card + 2 := by
      have e1 : A.filter (fun u => G.dist q u = 1 ∧ G.dist p u = 3) = A2 := by
        ext u; simp only [A2, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have e2 : A.filter (fun v => G.dist q v = 3 ∧ G.dist p v = 1) = A1 := by
        ext u; simp only [A1, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have e3 : pOE G q p B = pEO G p q B := by
        ext u; simp only [pOE, pEO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have e4 : pEO G q p B = pOE G p q B := by
        ext u; simp only [pOE, pEO, mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      rw [e1, e2, e3, e4]; omega
    exact d3_no_A12 hc hb hk oc.flipPQ (by rw [SimpleGraph.dist_comm]; exact hpq3) hsum' w hwA h2 h1
  -- Define D = A(2,2) and its connectivity with A1 and A2
  let D := A.filter (fun d => G.dist p d = 2 ∧ G.dist q d = 2)
  have hD_sub_Aee : D ⊆ pEE G p q A := fun d hd =>
    mem_filter.mpr ⟨(mem_filter.mp hd).1, by rw [(mem_filter.mp hd).2.1]; exact even_two, by rw [(mem_filter.mp hd).2.2]; exact even_two⟩
  have hA1_has_D (u : V) (hu : u ∈ A1) : ∃ d ∈ D, G.Adj u d := by
    have huA := (mem_filter.mp hu).1; have h13 := (mem_filter.mp hu).2
    obtain ⟨d, hdq, hdu⟩ := exists_pred hc (x := q) (z := u) (j := 2) h13.2
    have hdA : d ∈ A := by
      rcases oc.tc.hcover d with hA | hB | rfl | rfl
      · exact hA
      · exact False.elim (oc.tc.hno u huA d hB hdu.symm)
      · rw [SimpleGraph.dist_comm] at hdq; omega
      · rw [SimpleGraph.dist_self] at hdq; omega
    have hdp : G.dist p d = 2 := by
      have h1 := hdu.diff_dist_adj (u := p)
      have hpos := (oc.tc.dist_pos_A hc hdA).1
      by_contra hne
      have : G.dist p d = 1 := by omega
      exact hno12 d hdA ⟨this, hdq⟩
    exact ⟨d, mem_filter.mpr ⟨hdA, hdp, hdq⟩, hdu.symm⟩
  have hA2_has_D (v : V) (hv : v ∈ A2) : ∃ d ∈ D, G.Adj v d := by
    have hvA := (mem_filter.mp hv).1; have h31 := (mem_filter.mp hv).2
    obtain ⟨d, hdp, hdv⟩ := exists_pred hc (x := p) (z := v) (j := 2) h31.1
    have hdA : d ∈ A := by
      rcases oc.tc.hcover d with hA | hB | rfl | rfl
      · exact hA
      · exact False.elim (oc.tc.hno v hvA d hB hdv.symm)
      · rw [SimpleGraph.dist_self] at hdp; omega
      · omega
    have hdq : G.dist q d = 2 := by
      have h1 := hdv.diff_dist_adj (u := q)
      have hpos := (oc.tc.dist_pos_A hc hdA).2
      by_contra hne
      have : G.dist q d = 1 := by omega
      exact hno21 d hdA ⟨hdp, this⟩
    exact ⟨d, mem_filter.mpr ⟨hdA, hdp, hdq⟩, hdv.symm⟩
  have hD_has_A1 (d : V) (hd : d ∈ D) : ∃ u ∈ A1, G.Adj d u := by
    have hdA := (mem_filter.mp hd).1; have h22 := (mem_filter.mp hd).2
    obtain ⟨u, hpu, hud⟩ := exists_pred hc (x := p) (z := d) (j := 1) h22.1
    have huA : u ∈ A := by
      rcases oc.tc.hcover u with hA | hB | rfl | rfl
      · exact hA
      · exact False.elim (oc.tc.hno d hdA u hB hud.symm)
      · rw [SimpleGraph.dist_self] at hpu; omega
      · omega
    have hqu : G.dist q u = 3 := by
      have h1 := hud.diff_dist_adj (u := q)
      have htri := hc.dist_triangle (u := p) (v := u) (w := q)
      rw [SimpleGraph.dist_comm (u := u) (v := q)] at htri
      by_contra hne
      have : G.dist q u = 2 := by omega
      exact hno12 u huA ⟨hpu, this⟩
    exact ⟨u, mem_filter.mpr ⟨huA, hpu, hqu⟩, hud.symm⟩
  have hD_has_A2 (d : V) (hd : d ∈ D) : ∃ v ∈ A2, G.Adj d v := by
    have hdA := (mem_filter.mp hd).1; have h22 := (mem_filter.mp hd).2
    obtain ⟨v, hqv, hvd⟩ := exists_pred hc (x := q) (z := d) (j := 1) h22.2
    have hvA : v ∈ A := by
      rcases oc.tc.hcover v with hA | hB | rfl | rfl
      · exact hA
      · exact False.elim (oc.tc.hno d hdA v hB hvd.symm)
      · rw [SimpleGraph.dist_comm] at hqv; omega
      · rw [SimpleGraph.dist_self] at hqv; omega
    have hpv : G.dist p v = 3 := by
      have h1 := hvd.diff_dist_adj (u := p)
      have htri := hc.dist_triangle (u := p) (v := v) (w := q)
      rw [SimpleGraph.dist_comm (u := v) (v := q)] at htri
      by_contra hne
      have : G.dist p v = 2 := by omega
      exact hno21 v hvA ⟨this, hqv⟩
    exact ⟨v, mem_filter.mpr ⟨hvA, hpv, hqv⟩, hvd.symm⟩
  have hD_ne : D.Nonempty := by
    by_cases h1 : A1.Nonempty
    · obtain ⟨u, hu⟩ := h1; obtain ⟨d, hd, _⟩ := hA1_has_D u hu; exact ⟨d, hd⟩
    · have h2 : A2.Nonempty := card_pos.mp (by
        have h10 : A1.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
        omega)
      obtain ⟨v, hv⟩ := h2; obtain ⟨d, hd, _⟩ := hA2_has_D v hv; exact ⟨d, hd⟩
  have hm_pos : 1 ≤ D.card := card_pos.mpr hD_ne
  have hm_le_aee : D.card ≤ aee := card_le_card hD_sub_Aee
  have hA1_pos : 1 ≤ A1.card := by
    obtain ⟨d, hd⟩ := hD_ne; obtain ⟨u, hu, _⟩ := hD_has_A1 d hd; exact card_pos.mpr ⟨u, hu⟩
  have hA2_pos : 1 ≤ A2.card := by
    obtain ⟨d, hd⟩ := hD_ne; obtain ⟨v, hv, _⟩ := hD_has_A2 d hd; exact card_pos.mpr ⟨v, hv⟩
  -- Split A_oe into A14 and Aoe3, A_eo into A41 and Aeo3, A_ee \ D into Aee_p, Aee_q, Aee_44
  let A14 := (pOE G p q A).filter (fun w => G.dist p w = 1)
  let Aoe3 := pOE G p q A \ A14
  let A41 := (pEO G p q A).filter (fun w => G.dist q w = 1)
  let Aeo3 := pEO G p q A \ A41
  let Aee_rem := pEE G p q A \ D
  let Aee_p := Aee_rem.filter (fun w => G.dist p w = 2)
  let Aee_q := Aee_rem.filter (fun w => G.dist p w ≠ 2 ∧ G.dist q w = 2)
  let Aee_44 := Aee_rem.filter (fun w => G.dist p w ≠ 2 ∧ G.dist q w ≠ 2)
  have hA14_type (w : V) (hw : w ∈ A14) : G.dist p w = 1 ∧ G.dist q w = 4 := by
    have h1 := (mem_filter.mp hw).2
    have hwA := (mem_filter.mp (mem_filter.mp hw).1).1
    have hqe := (mem_filter.mp (mem_filter.mp hw).1).2.2
    have habs := hf_abs w; have hpos := (oc.tc.dist_pos_A hc hwA).2
    have hne2 : G.dist q w ≠ 2 := fun h2 => hno12 w hwA ⟨h1, h2⟩
    unfold fval at habs; obtain ⟨m, hm⟩ := hqe; exact ⟨h1, by omega⟩
  have hA41_type (w : V) (hw : w ∈ A41) : G.dist p w = 4 ∧ G.dist q w = 1 := by
    have h1 := (mem_filter.mp hw).2
    have hwA := (mem_filter.mp (mem_filter.mp hw).1).1
    have hpe := (mem_filter.mp (mem_filter.mp hw).1).2.1
    have habs := hf_abs w; have hpos := (oc.tc.dist_pos_A hc hwA).1
    have hne2 : G.dist p w ≠ 2 := fun h2 => hno21 w hwA ⟨h2, h1⟩
    unfold fval at habs; obtain ⟨m, hm⟩ := hpe; exact ⟨by omega, h1⟩
  have hAoe3_ge3 (w : V) (hw : w ∈ Aoe3) : 3 ≤ G.dist p w := by
    have hs := mem_sdiff.mp hw
    have hpo := (mem_filter.mp hs.1).2.1
    have hne1 : G.dist p w ≠ 1 := fun h1 => hs.2 (mem_filter.mpr ⟨hs.1, h1⟩)
    obtain ⟨m, hm⟩ := hpo; omega
  have hAeo3_ge3 (w : V) (hw : w ∈ Aeo3) : 3 ≤ G.dist q w := by
    have hs := mem_sdiff.mp hw
    have hqo := (mem_filter.mp hs.1).2.2
    have hne1 : G.dist q w ≠ 1 := fun h1 => hs.2 (mem_filter.mpr ⟨hs.1, h1⟩)
    obtain ⟨m, hm⟩ := hqo; omega
  have hAee_rem_split : Aee_rem.card = Aee_p.card + Aee_q.card + Aee_44.card := by
    have heq : Aee_rem = Aee_p ∪ Aee_q ∪ Aee_44 := by
      ext w; simp only [Aee_p, Aee_q, Aee_44, mem_union, mem_filter]
      by_cases hp2 : G.dist p w = 2 <;> by_cases hq2 : G.dist q w = 2 <;> simp [hp2, hq2]
    have hd1 : Disjoint Aee_p Aee_q := by
      rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
    have hd2 : Disjoint (Aee_p ∪ Aee_q) Aee_44 := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
      · rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hAee_rem_card : Aee_rem.card = aee - D.card := card_sdiff_of_subset hD_sub_Aee
  have hAoe3_card : Aoe3.card = aoe - A14.card := card_sdiff_of_subset (filter_subset _ _)
  have hAeo3_card : Aeo3.card = aeo - A41.card := card_sdiff_of_subset (filter_subset _ _)
  have hA14_le : A14.card ≤ aoe := card_le_card (filter_subset _ _)
  have hA41_le : A41.card ≤ aeo := card_le_card (filter_subset _ _)
  -- Sets A(2,3) and A(3,2) inside Aeo3 and Aoe3
  let A23 := Aeo3.filter (fun w => G.dist p w = 2 ∧ G.dist q w = 3)
  let A32 := Aoe3.filter (fun w => G.dist p w = 3 ∧ G.dist q w = 2)
  -- For every d in D, partition neighbors of d!
  let Xset (d : V) : Finset V := G.neighborFinset d ∩ (A1 ∪ A23 ∪ A33)
  let Yset (d : V) : Finset V := G.neighborFinset d ∩ (A2 ∪ A32 ∪ A33)
  have hXset_sub_Ez (d z : V) (hd : d ∈ D) (hz : z ∈ A2) (hdz : G.Adj d z) : Xset d ⊆ evenOther G z := by
    intro w hw
    have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp (mem_inter.mp hw).1
    have hw3 : G.dist q w = 3 := by
      have hm := (mem_inter.mp hw).2; simp only [mem_union] at hm
      rcases hm with (h1 | h2) | h3
      · exact (mem_filter.mp h1).2.2
      · exact (mem_filter.mp h2).2.2
      · exact (mem_filter.mp h3).2.2
    have hqz := (mem_filter.mp hz).2.2
    have hne : z ≠ w := fun h => by subst h; omega
    have hna : ¬G.Adj z w := fun ha => by have := ha.diff_dist_adj (u := q); omega
    exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdz.symm hdw hne hna]; exact even_two⟩
  have hYset_sub_Eu (d u : V) (hd : d ∈ D) (hu : u ∈ A1) (hdu : G.Adj d u) : Yset d ⊆ evenOther G u := by
    intro w hw
    have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp (mem_inter.mp hw).1
    have hw3 : G.dist p w = 3 := by
      have hm := (mem_inter.mp hw).2; simp only [mem_union] at hm
      rcases hm with (h1 | h2) | h3
      · exact (mem_filter.mp h1).2.1
      · exact (mem_filter.mp h2).2.1
      · exact (mem_filter.mp h3).2.1
    have hpu := (mem_filter.mp hu).2.1
    have hne : u ≠ w := fun h => by subst h; omega
    have hna : ¬G.Adj u w := fun ha => by have := ha.diff_dist_adj (u := p); omega
    exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdu.symm hdw hne hna]; exact even_two⟩
  -- Cap on Xset d and Yset d
  let capX := d3Cap D.card beo A1.card k
  let capY := d3Cap D.card boe A2.card k
  have hX_le_capX (d : V) (hd : d ∈ D) : (Xset d).card ≤ capX := by
    obtain ⟨z, hz, hdz⟩ := hD_has_A2 d hd
    have hBeo_sub := d3_Beo_sub_evenOther_A2 hc oc hyp1 hyq1 (mem_filter.mp hz).1 (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
    have hX_sub := hXset_sub_Ez d z hd hz hdz
    have hdis : Disjoint (pEO G p q B) (Xset d) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA : x ∈ A := by
        have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
        rcases hm with (h1 | h2) | h3
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1
        · exact (mem_filter.mp h3).1
      exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
    have hbase : beo + (Xset d).card ≤ k := by
      have h1 := card_le_card (union_subset hBeo_sub hX_sub)
      rw [card_union_of_disjoint hdis] at h1
      have := card_evenOther_le hb z; omega
    dsimp only [capX, d3Cap]; split_ifs with hcond
    · by_contra! hgt
      have hdis_card : (pEO G p q B ∪ Xset d).card = beo + (Xset d).card :=
        card_union_of_disjoint hdis
      have h1 := card_le_card (union_subset hBeo_sub hX_sub)
      have hez := card_evenOther_le hb z
      have heq_full : (pEO G p q B ∪ Xset d).card = (evenOther G z).card := by
        dsimp only [beo] at hgt hdis_card; omega
      have hEz_eq : evenOther G z = pEO G p q B ∪ Xset d :=
        (eq_of_subset_of_card_le (union_subset hBeo_sub hX_sub) (by omega)).symm
      -- Every z' in A2 \ {z} is adjacent to z!
      have hz_all_A2 (z' : V) (hz' : z' ∈ A2) (hne : z' ≠ z) : G.Adj z z' := by
        by_contra hna
        have hmem : z' ∈ evenOther G z := mem_filter.mpr ⟨mem_univ _, hne,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp (mem_filter.mp hz).2.2).symm
            (dist_eq_one_iff_adj.mp (mem_filter.mp hz').2.2) hne.symm hna]; exact even_two⟩
        rw [hEz_eq] at hmem
        rcases mem_union.mp hmem with hB | hX
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp hz').1 (mem_filter.mp hB).1
        · have hm := (mem_inter.mp hX).2; simp only [mem_union] at hm
          have hqz' := (mem_filter.mp hz').2.2
          rcases hm with (h1 | h2) | h3
          · have := (mem_filter.mp h1).2.2; omega
          · have := (mem_filter.mp h2).2.2; omega
          · have := (mem_filter.mp h3).2.2; omega
      -- Every d' in D is adjacent to z!
      have hz_all_D (d' : V) (hd' : d' ∈ D) : G.Adj z d' := by
        by_contra hna
        obtain ⟨z', hz', hd'z'⟩ := hD_has_A2 d' hd'
        have hne : z' ≠ z := fun h => by subst h; exact hna hd'z'.symm
        have hzz' := hz_all_A2 z' hz' hne
        have hne_d' : z ≠ d' := fun h => by subst h; have := (mem_filter.mp hz).2.1; have := (mem_filter.mp hd').2.1; omega
        have hmem : d' ∈ evenOther G z := mem_filter.mpr ⟨mem_univ _, hne_d'.symm,
          by rw [dist_two_of_common hc hzz' hd'z'.symm hne_d' hna]; exact even_two⟩
        rw [hEz_eq] at hmem
        rcases mem_union.mp hmem with hB | hX
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp hd').1 (mem_filter.mp hB).1
        · have hm := (mem_inter.mp hX).2; simp only [mem_union] at hm
          have hqd' := (mem_filter.mp hd').2.2
          rcases hm with (h1 | h2) | h3
          · have := (mem_filter.mp h1).2.2; omega
          · have := (mem_filter.mp h2).2.2; omega
          · have := (mem_filter.mp h3).2.2; omega
      -- Hence ALL of A1 is in evenOther G z!
      have hA1_sub : A1 ⊆ evenOther G z := by
        intro u hu
        obtain ⟨d', hd', hud'⟩ := hA1_has_D u hu
        have hzd' := hz_all_D d' hd'
        have hne : z ≠ u := fun h => by subst h; have := (mem_filter.mp hu).2.1; have := (mem_filter.mp hz).2.1; omega
        have hna : ¬G.Adj z u := fun ha => by have := ha.diff_dist_adj (u := p); have := (mem_filter.mp hu).2.1; have := (mem_filter.mp hz).2.1; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hzd' hud'.symm hne hna]; exact even_two⟩
      have hdisA1 : Disjoint (pEO G p q B) A1 := Disjoint.mono (filter_subset _ _) (filter_subset _ _) oc.tc.hAB.symm
      have h2 := card_le_card (union_subset hBeo_sub hA1_sub)
      rw [card_union_of_disjoint hdisA1] at h2
      have := card_evenOther_le hb z; omega
    · omega
  have hY_le_capY (d : V) (hd : d ∈ D) : (Yset d).card ≤ capY := by
    obtain ⟨u, hu, hdu⟩ := hD_has_A1 d hd
    have hBoe_sub := d3_Boe_sub_evenOther_A1 hc oc hyp1 hyq1 (mem_filter.mp hu).1 (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
    have hY_sub := hYset_sub_Eu d u hd hu hdu
    have hdis : Disjoint (pOE G p q B) (Yset d) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxA : x ∈ A := by
        have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
        rcases hm with (h1 | h2) | h3
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1
        · exact (mem_filter.mp h3).1
      exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
    have hbase : boe + (Yset d).card ≤ k := by
      have h1 := card_le_card (union_subset hBoe_sub hY_sub)
      rw [card_union_of_disjoint hdis] at h1
      have := card_evenOther_le hb u; omega
    dsimp only [capY, d3Cap]; split_ifs with hcond
    · by_contra! hgt
      have hdis_card : (pOE G p q B ∪ Yset d).card = boe + (Yset d).card :=
        card_union_of_disjoint hdis
      have h1 := card_le_card (union_subset hBoe_sub hY_sub)
      have heu := card_evenOther_le hb u
      have hEu_eq : evenOther G u = pOE G p q B ∪ Yset d :=
        (eq_of_subset_of_card_le (union_subset hBoe_sub hY_sub) (by dsimp only [boe] at hgt hdis_card; omega)).symm
      have hu_all_A1 (u' : V) (hu' : u' ∈ A1) (hne : u' ≠ u) : G.Adj u u' := by
        by_contra hna
        have hmem : u' ∈ evenOther G u := mem_filter.mpr ⟨mem_univ _, hne,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp (mem_filter.mp hu).2.1).symm
            (dist_eq_one_iff_adj.mp (mem_filter.mp hu').2.1) hne.symm hna]; exact even_two⟩
        rw [hEu_eq] at hmem
        rcases mem_union.mp hmem with hB | hY
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp hu').1 (mem_filter.mp hB).1
        · have hm := (mem_inter.mp hY).2; simp only [mem_union] at hm
          have hpu' := (mem_filter.mp hu').2.1
          rcases hm with (h1 | h2) | h3
          · have := (mem_filter.mp h1).2.1; omega
          · have := (mem_filter.mp h2).2.1; omega
          · have := (mem_filter.mp h3).2.1; omega
      have hu_all_D (d' : V) (hd' : d' ∈ D) : G.Adj u d' := by
        by_contra hna
        obtain ⟨u', hu', hd'u'⟩ := hD_has_A1 d' hd'
        have hne : u' ≠ u := fun h => by subst h; exact hna hd'u'.symm
        have huu' := hu_all_A1 u' hu' hne
        have hne_d' : u ≠ d' := fun h => by subst h; have := (mem_filter.mp hu).2.1; have := (mem_filter.mp hd').2.1; omega
        have hmem : d' ∈ evenOther G u := mem_filter.mpr ⟨mem_univ _, hne_d'.symm,
          by rw [dist_two_of_common hc huu' hd'u'.symm hne_d' hna]; exact even_two⟩
        rw [hEu_eq] at hmem
        rcases mem_union.mp hmem with hB | hY
        · exact Finset.disjoint_left.mp oc.tc.hAB (mem_filter.mp hd').1 (mem_filter.mp hB).1
        · have hm := (mem_inter.mp hY).2; simp only [mem_union] at hm
          have hpd' := (mem_filter.mp hd').2.1
          rcases hm with (h1 | h2) | h3
          · have := (mem_filter.mp h1).2.1; omega
          · have := (mem_filter.mp h2).2.1; omega
          · have := (mem_filter.mp h3).2.1; omega
      have hA2_sub : A2 ⊆ evenOther G u := by
        intro v hv
        obtain ⟨d', hd', hvd'⟩ := hA2_has_D v hv
        have hud' := hu_all_D d' hd'
        have hne : u ≠ v := fun h => by subst h; have := (mem_filter.mp hu).2.1; have := (mem_filter.mp hv).2.1; omega
        have hna : ¬G.Adj u v := fun ha => by have := ha.diff_dist_adj (u := p); have := (mem_filter.mp hu).2.1; have := (mem_filter.mp hv).2.1; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hud' hvd'.symm hne hna]; exact even_two⟩
      have hdisA2 : Disjoint (pOE G p q B) A2 := Disjoint.mono (filter_subset _ _) (filter_subset _ _) oc.tc.hAB.symm
      have h2 := card_le_card (union_subset hBoe_sub hA2_sub)
      rw [card_union_of_disjoint hdisA2] at h2
      have := card_evenOther_le hb u; omega
    · omega
  -- Exact triple {u1, d1, z1} inequality for ANY d1 in D, u1 in N(d1) cap A1, z1 in N(d1) cap A2!
  have htriple_bd (d1 u1 z1 : V) (hd1 : d1 ∈ D) (hu1 : u1 ∈ A1) (hz1 : z1 ∈ A2)
      (hdu1 : G.Adj d1 u1) (hdz1 : G.Adj d1 z1) :
      let C1 := G.neighborFinset u1 ∩ (A1 \ G.neighborFinset d1)
      let R1 := (A1 \ G.neighborFinset d1) \ G.neighborFinset u1
      let C2 := G.neighborFinset z1 ∩ (A2 \ G.neighborFinset d1)
      let R2 := (A2 \ G.neighborFinset d1) \ G.neighborFinset z1
      let A14_u := A14 \ G.neighborFinset u1
      let A14_d := A14 ∩ G.neighborFinset u1
      let A41_z := A41 \ G.neighborFinset z1
      let A41_d := A41 ∩ G.neighborFinset z1
      boe + (Yset d1).card + A14_u.card + R1.card ≤ k ∧
      beo + (Xset d1).card + A41_z.card + R2.card ≤ k ∧
      bee + 2 + A14_d.card + A41_d.card + C1.card + C2.card ≤ k := by
    intro C1 R1 C2 R2 A14_u A14_d A41_z A41_d
    have hd1A := (mem_filter.mp hd1).1; have hd122 := (mem_filter.mp hd1).2
    have hu1A := (mem_filter.mp hu1).1; have hu113 := (mem_filter.mp hu1).2
    have hz1A := (mem_filter.mp hz1).1; have hz131 := (mem_filter.mp hz1).2
    refine ⟨?_, ?_, ?_⟩
    · -- E'(u1) contains B_oe, Yset d1, A14_u, R1 (all pairwise disjoint!)
      have h1 : pOE G p q B ⊆ evenOther G u1 := d3_Boe_sub_evenOther_A1 hc oc hyp1 hyq1 hu1A hu113.1 hu113.2
      have h2 : Yset d1 ⊆ evenOther G u1 := hYset_sub_Eu d1 u1 hd1 hu1 hdu1
      have h3 : A14_u ⊆ evenOther G u1 := by
        intro w hw
        have hw14 := (mem_sdiff.mp hw).1; have hna : ¬G.Adj u1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset u1 w).mpr ha)
        have h14t := hA14_type w hw14
        have hne : u1 ≠ w := fun h => by subst h; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hu113.1).symm (dist_eq_one_iff_adj.mp h14t.1) hne hna]; exact even_two⟩
      have h4 : R1 ⊆ evenOther G u1 := by
        intro w hw
        have hw1 := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
        have hna : ¬G.Adj u1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset u1 w).mpr ha)
        have hne : u1 ≠ w := fun h => by subst h; exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 ((G.mem_neighborFinset d1 u1).mpr hdu1)
        exact mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hu113.1).symm (dist_eq_one_iff_adj.mp (mem_filter.mp hw1).2.1) hne hna]; exact even_two⟩
      have hd12 : Disjoint (pOE G p q B) (Yset d1) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA : x ∈ A := by
          have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h
          · exact (mem_filter.mp h).1
          · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
          · exact (mem_filter.mp h).1
        exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
      have hd123 : Disjoint (pOE G p q B ∪ Yset d1) A14_u := by
        rw [disjoint_union_left]; constructor
        · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))) oc.tc.hAB.symm
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h14 := hA14_type x (mem_sdiff.mp hx2).1
          have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h <;> (have := (mem_filter.mp h).2.1; omega)
      have hd1234 : Disjoint (pOE G p q B ∪ Yset d1 ∪ A14_u) R1 := by
        rw [disjoint_union_left]; constructor
        · rw [disjoint_union_left]; constructor
          · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))) oc.tc.hAB.symm
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            have h13 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
            have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
            rcases hm with (h | h) | h <;> (have := (mem_filter.mp h).2.1; omega)
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h14 := hA14_type x (mem_sdiff.mp hx1).1
          have h13 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
          omega
      have hc' := card_le_card (union_subset (union_subset (union_subset h1 h2) h3) h4)
      rw [card_union_of_disjoint hd1234, card_union_of_disjoint hd123, card_union_of_disjoint hd12] at hc'
      have := card_evenOther_le hb u1; omega
    · -- E'(z1) contains B_eo, Xset d1, A41_z, R2
      have h1 : pEO G p q B ⊆ evenOther G z1 := d3_Beo_sub_evenOther_A2 hc oc hyp1 hyq1 hz1A hz131.1 hz131.2
      have h2 : Xset d1 ⊆ evenOther G z1 := hXset_sub_Ez d1 z1 hd1 hz1 hdz1
      have h3 : A41_z ⊆ evenOther G z1 := by
        intro w hw
        have hw41 := (mem_sdiff.mp hw).1; have hna : ¬G.Adj z1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z1 w).mpr ha)
        have h41t := hA41_type w hw41
        have hne : z1 ≠ w := fun h => by subst h; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hz131.2).symm (dist_eq_one_iff_adj.mp h41t.2) hne hna]; exact even_two⟩
      have h4 : R2 ⊆ evenOther G z1 := by
        intro w hw
        have hw2 := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
        have hna : ¬G.Adj z1 w := fun ha => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z1 w).mpr ha)
        have hne : z1 ≠ w := fun h => by subst h; exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 ((G.mem_neighborFinset d1 z1).mpr hdz1)
        exact mem_filter.mpr ⟨mem_univ _, hne.symm,
          by rw [dist_two_of_common hc (dist_eq_one_iff_adj.mp hz131.2).symm (dist_eq_one_iff_adj.mp (mem_filter.mp hw2).2.2) hne hna]; exact even_two⟩
      have hd12 : Disjoint (pEO G p q B) (Xset d1) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA : x ∈ A := by
          have hm := (mem_inter.mp hx2).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h
          · exact (mem_filter.mp h).1
          · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
          · exact (mem_filter.mp h).1
        exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hx1).1
      have hd123 : Disjoint (pEO G p q B ∪ Xset d1) A41_z := by
        rw [disjoint_union_left]; constructor
        · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))) oc.tc.hAB.symm
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h41 := hA41_type x (mem_sdiff.mp hx2).1
          have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
          rcases hm with (h | h) | h <;> (have := (mem_filter.mp h).2.2; omega)
      have hd1234 : Disjoint (pEO G p q B ∪ Xset d1 ∪ A41_z) R2 := by
        rw [disjoint_union_left]; constructor
        · rw [disjoint_union_left]; constructor
          · exact Disjoint.mono (filter_subset _ _) (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))) oc.tc.hAB.symm
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            have h31 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
            have hm := (mem_inter.mp hx1).2; simp only [mem_union] at hm
            rcases hm with (h | h) | h <;> (have := (mem_filter.mp h).2.2; omega)
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          have h41 := hA41_type x (mem_sdiff.mp hx1).1
          have h31 := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hx2).1).1).2
          omega
      have hc' := card_le_card (union_subset (union_subset (union_subset h1 h2) h3) h4)
      rw [card_union_of_disjoint hd1234, card_union_of_disjoint hd123, card_union_of_disjoint hd12] at hc'
      have := card_evenOther_le hb z1; omega
    · -- E'(d1) contains {p, q} U B_ee, A14_d, A41_d, C1, C2
      have h1 : insert p (insert q (pEE G p q B)) ⊆ evenOther G d1 :=
        d3_Bee_pq_sub_evenOther_D hc oc.tc hd1A hd122.1 hd122.2
      have h2 : A14_d ⊆ evenOther G d1 := by
        intro w hw
        have hw14 := (mem_inter.mp hw).1; have huw : G.Adj u1 w := (G.mem_neighborFinset u1 w).mp (mem_inter.mp hw).2
        have h14t := hA14_type w hw14
        have hne : d1 ≠ w := fun h => by subst h; omega
        have hna : ¬G.Adj d1 w := fun ha => by have := ha.diff_dist_adj (u := q); omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdu1 huw hne hna]; exact even_two⟩
      have h3 : A41_d ⊆ evenOther G d1 := by
        intro w hw
        have hw41 := (mem_inter.mp hw).1; have hzw : G.Adj z1 w := (G.mem_neighborFinset z1 w).mp (mem_inter.mp hw).2
        have h41t := hA41_type w hw41
        have hne : d1 ≠ w := fun h => by subst h; omega
        have hna : ¬G.Adj d1 w := fun ha => by have := ha.diff_dist_adj (u := p); omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdz1 hzw hne hna]; exact even_two⟩
      have h4 : C1 ⊆ evenOther G d1 := by
        intro w hw
        have huw : G.Adj u1 w := (G.mem_neighborFinset u1 w).mp (mem_inter.mp hw).1
        have hw1 := (mem_sdiff.mp (mem_inter.mp hw).2).1
        have hna : ¬G.Adj d1 w := fun ha => (mem_sdiff.mp (mem_inter.mp hw).2).2 ((G.mem_neighborFinset d1 w).mpr ha)
        have hne : d1 ≠ w := fun h => by subst h; have := (mem_filter.mp hw1).2.1; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdu1 huw hne hna]; exact even_two⟩
      have h5 : C2 ⊆ evenOther G d1 := by
        intro w hw
        have hzw : G.Adj z1 w := (G.mem_neighborFinset z1 w).mp (mem_inter.mp hw).1
        have hw2 := (mem_sdiff.mp (mem_inter.mp hw).2).1
        have hna : ¬G.Adj d1 w := fun ha => (mem_sdiff.mp (mem_inter.mp hw).2).2 ((G.mem_neighborFinset d1 w).mpr ha)
        have hne : d1 ≠ w := fun h => by subst h; have := (mem_filter.mp hw2).2.1; omega
        exact mem_filter.mpr ⟨mem_univ _, hne.symm, by rw [dist_two_of_common hc hdz1 hzw hne hna]; exact even_two⟩
      have hdis_B (S : Finset V) (hSA : S ⊆ A) : Disjoint (insert p (insert q (pEE G p q B))) S := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxA := hSA hx2
        simp only [mem_insert] at hx1
        rcases hx1 with rfl | rfl | hB
        · exact oc.tc.hpA hxA
        · exact oc.tc.hqA hxA
        · exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp hB).1
      have hA14_A : A14_d ⊆ A := inter_subset_left.trans ((filter_subset _ _).trans (filter_subset _ _))
      have hA41_A : A41_d ⊆ A := inter_subset_left.trans ((filter_subset _ _).trans (filter_subset _ _))
      have hC1_A : C1 ⊆ A := inter_subset_right.trans (sdiff_subset.trans (filter_subset _ _))
      have hC2_A : C2 ⊆ A := inter_subset_right.trans (sdiff_subset.trans (filter_subset _ _))
      have hd_14_41 : Disjoint A14_d A41_d := by
        rw [Finset.disjoint_left]; intro x h1' h2'
        have := hA14_type x (mem_inter.mp h1').1; have := hA41_type x (mem_inter.mp h2').1; omega
      have hd_1441_C1 : Disjoint (A14_d ∪ A41_d) C1 := by
        rw [disjoint_union_left]; constructor
        · rw [Finset.disjoint_left]; intro x h1' h2'
          have := hA14_type x (mem_inter.mp h1').1; have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2').2).1).2; omega
        · rw [Finset.disjoint_left]; intro x h1' h2'
          have := hA41_type x (mem_inter.mp h1').1; have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2').2).1).2; omega
      have hd_1441C1_C2 : Disjoint (A14_d ∪ A41_d ∪ C1) C2 := by
        rw [disjoint_union_left]; constructor
        · rw [disjoint_union_left]; constructor
          · rw [Finset.disjoint_left]; intro x h1' h2'
            have := hA14_type x (mem_inter.mp h1').1; have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2').2).1).2; omega
          · rw [Finset.disjoint_left]; intro x h1' h2'
            have := hA41_type x (mem_inter.mp h1').1; have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2').2).1).2; omega
        · rw [Finset.disjoint_left]; intro x h1' h2'
          have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h1').2).1).2
          have := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2').2).1).2; omega
      have hc' := card_le_card (union_subset h1 (union_subset (union_subset (union_subset h2 h3) h4) h5))
      rw [card_union_of_disjoint (hdis_B _ (union_subset (union_subset (union_subset hA14_A hA41_A) hC1_A) hC2_A)),
          card_union_of_disjoint hd_1441C1_C2, card_union_of_disjoint hd_1441_C1, card_union_of_disjoint hd_14_41,
          card_insert_of_notMem (show p ∉ insert q (pEE G p q B) from fun h => by
            rcases mem_insert.mp h with rfl | h'; exact oc.tc.hpq rfl; exact oc.tc.hpB (mem_filter.mp h').1),
          card_insert_of_notMem (show q ∉ pEE G p q B from fun h => oc.tc.hqB (mem_filter.mp h).1)] at hc'
      have := card_evenOther_le hb d1; omega
  -- Immediate 3-vertex cover -> kills k >= 12 right now!
  have hcover3 : A1.card + A2.card + boe + beo + bee + 2 + A14.card + A41.card ≤ 3 * k := by
    obtain ⟨d1, hd1⟩ := hD_ne
    obtain ⟨u1, hu1, hdu1⟩ := hD_has_A1 d1 hd1
    obtain ⟨z1, hz1, hdz1⟩ := hD_has_A2 d1 hd1
    have htr := htriple_bd d1 u1 z1 hd1 hu1 hz1 hdu1 hdz1
    have hXge : (G.neighborFinset d1 ∩ A1).card ≤ (Xset d1).card :=
      card_le_card (inter_subset_inter Subset.rfl (subset_union_left.trans subset_union_left))
    have hYge : (G.neighborFinset d1 ∩ A2).card ≤ (Yset d1).card :=
      card_le_card (inter_subset_inter Subset.rfl (subset_union_left.trans subset_union_left))
    have hA1_sp : (G.neighborFinset d1 ∩ A1).card + (A1 \ G.neighborFinset d1).card = A1.card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff A1 (G.neighborFinset d1)
    have hA2_sp : (G.neighborFinset d1 ∩ A2).card + (A2 \ G.neighborFinset d1).card = A2.card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff A2 (G.neighborFinset d1)
    have hCR1 : (G.neighborFinset u1 ∩ (A1 \ G.neighborFinset d1)).card +
        ((A1 \ G.neighborFinset d1) \ G.neighborFinset u1).card = (A1 \ G.neighborFinset d1).card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff _ _
    have hCR2 : (G.neighborFinset z1 ∩ (A2 \ G.neighborFinset d1)).card +
        ((A2 \ G.neighborFinset d1) \ G.neighborFinset z1).card = (A2 \ G.neighborFinset d1).card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff _ _
    have h14_sp : (A14 ∩ G.neighborFinset u1).card + (A14 \ G.neighborFinset u1).card = A14.card :=
      card_inter_add_card_sdiff _ _
    have h41_sp : (A41 ∩ G.neighborFinset z1).card + (A41 \ G.neighborFinset z1).card = A41.card :=
      card_inter_add_card_sdiff _ _
    omega
  -- Kill k >= 12 immediately!
  have hk_le11 : k ≤ 11 := by omega
  -- Now 7 <= k <= 11! Establish degree bounds on B, Aee_rem, A14, A41, A1, A2, D, Aoe3, Aeo3, A33, L5p, L5q!
  -- 1. Degree of vertices in D
  have hdeg_D (d : V) (hd : d ∈ D) :
      G.degree d + (G.neighborFinset d ∩ A33).card ≤ (Xset d).card + (Yset d).card + (D.card - 1) := by
    have hdA := (mem_filter.mp hd).1; have hd22 := (mem_filter.mp hd).2
    have hsub : G.neighborFinset d ⊆ Xset d ∪ Yset d ∪ D.erase d := by
      intro w hw
      have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp hw
      have hdp := hdw.diff_dist_adj (u := p); have hdq := hdw.diff_dist_adj (u := q)
      have hwA : w ∈ A := by
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno d hdA w hB hdw)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      have hpos := oc.tc.dist_pos_A hc hwA
      have hp123 : G.dist p w = 1 ∨ G.dist p w = 2 ∨ G.dist p w = 3 := by omega
      have hq123 : G.dist q w = 1 ∨ G.dist q w = 2 ∨ G.dist q w = 3 := by omega
      simp only [mem_union]
      rcases hp123 with hp1 | hp2 | hp3 <;> rcases hq123 with hq1 | hq2 | hq3
      · exfalso; have htri := hc.dist_triangle (u := p) (v := w) (w := q); rw [SimpleGraph.dist_comm (u := w) (v := q)] at htri; omega
      · exfalso; exact hno12 w hwA ⟨hp1, hq2⟩
      · left; left; exact mem_inter.mpr ⟨hw, mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hwA, hp1, hq3⟩))⟩
      · exfalso; exact hno21 w hwA ⟨hp2, hq1⟩
      · right; exact mem_erase.mpr ⟨hdw.ne.symm, mem_filter.mpr ⟨hwA, hp2, hq2⟩⟩
      · left; left; refine mem_inter.mpr ⟨hw, mem_union_left _ (mem_union_right _ ?_)⟩
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp2]; exact even_two, by rw [hq3]; exact ⟨1, by omega⟩⟩, ?_⟩, hp2, hq3⟩
        intro h41; have := (mem_filter.mp h41).2; omega
      · left; right; exact mem_inter.mpr ⟨hw, mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hwA, hp3, hq1⟩))⟩
      · left; right; refine mem_inter.mpr ⟨hw, mem_union_left _ (mem_union_right _ ?_)⟩
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp3]; exact ⟨1, by omega⟩, by rw [hq2]; exact even_two⟩, ?_⟩, hp3, hq2⟩
        intro h14; have := (mem_filter.mp h14).2; omega
      · left; left; exact mem_inter.mpr ⟨hw, mem_union_right _ (mem_filter.mpr ⟨hwA, hp3, hq3⟩)⟩
    have hXY_inter : Xset d ∩ Yset d = G.neighborFinset d ∩ A33 := by
      ext w; simp only [Xset, Yset, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hw, (h1 | h2) | h3⟩, ⟨_, (h4 | h5) | h6⟩⟩
        · have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h4).2.1; omega
        · have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h5).2.1; omega
        · exact ⟨hw, h6⟩
        · have := (mem_filter.mp h2).2.1; have := (mem_filter.mp h4).2.1; omega
        · have := (mem_filter.mp h2).2.1; have := (mem_filter.mp h5).2.1; omega
        · exact ⟨hw, h6⟩
        · exact ⟨hw, h3⟩
        · exact ⟨hw, h3⟩
        · exact ⟨hw, h3⟩
      · rintro ⟨hw, h3⟩; exact ⟨⟨hw, Or.inr h3⟩, ⟨hw, Or.inr h3⟩⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h1
    have h2 := card_union_add_card_inter (Xset d) (Yset d)
    rw [hXY_inter] at h2
    have h3 : (D.erase d).card + 1 = D.card := card_erase_add_one hd
    omega
  -- Exact decomposition of (Xset d).card and (Yset d).card
  have hX_split (d : V) : (Xset d).card =
      (G.neighborFinset d ∩ A1).card + (G.neighborFinset d ∩ A23).card + (G.neighborFinset d ∩ A33).card := by
    have heq : Xset d = (G.neighborFinset d ∩ A1) ∪ (G.neighborFinset d ∩ A23) ∪ (G.neighborFinset d ∩ A33) := by
      dsimp only [Xset]; rw [inter_union_distrib_left, inter_union_distrib_left]
    have hd1 : Disjoint (G.neighborFinset d ∩ A1) (G.neighborFinset d ∩ A23) := by
      rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.1; have := (mem_filter.mp (mem_inter.mp h2).2).2.1; omega
    have hd2 : Disjoint ((G.neighborFinset d ∩ A1) ∪ (G.neighborFinset d ∩ A23)) (G.neighborFinset d ∩ A33) := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.1; have := (mem_filter.mp (mem_inter.mp h2).2).2.1; omega
      · rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.1; have := (mem_filter.mp (mem_inter.mp h2).2).2.1; omega
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hY_split (d : V) : (Yset d).card =
      (G.neighborFinset d ∩ A2).card + (G.neighborFinset d ∩ A32).card + (G.neighborFinset d ∩ A33).card := by
    have heq : Yset d = (G.neighborFinset d ∩ A2) ∪ (G.neighborFinset d ∩ A32) ∪ (G.neighborFinset d ∩ A33) := by
      dsimp only [Yset]; rw [inter_union_distrib_left, inter_union_distrib_left]
    have hd1 : Disjoint (G.neighborFinset d ∩ A2) (G.neighborFinset d ∩ A32) := by
      rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.2; have := (mem_filter.mp (mem_inter.mp h2).2).2.2; omega
    have hd2 : Disjoint ((G.neighborFinset d ∩ A2) ∪ (G.neighborFinset d ∩ A32)) (G.neighborFinset d ∩ A33) := by
      rw [disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.2; have := (mem_filter.mp (mem_inter.mp h2).2).2.2; omega
      · rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2.2; have := (mem_filter.mp (mem_inter.mp h2).2).2.2; omega
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  -- 2. Degree of u in A1 and v in A2
  have hdeg_A1 (u : V) (hu : u ∈ A1) :
      G.degree u ≤ (A1 ∩ G.neighborFinset u).card + 1 + (G.neighborFinset u ∩ D).card + Aee_p.card + Aeo3.card + A14.card := by
    have huA := (mem_filter.mp hu).1; have h13 := (mem_filter.mp hu).2
    have hsub : G.neighborFinset u ⊆ (A1 ∩ G.neighborFinset u) ∪ {p} ∪ (G.neighborFinset u ∩ D) ∪ Aee_p ∪ Aeo3 ∪ A14 := by
      intro w hw
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      have hdp := huw.diff_dist_adj (u := p); have hdq := huw.diff_dist_adj (u := q)
      simp only [mem_union, mem_singleton]
      rcases oc.tc.hcover w with hwA | hwB | rfl | rfl
      · have hpos := oc.tc.dist_pos_A hc hwA
        have hp12 : G.dist p w = 1 ∨ G.dist p w = 2 := by omega
        by_cases hqe : Even (G.dist q w)
        · rcases hp12 with hp1 | hp2
          · right; exact mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp1]; exact odd_one, hqe⟩, hp1⟩
          · by_cases hq2 : G.dist q w = 2
            · left; left; left; right; exact mem_inter.mpr ⟨hw, mem_filter.mpr ⟨hwA, hp2, hq2⟩⟩
            · left; left; right
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp2]; exact even_two, hqe⟩, ?_⟩, hp2⟩
              intro hd'; exact hq2 (mem_filter.mp hd').2.2
        · have hqo := Nat.not_even_iff_odd.mp hqe
          rcases hp12 with hp1 | hp2
          · left; left; left; left; left
            have habs := hf_abs w
            have hq3 : G.dist q w = 3 := by
              unfold fval at habs; obtain ⟨m, hm⟩ := hqo
              have htri := hc.dist_triangle (u := p) (v := w) (w := q); rw [SimpleGraph.dist_comm (u := w) (v := q)] at htri; omega
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨hwA, hp1, hq3⟩, hw⟩
          · left; right
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, by rw [hp2]; exact even_two, hqo⟩, ?_⟩
            intro h41; have := (hA41_type w h41).1; omega
      · exact False.elim (oc.tc.hno u huA w hwB huw)
      · left; left; left; left; right; rfl
      · exfalso; rw [SimpleGraph.dist_self] at hdq; omega
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : ((A1 ∩ G.neighborFinset u) ∪ {p} ∪ (G.neighborFinset u ∩ D) ∪ Aee_p ∪ Aeo3 ∪ A14).card ≤
        (A1 ∩ G.neighborFinset u).card + 1 + (G.neighborFinset u ∩ D).card + Aee_p.card + Aeo3.card + A14.card := by
      calc _ ≤ ((A1 ∩ G.neighborFinset u) ∪ {p} ∪ (G.neighborFinset u ∩ D) ∪ Aee_p ∪ Aeo3).card + A14.card := card_union_le _ _
        _ ≤ ((A1 ∩ G.neighborFinset u) ∪ {p} ∪ (G.neighborFinset u ∩ D) ∪ Aee_p).card + Aeo3.card + A14.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ ((A1 ∩ G.neighborFinset u) ∪ {p} ∪ (G.neighborFinset u ∩ D)).card + Aee_p.card + Aeo3.card + A14.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ ((A1 ∩ G.neighborFinset u) ∪ {p}).card + (G.neighborFinset u ∩ D).card + Aee_p.card + Aeo3.card + A14.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ (A1 ∩ G.neighborFinset u).card + ({p} : Finset V).card + (G.neighborFinset u ∩ D).card + Aee_p.card + Aeo3.card + A14.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
        _ = _ := by simp
    omega
  have hdeg_A2 (v : V) (hv : v ∈ A2) :
      G.degree v ≤ (A2 ∩ G.neighborFinset v).card + 1 + (G.neighborFinset v ∩ D).card + Aee_q.card + Aoe3.card + A41.card := by
    have hvA := (mem_filter.mp hv).1; have h31 := (mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ (A2 ∩ G.neighborFinset v) ∪ {q} ∪ (G.neighborFinset v ∩ D) ∪ Aee_q ∪ Aoe3 ∪ A41 := by
      intro w hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hdp := hvw.diff_dist_adj (u := p); have hdq := hvw.diff_dist_adj (u := q)
      simp only [mem_union, mem_singleton]
      rcases oc.tc.hcover w with hwA | hwB | rfl | rfl
      · have hpos := oc.tc.dist_pos_A hc hwA
        have hq12 : G.dist q w = 1 ∨ G.dist q w = 2 := by omega
        by_cases hpe : Even (G.dist p w)
        · rcases hq12 with hq1 | hq2
          · right; exact mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, hpe, by rw [hq1]; exact odd_one⟩, hq1⟩
          · by_cases hp2 : G.dist p w = 2
            · left; left; left; right; exact mem_inter.mpr ⟨hw, mem_filter.mpr ⟨hwA, hp2, hq2⟩⟩
            · left; left; right
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, by rw [hq2]; exact even_two⟩, ?_⟩, hp2, hq2⟩
              intro hd'; exact hp2 (mem_filter.mp hd').2.1
        · have hpo := Nat.not_even_iff_odd.mp hpe
          rcases hq12 with hq1 | hq2
          · left; left; left; left; left
            have habs := hf_abs w
            have hp3 : G.dist p w = 3 := by
              unfold fval at habs; obtain ⟨m, hm⟩ := hpo
              have htri := hc.dist_triangle (u := p) (v := w) (w := q); rw [SimpleGraph.dist_comm (u := w) (v := q)] at htri; omega
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨hwA, hp3, hq1⟩, hw⟩
          · left; right
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpo, by rw [hq2]; exact even_two⟩, ?_⟩
            intro h14; have := (hA14_type w h14).2; omega
      · exact False.elim (oc.tc.hno v hvA w hwB hvw)
      · exfalso; rw [SimpleGraph.dist_self] at hdp; omega
      · left; left; left; left; right; rfl
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : ((A2 ∩ G.neighborFinset v) ∪ {q} ∪ (G.neighborFinset v ∩ D) ∪ Aee_q ∪ Aoe3 ∪ A41).card ≤
        (A2 ∩ G.neighborFinset v).card + 1 + (G.neighborFinset v ∩ D).card + Aee_q.card + Aoe3.card + A41.card := by
      calc _ ≤ ((A2 ∩ G.neighborFinset v) ∪ {q} ∪ (G.neighborFinset v ∩ D) ∪ Aee_q ∪ Aoe3).card + A41.card := card_union_le _ _
        _ ≤ ((A2 ∩ G.neighborFinset v) ∪ {q} ∪ (G.neighborFinset v ∩ D) ∪ Aee_q).card + Aoe3.card + A41.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ ((A2 ∩ G.neighborFinset v) ∪ {q} ∪ (G.neighborFinset v ∩ D)).card + Aee_q.card + Aoe3.card + A41.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ ((A2 ∩ G.neighborFinset v) ∪ {q}).card + (G.neighborFinset v ∩ D).card + Aee_q.card + Aoe3.card + A41.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ (A2 ∩ G.neighborFinset v).card + ({q} : Finset V).card + (G.neighborFinset v ∩ D).card + Aee_q.card + Aoe3.card + A41.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
        _ = _ := by simp
    omega
  -- 3. Neighbor bounds for L5p, L5q, A33, Aee_p, Aee_q, Aee_44, A14, A41, Aoe3, Aeo3, B
  have hL5_nb_ge3 : L5p.card + L5q.card = 1 → 3 ≤ Aee_rem.card + Aeo3.card + Aoe3.card := by
    intro hl5
    have hcase : L5p.Nonempty ∨ L5q.Nonempty := by
      by_cases h1 : L5p.Nonempty
      · exact Or.inl h1
      · have h10 : L5p.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
        exact Or.inr (card_pos.mp (by omega))
    rcases hcase with ⟨u, hu⟩ | ⟨v, hv⟩
    · have huA := (mem_filter.mp hu).1; have h35 := (mem_filter.mp hu).2
      have hsub : G.neighborFinset u ⊆ Aee_rem ∪ Aeo3 ∪ Aoe3 := by
        intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hdp := huw.diff_dist_adj (u := p); have hdq := huw.diff_dist_adj (u := q)
        have hwA : w ∈ A := by
          rcases oc.tc.hcover w with hA | hB | rfl | rfl
          · exact hA
          · exact False.elim (oc.tc.hno u huA w hB huw)
          · rw [SimpleGraph.dist_self] at hdp; omega
          · rw [SimpleGraph.dist_self] at hdq; omega
        simp only [mem_union]
        by_cases hpe : Even (G.dist p w)
        · by_cases hqe : Even (G.dist q w)
          · left; left; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.2; omega⟩
          · left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, Nat.not_even_iff_odd.mp hqe⟩, fun h41 => by have := (hA41_type w h41).2; omega⟩
        · have hpo := Nat.not_even_iff_odd.mp hpe
          by_cases hqe : Even (G.dist q w)
          · right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpo, hqe⟩, fun h14 => by have := (hA14_type w h14).1; omega⟩
          · exfalso
            have hmem : w ∈ pOO G p q A := mem_filter.mpr ⟨hwA, hpo, Nat.not_even_iff_odd.mp hqe⟩
            rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
            rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
            · have := (mem_filter.mp h1).2.2; omega
            · have hne : w ≠ u := huw.ne.symm
              have h2 : 2 ≤ L5p.card := by
                have hs : ({w, u} : Finset V) ⊆ L5p := by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                have := card_le_card hs; rw [card_pair hne] at this; exact this
              omega
            · have := (mem_filter.mp h2).2.2; omega
            · have := (mem_filter.mp h5q).2.1; omega
            · have := (mem_filter.mp h33').2.2; omega
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [card_neighborFinset_eq_degree] at h1
      have := hmin.trans (G.minDegree_le_degree u); omega
    · have hvA := (mem_filter.mp hv).1; have h53 := (mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ Aee_rem ∪ Aeo3 ∪ Aoe3 := by
        intro w hw
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        have hdp := hvw.diff_dist_adj (u := p); have hdq := hvw.diff_dist_adj (u := q)
        have hwA : w ∈ A := by
          rcases oc.tc.hcover w with hA | hB | rfl | rfl
          · exact hA
          · exact False.elim (oc.tc.hno v hvA w hB hvw)
          · rw [SimpleGraph.dist_self] at hdp; omega
          · rw [SimpleGraph.dist_self] at hdq; omega
        simp only [mem_union]
        by_cases hpe : Even (G.dist p w)
        · by_cases hqe : Even (G.dist q w)
          · left; left; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.1; omega⟩
          · left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, Nat.not_even_iff_odd.mp hqe⟩, fun h41 => by have := (hA41_type w h41).2; omega⟩
        · have hpo := Nat.not_even_iff_odd.mp hpe
          by_cases hqe : Even (G.dist q w)
          · right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpo, hqe⟩, fun h14 => by have := (hA14_type w h14).1; omega⟩
          · exfalso
            have hmem : w ∈ pOO G p q A := mem_filter.mpr ⟨hwA, hpo, Nat.not_even_iff_odd.mp hqe⟩
            rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
            rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
            · have := (mem_filter.mp h1).2.1; omega
            · have := (mem_filter.mp h5p).2.2; omega
            · have := (mem_filter.mp h2).2.1; omega
            · have hne : w ≠ v := hvw.ne.symm
              have h2 : 2 ≤ L5q.card := by
                have hs : ({w, v} : Finset V) ⊆ L5q := by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                have := card_le_card hs; rw [card_pair hne] at this; exact this
              omega
            · have := (mem_filter.mp h33').2.1; omega
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [card_neighborFinset_eq_degree] at h1
      have := hmin.trans (G.minDegree_le_degree v); omega
  have hA33_nb_D (w : V) (hw : w ∈ A33) :
      3 ≤ (G.neighborFinset w ∩ D).card + Aee_rem.card + Aeo3.card + Aoe3.card := by
    have hwA := (mem_filter.mp hw).1; have hw3 := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ D) ∪ Aee_rem ∪ Aeo3 ∪ Aoe3 := by
      intro z hz
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno w hwA z hB hwz)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p z)
      · by_cases hqe : Even (G.dist q z)
        · by_cases hd' : z ∈ D
          · left; left; left; exact mem_inter.mpr ⟨hz, hd'⟩
          · left; left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpe, hqe⟩, hd'⟩
        · left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpe, Nat.not_even_iff_odd.mp hqe⟩, fun h41 => by have := (hA41_type z h41).2; omega⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q z)
        · right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpo, hqe⟩, fun h14 => by have := (hA14_type z h14).1; omega⟩
        · exfalso
          have hmem : z ∈ pOO G p q A := mem_filter.mpr ⟨hzA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · have := (mem_filter.mp h1).2.1; omega
          · have := card_pos.mpr ⟨z, h5p⟩; have := card_pos.mpr ⟨w, hw⟩; omega
          · have := (mem_filter.mp h2).2.2; omega
          · have := card_pos.mpr ⟨z, h5q⟩; have := card_pos.mpr ⟨w, hw⟩; omega
          · have hne : z ≠ w := hwz.ne.symm
            have h2 : 2 ≤ A33.card := by
              have hs : ({z, w} : Finset V) ⊆ A33 := by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have := card_le_card hs; rw [card_pair hne] at this; exact this
            omega
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    rw [card_neighborFinset_eq_degree] at h1
    have := hmin.trans (G.minDegree_le_degree w); omega
  -- Degree bounds on B_oe/B_eo, Aee_p/Aee_q/Aee_44, A14/A41, Aoe3/Aeo3
  have hdeg_Boe_Beo (b : V) (hbB : b ∈ pOE G p q B ∪ pEO G p q B) : G.degree b ≤ B.card := by
    have hb_in : b ∈ B := by rcases mem_union.mp hbB with h | h <;> exact (mem_filter.mp h).1
    have hnot_both : ¬G.Adj p b ∨ ¬G.Adj q b := by
      rcases mem_union.mp hbB with h | h
      · right; intro ha; have h1 := dist_eq_one_iff_adj.mpr ha; obtain ⟨m, hm⟩ := (mem_filter.mp h).2.2; omega
      · left; intro ha; have h1 := dist_eq_one_iff_adj.mpr ha; obtain ⟨m, hm⟩ := (mem_filter.mp h).2.1; omega
    rcases hnot_both with hnp | hnq
    · have hsub : G.neighborFinset b ⊆ insert q (B.erase b) := by
        intro w hw; have hbw := (G.mem_neighborFinset b w).mp hw
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact False.elim (oc.tc.hno w hA b hb_in hbw.symm)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw.ne.symm, hB⟩)
        · exact False.elim (hnp hbw.symm)
        · exact mem_insert_self _ _
      have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
      have h2 := card_insert_le q (B.erase b); have h3 := card_erase_add_one hb_in; omega
    · have hsub : G.neighborFinset b ⊆ insert p (B.erase b) := by
        intro w hw; have hbw := (G.mem_neighborFinset b w).mp hw
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact False.elim (oc.tc.hno w hA b hb_in hbw.symm)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw.ne.symm, hB⟩)
        · exact mem_insert_self _ _
        · exact False.elim (hnq hbw.symm)
      have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
      have h2 := card_insert_le p (B.erase b); have h3 := card_erase_add_one hb_in; omega
  have hdeg_Aee_p (e : V) (he : e ∈ Aee_p) : G.degree e ≤ A1.card + (Aee_rem.card - 1) + Aeo3.card + aoe + A33.card + L5p.card := by
    have he_rem := (mem_filter.mp he).1; have hp2 := (mem_filter.mp he).2
    have heA := (mem_filter.mp (mem_sdiff.mp he_rem).1).1
    have hq4 : 4 ≤ G.dist q e := by
      have hqe := (mem_filter.mp (mem_sdiff.mp he_rem).1).2.2
      have hpos := (oc.tc.dist_pos_A hc heA).2
      have hne2 : G.dist q e ≠ 2 := fun h2 => (mem_sdiff.mp he_rem).2 (mem_filter.mpr ⟨heA, hp2, h2⟩)
      obtain ⟨m, hm⟩ := hqe; omega
    have hsub : G.neighborFinset e ⊆ A1 ∪ Aee_rem.erase e ∪ Aeo3 ∪ pOE G p q A ∪ A33 ∪ L5p := by
      intro w hw; have hew := (G.mem_neighborFinset e w).mp hw
      have hdp := hew.diff_dist_adj (u := p); have hdq := hew.diff_dist_adj (u := q)
      have hwA : w ∈ A := by
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno e heA w hB hew)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p w)
      · by_cases hqe : Even (G.dist q w)
        · left; left; left; left; right
          exact mem_erase.mpr ⟨hew.ne.symm, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.2; omega⟩⟩
        · left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, Nat.not_even_iff_odd.mp hqe⟩, fun h41 => by have := (hA41_type w h41).2; omega⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q w)
        · left; left; right; exact mem_filter.mpr ⟨hwA, hpo, hqe⟩
        · have hmem : w ∈ pOO G p q A := mem_filter.mpr ⟨hwA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · left; left; left; left; left; exact h1
          · right; exact h5p
          · exfalso; have := (mem_filter.mp h2).2.2; omega
          · exfalso; have := (mem_filter.mp h5q).2.1; omega
          · left; right; exact h33'
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : (A1 ∪ Aee_rem.erase e ∪ Aeo3 ∪ pOE G p q A ∪ A33 ∪ L5p).card ≤
        A1.card + (Aee_rem.erase e).card + Aeo3.card + aoe + A33.card + L5p.card := by
      calc _ ≤ (A1 ∪ Aee_rem.erase e ∪ Aeo3 ∪ pOE G p q A ∪ A33).card + L5p.card := card_union_le _ _
        _ ≤ (A1 ∪ Aee_rem.erase e ∪ Aeo3 ∪ pOE G p q A).card + A33.card + L5p.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (A1 ∪ Aee_rem.erase e ∪ Aeo3).card + aoe + A33.card + L5p.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (A1 ∪ Aee_rem.erase e).card + Aeo3.card + aoe + A33.card + L5p.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ A1.card + (Aee_rem.erase e).card + Aeo3.card + aoe + A33.card + L5p.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
    have herase := card_erase_add_one he_rem; clear * - h1 h2 herase; omega
  have hdeg_Aee_q (e : V) (he : e ∈ Aee_q) : G.degree e ≤ A2.card + (Aee_rem.card - 1) + Aoe3.card + aeo + A33.card + L5q.card := by
    have he_rem := (mem_filter.mp he).1; have hq2 := (mem_filter.mp he).2.2
    have heA := (mem_filter.mp (mem_sdiff.mp he_rem).1).1
    have hp4 : 4 ≤ G.dist p e := by
      have hpe := (mem_filter.mp (mem_sdiff.mp he_rem).1).2.1
      have hpos := (oc.tc.dist_pos_A hc heA).1
      have hne2 := (mem_filter.mp he).2.1
      obtain ⟨m, hm⟩ := hpe; omega
    have hsub : G.neighborFinset e ⊆ A2 ∪ Aee_rem.erase e ∪ Aoe3 ∪ pEO G p q A ∪ A33 ∪ L5q := by
      intro w hw; have hew := (G.mem_neighborFinset e w).mp hw
      have hdp := hew.diff_dist_adj (u := p); have hdq := hew.diff_dist_adj (u := q)
      have hwA : w ∈ A := by
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno e heA w hB hew)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p w)
      · by_cases hqe : Even (G.dist q w)
        · left; left; left; left; right
          exact mem_erase.mpr ⟨hew.ne.symm, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.1; omega⟩⟩
        · left; left; right; exact mem_filter.mpr ⟨hwA, hpe, Nat.not_even_iff_odd.mp hqe⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q w)
        · left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpo, hqe⟩, fun h14 => by have := (hA14_type w h14).1; omega⟩
        · have hmem : w ∈ pOO G p q A := mem_filter.mpr ⟨hwA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · exfalso; have := (mem_filter.mp h1).2.1; omega
          · exfalso; have := (mem_filter.mp h5p).2.2; omega
          · left; left; left; left; left; exact h2
          · right; exact h5q
          · left; right; exact h33'
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : (A2 ∪ Aee_rem.erase e ∪ Aoe3 ∪ pEO G p q A ∪ A33 ∪ L5q).card ≤
        A2.card + (Aee_rem.erase e).card + Aoe3.card + aeo + A33.card + L5q.card := by
      calc _ ≤ (A2 ∪ Aee_rem.erase e ∪ Aoe3 ∪ pEO G p q A ∪ A33).card + L5q.card := card_union_le _ _
        _ ≤ (A2 ∪ Aee_rem.erase e ∪ Aoe3 ∪ pEO G p q A).card + A33.card + L5q.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (A2 ∪ Aee_rem.erase e ∪ Aoe3).card + aeo + A33.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (A2 ∪ Aee_rem.erase e).card + Aoe3.card + aeo + A33.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ A2.card + (Aee_rem.erase e).card + Aoe3.card + aeo + A33.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
    have herase := card_erase_add_one he_rem; clear * - h1 h2 herase; omega
  have hdeg_Aee_44 (e : V) (he : e ∈ Aee_44) : G.degree e < k := by
    have he_rem := (mem_filter.mp he).1
    have heA := (mem_filter.mp (mem_sdiff.mp he_rem).1).1
    have hp4 : 4 ≤ G.dist p e := by
      have hpe := (mem_filter.mp (mem_sdiff.mp he_rem).1).2.1; have hpos := (oc.tc.dist_pos_A hc heA).1
      have hne2 := (mem_filter.mp he).2.1; obtain ⟨m, hm⟩ := hpe; omega
    have hq4 : 4 ≤ G.dist q e := by
      have hqe := (mem_filter.mp (mem_sdiff.mp he_rem).1).2.2; have hpos := (oc.tc.dist_pos_A hc heA).2
      have hne2 := (mem_filter.mp he).2.2; obtain ⟨m, hm⟩ := hqe; omega
    have hsub : G.neighborFinset e ⊆ Aee_rem.erase e ∪ Aeo3 ∪ Aoe3 ∪ A33 ∪ L5p ∪ L5q := by
      intro w hw; have hew := (G.mem_neighborFinset e w).mp hw
      have hdp := hew.diff_dist_adj (u := p); have hdq := hew.diff_dist_adj (u := q)
      have hwA : w ∈ A := by
        rcases oc.tc.hcover w with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno e heA w hB hew)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p w)
      · by_cases hqe : Even (G.dist q w)
        · left; left; left; left; left
          exact mem_erase.mpr ⟨hew.ne.symm, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.1; omega⟩⟩
        · left; left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpe, Nat.not_even_iff_odd.mp hqe⟩, fun h41 => by have := (hA41_type w h41).2; omega⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q w)
        · left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwA, hpo, hqe⟩, fun h14 => by have := (hA14_type w h14).1; omega⟩
        · have hmem : w ∈ pOO G p q A := mem_filter.mpr ⟨hwA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · exfalso; have := (mem_filter.mp h1).2.1; omega
          · left; right; exact h5p
          · exfalso; have := (mem_filter.mp h2).2.2; omega
          · right; exact h5q
          · left; left; right; exact h33'
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : (Aee_rem.erase e ∪ Aeo3 ∪ Aoe3 ∪ A33 ∪ L5p ∪ L5q).card ≤
        (Aee_rem.erase e).card + Aeo3.card + Aoe3.card + A33.card + L5p.card + L5q.card := by
      calc _ ≤ (Aee_rem.erase e ∪ Aeo3 ∪ Aoe3 ∪ A33 ∪ L5p).card + L5q.card := card_union_le _ _
        _ ≤ (Aee_rem.erase e ∪ Aeo3 ∪ Aoe3 ∪ A33).card + L5p.card + L5q.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (Aee_rem.erase e ∪ Aeo3 ∪ Aoe3).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (Aee_rem.erase e ∪ Aeo3).card + Aoe3.card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ (Aee_rem.erase e).card + Aeo3.card + Aoe3.card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
    have herase := card_erase_add_one he_rem
    clear * - h1 h2 herase hAee_rem_card hAoe3_card hAeo3_card hST hspec_le1 hk; omega
  have hdeg_A14 (w : V) (hw : w ∈ A14) : G.degree w ≤ A1.card + Aee_p.card + Aeo3.card + aoe := by
    have h14t := hA14_type w hw
    have hwA := (mem_filter.mp (mem_filter.mp hw).1).1
    have hsub : G.neighborFinset w ⊆ {p} ∪ A1 ∪ Aee_p ∪ Aeo3 ∪ (pOE G p q A).erase w := by
      intro z hz; have hwz := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      simp only [mem_union, mem_singleton]
      rcases oc.tc.hcover z with hzA | hzB | rfl | rfl
      · have hpos := oc.tc.dist_pos_A hc hzA
        have hp12 : G.dist p z = 1 ∨ G.dist p z = 2 := by omega
        by_cases hqe : Even (G.dist q z)
        · rcases hp12 with hp1 | hp2
          · right; exact mem_erase.mpr ⟨hwz.ne.symm, mem_filter.mpr ⟨hzA, by rw [hp1]; exact odd_one, hqe⟩⟩
          · left; left; right
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, by rw [hp2]; exact even_two, hqe⟩, fun hd' => by have := (mem_filter.mp hd').2.2; omega⟩, hp2⟩
        · have hqo := Nat.not_even_iff_odd.mp hqe
          rcases hp12 with hp1 | hp2
          · left; left; left; right
            have habs := hf_abs z
            have hq3 : G.dist q z = 3 := by unfold fval at habs; obtain ⟨m, hm⟩ := hqo; omega
            exact mem_filter.mpr ⟨hzA, hp1, hq3⟩
          · left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, by rw [hp2]; exact even_two, hqo⟩, fun h41 => by have := (hA41_type z h41).2; omega⟩
      · exact False.elim (oc.tc.hno w hwA z hzB hwz)
      · left; left; left; left; rfl
      · exfalso; rw [SimpleGraph.dist_self] at hdq; omega
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : ({p} ∪ A1 ∪ Aee_p ∪ Aeo3 ∪ (pOE G p q A).erase w).card ≤
        1 + A1.card + Aee_p.card + Aeo3.card + ((pOE G p q A).erase w).card := by
      calc _ ≤ ({p} ∪ A1 ∪ Aee_p ∪ Aeo3).card + ((pOE G p q A).erase w).card := card_union_le _ _
        _ ≤ ({p} ∪ A1 ∪ Aee_p).card + Aeo3.card + ((pOE G p q A).erase w).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ ({p} ∪ A1).card + Aee_p.card + Aeo3.card + ((pOE G p q A).erase w).card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ ({p} : Finset V).card + A1.card + Aee_p.card + Aeo3.card + ((pOE G p q A).erase w).card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ = _ := by simp
    have herase := card_erase_add_one (mem_filter.mp hw).1; clear * - h1 h2 herase; dsimp only [aoe]; omega
  have hdeg_A41 (w : V) (hw : w ∈ A41) : G.degree w ≤ A2.card + Aee_q.card + Aoe3.card + aeo := by
    have h41t := hA41_type w hw
    have hwA := (mem_filter.mp (mem_filter.mp hw).1).1
    have hsub : G.neighborFinset w ⊆ {q} ∪ A2 ∪ Aee_q ∪ Aoe3 ∪ (pEO G p q A).erase w := by
      intro z hz; have hwz := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      simp only [mem_union, mem_singleton]
      rcases oc.tc.hcover z with hzA | hzB | rfl | rfl
      · have hpos := oc.tc.dist_pos_A hc hzA
        have hq12 : G.dist q z = 1 ∨ G.dist q z = 2 := by omega
        by_cases hpe : Even (G.dist p z)
        · rcases hq12 with hq1 | hq2
          · right; exact mem_erase.mpr ⟨hwz.ne.symm, mem_filter.mpr ⟨hzA, hpe, by rw [hq1]; exact odd_one⟩⟩
          · left; left; right
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpe, by rw [hq2]; exact even_two⟩, fun hd' => by have := (mem_filter.mp hd').2.1; omega⟩, by omega, hq2⟩
        · have hpo := Nat.not_even_iff_odd.mp hpe
          rcases hq12 with hq1 | hq2
          · left; left; left; right
            have habs := hf_abs z
            have hp3 : G.dist p z = 3 := by unfold fval at habs; obtain ⟨m, hm⟩ := hpo; omega
            exact mem_filter.mpr ⟨hzA, hp3, hq1⟩
          · left; right; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpo, by rw [hq2]; exact even_two⟩, fun h14 => by have := (hA14_type z h14).1; omega⟩
      · exact False.elim (oc.tc.hno w hwA z hzB hwz)
      · exfalso; rw [SimpleGraph.dist_self] at hdp; omega
      · left; left; left; left; rfl
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : ({q} ∪ A2 ∪ Aee_q ∪ Aoe3 ∪ (pEO G p q A).erase w).card ≤
        1 + A2.card + Aee_q.card + Aoe3.card + ((pEO G p q A).erase w).card := by
      calc _ ≤ ({q} ∪ A2 ∪ Aee_q ∪ Aoe3).card + ((pEO G p q A).erase w).card := card_union_le _ _
        _ ≤ ({q} ∪ A2 ∪ Aee_q).card + Aoe3.card + ((pEO G p q A).erase w).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ ({q} ∪ A2).card + Aee_q.card + Aoe3.card + ((pEO G p q A).erase w).card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ ({q} : Finset V).card + A2.card + Aee_q.card + Aoe3.card + ((pEO G p q A).erase w).card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ = _ := by simp
    have herase := card_erase_add_one (mem_filter.mp hw).1; clear * - h1 h2 herase; dsimp only [aeo]; omega
  have hdeg_Aoe3_noD (w : V) (hw : w ∈ Aoe3) (hnoD : ∀ d ∈ D, ¬G.Adj w d) :
      G.degree w ≤ A2.card + Aee_rem.card + aeo + (aoe - 1) + A33.card + L5p.card + L5q.card := by
    have hwA := (mem_filter.mp (mem_sdiff.mp hw).1).1
    have hp3 := hAoe3_ge3 w hw
    have hsub : G.neighborFinset w ⊆ A2 ∪ Aee_rem ∪ pEO G p q A ∪ (pOE G p q A).erase w ∪ A33 ∪ L5p ∪ L5q := by
      intro z hz; have hwz := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno w hwA z hB hwz)
        · rw [SimpleGraph.dist_self] at hdp; omega
        · rw [SimpleGraph.dist_self] at hdq; obtain ⟨m, hm⟩ := (mem_filter.mp (mem_sdiff.mp hw).1).2.2; have hpos := (oc.tc.dist_pos_A hc hwA).2; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p z)
      · by_cases hqe : Even (G.dist q z)
        · left; left; left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpe, hqe⟩, fun hd' => hnoD z hd' hwz⟩
        · left; left; left; left; right; exact mem_filter.mpr ⟨hzA, hpe, Nat.not_even_iff_odd.mp hqe⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q z)
        · left; left; left; right; exact mem_erase.mpr ⟨hwz.ne.symm, mem_filter.mpr ⟨hzA, hpo, hqe⟩⟩
        · have hmem : z ∈ pOO G p q A := mem_filter.mpr ⟨hzA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · exfalso; have := (mem_filter.mp h1).2.1; omega
          · left; right; exact h5p
          · left; left; left; left; left; left; exact h2
          · right; exact h5q
          · left; left; right; exact h33'
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : (A2 ∪ Aee_rem ∪ pEO G p q A ∪ (pOE G p q A).erase w ∪ A33 ∪ L5p ∪ L5q).card ≤
        A2.card + Aee_rem.card + aeo + ((pOE G p q A).erase w).card + A33.card + L5p.card + L5q.card := by
      calc _ ≤ (A2 ∪ Aee_rem ∪ pEO G p q A ∪ (pOE G p q A).erase w ∪ A33 ∪ L5p).card + L5q.card := card_union_le _ _
        _ ≤ (A2 ∪ Aee_rem ∪ pEO G p q A ∪ (pOE G p q A).erase w ∪ A33).card + L5p.card + L5q.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (A2 ∪ Aee_rem ∪ pEO G p q A ∪ (pOE G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (A2 ∪ Aee_rem ∪ pEO G p q A).card + ((pOE G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ (A2 ∪ Aee_rem).card + aeo + ((pOE G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
        _ ≤ A2.card + Aee_rem.card + aeo + ((pOE G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _
    have herase := card_erase_add_one (mem_sdiff.mp hw).1; clear * - h1 h2 herase; dsimp only [aoe]; omega
  have hdeg_Aeo3_noD (w : V) (hw : w ∈ Aeo3) (hnoD : ∀ d ∈ D, ¬G.Adj w d) :
      G.degree w ≤ A1.card + Aee_rem.card + aoe + (aeo - 1) + A33.card + L5p.card + L5q.card := by
    have hwA := (mem_filter.mp (mem_sdiff.mp hw).1).1
    have hq3 := hAeo3_ge3 w hw
    have hsub : G.neighborFinset w ⊆ A1 ∪ Aee_rem ∪ pOE G p q A ∪ (pEO G p q A).erase w ∪ A33 ∪ L5p ∪ L5q := by
      intro z hz; have hwz := (G.mem_neighborFinset w z).mp hz
      have hdp := hwz.diff_dist_adj (u := p); have hdq := hwz.diff_dist_adj (u := q)
      have hzA : z ∈ A := by
        rcases oc.tc.hcover z with hA | hB | rfl | rfl
        · exact hA
        · exact False.elim (oc.tc.hno w hwA z hB hwz)
        · rw [SimpleGraph.dist_self] at hdp; obtain ⟨m, hm⟩ := (mem_filter.mp (mem_sdiff.mp hw).1).2.1; have hpos := (oc.tc.dist_pos_A hc hwA).1; omega
        · rw [SimpleGraph.dist_self] at hdq; omega
      simp only [mem_union]
      by_cases hpe : Even (G.dist p z)
      · by_cases hqe : Even (G.dist q z)
        · left; left; left; left; left; right
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, hpe, hqe⟩, fun hd' => hnoD z hd' hwz⟩
        · left; left; left; right; exact mem_erase.mpr ⟨hwz.ne.symm, mem_filter.mpr ⟨hzA, hpe, Nat.not_even_iff_odd.mp hqe⟩⟩
      · have hpo := Nat.not_even_iff_odd.mp hpe
        by_cases hqe : Even (G.dist q z)
        · left; left; left; left; right; exact mem_filter.mpr ⟨hzA, hpo, hqe⟩
        · have hmem : z ∈ pOO G p q A := mem_filter.mpr ⟨hzA, hpo, Nat.not_even_iff_odd.mp hqe⟩
          rw [hAoo_eq] at hmem; simp only [A13, A31, mem_union] at hmem
          rcases hmem with ((h1 | h5p) | (h2 | h5q)) | h33'
          · left; left; left; left; left; left; exact h1
          · left; right; exact h5p
          · exfalso; have := (mem_filter.mp h2).2.2; omega
          · right; exact h5q
          · left; left; right; exact h33'
    have h1 := card_le_card hsub; rw [card_neighborFinset_eq_degree] at h1
    have h2 : (A1 ∪ Aee_rem ∪ pOE G p q A ∪ (pEO G p q A).erase w ∪ A33 ∪ L5p ∪ L5q).card ≤
        A1.card + Aee_rem.card + aoe + ((pEO G p q A).erase w).card + A33.card + L5p.card + L5q.card := by
      calc _ ≤ (A1 ∪ Aee_rem ∪ pOE G p q A ∪ (pEO G p q A).erase w ∪ A33 ∪ L5p).card + L5q.card := card_union_le _ _
        _ ≤ (A1 ∪ Aee_rem ∪ pOE G p q A ∪ (pEO G p q A).erase w ∪ A33).card + L5p.card + L5q.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (A1 ∪ Aee_rem ∪ pOE G p q A ∪ (pEO G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ (A1 ∪ Aee_rem ∪ pOE G p q A).card + ((pEO G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
        _ ≤ (A1 ∪ Aee_rem).card + aoe + ((pEO G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
        _ ≤ A1.card + Aee_rem.card + aoe + ((pEO G p q A).erase w).card + A33.card + L5p.card + L5q.card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _
    have herase := card_erase_add_one (mem_sdiff.mp hw).1; clear * - h1 h2 herase; dsimp only [aeo]; omega
  -- Low-degree vertex budget across all disjoint pieces!
  let Low := univ.filter (fun v => G.degree v < k)
  let low_B_special := d3LowB A33.card L5p.card L5q.card B.card bee boe beo k
  let low_ee := d3LowEe Aee_44.card Aee_p.card Aee_q.card A1.card A2.card Aee_rem.card Aeo3.card Aoe3.card aeo aoe A33.card L5p.card L5q.card k
  let low_14 := d3Low14 A14.card A1.card Aee_p.card Aeo3.card aoe k
  let low_41 := d3Low14 A41.card A2.card Aee_q.card Aoe3.card aeo k
  let low_fixed := low_B_special + low_ee + low_14 + low_41
  let lA1 := (A1 ∩ Low).card
  let lA2 := (A2 ∩ Low).card
  let lOE3 := (Aoe3 ∩ Low).card
  let lEO3 := (Aeo3 ∩ Low).card
  let lD := (D ∩ Low).card
  have hlow_budget : low_fixed + lA1 + lA2 + lOE3 + lEO3 + lD ≤ 1 := by
    let S_spec := A33 ∪ L5p ∪ L5q
    let S_bee := if B.card ≤ k then pEE G p q B else ∅
    let S_boe := if B.card < k then pOE G p q B ∪ pEO G p q B else ∅
    let S_44 := Aee_44
    let S_ep := if 0 < Aee_p.card ∧ A1.card + (Aee_rem.card - 1) + Aeo3.card + aoe + A33.card + L5p.card < k then Aee_p else ∅
    let S_eq := if 0 < Aee_q.card ∧ A2.card + (Aee_rem.card - 1) + Aoe3.card + aeo + A33.card + L5q.card < k then Aee_q else ∅
    let S_14 := if 0 < A14.card ∧ A1.card + Aee_p.card + Aeo3.card + aoe < k then A14 else ∅
    let S_41 := if 0 < A41.card ∧ A2.card + Aee_q.card + Aoe3.card + aeo < k then A41 else ∅
    -- Show each piece is subset of Low, and all pieces are pairwise disjoint!
    have hsub_all : S_spec ∪ S_bee ∪ S_boe ∪ S_44 ∪ S_ep ∪ S_eq ∪ S_14 ∪ S_41 ∪ (A1 ∩ Low) ∪ (A2 ∩ Low) ∪ (Aoe3 ∩ Low) ∪ (Aeo3 ∩ Low) ∪ (D ∩ Low) ⊆ Low := by
      intro x hx; simp only [S_spec, mem_union] at hx
      rcases hx with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact mem_filter.mpr ⟨mem_univ _, hA33_low x h⟩
      · exact mem_filter.mpr ⟨mem_univ _, hL5p_low x h⟩
      · exact mem_filter.mpr ⟨mem_univ _, hL5q_low x h⟩
      · dsimp only [S_bee] at h; split_ifs at h with hb'
        · exact mem_filter.mpr ⟨mem_univ _, by have := deg_Bee_le hc oc.tc h; linarith only [this, hb']⟩
        · simp at h
      · dsimp only [S_boe] at h; split_ifs at h with hb'
        · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_Boe_Beo x h; linarith only [this, hb']⟩
        · simp at h
      · exact mem_filter.mpr ⟨mem_univ _, hdeg_Aee_44 x h⟩
      · dsimp only [S_ep] at h; split_ifs at h with hc'
        · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_Aee_p x h; linarith only [this, hc'.2]⟩
        · simp at h
      · dsimp only [S_eq] at h; split_ifs at h with hc'
        · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_Aee_q x h; linarith only [this, hc'.2]⟩
        · simp at h
      · dsimp only [S_14] at h; split_ifs at h with hc'
        · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_A14 x h; linarith only [this, hc'.2]⟩
        · simp at h
      · dsimp only [S_41] at h; split_ifs at h with hc'
        · exact mem_filter.mpr ⟨mem_univ _, by have := hdeg_A41 x h; linarith only [this, hc'.2]⟩
        · simp at h
      · exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
    -- Map each vertex in these 13 sets to a distinct tag in Fin 13 to prove pairwise disjointness cleanly!
    have htag (x : V) :
        (if x ∈ S_spec then 1 else 0) + (if x ∈ S_bee then 1 else 0) + (if x ∈ S_boe then 1 else 0) +
        (if x ∈ S_44 then 1 else 0) + (if x ∈ S_ep then 1 else 0) + (if x ∈ S_eq then 1 else 0) +
        (if x ∈ S_14 then 1 else 0) + (if x ∈ S_41 then 1 else 0) + (if x ∈ A1 ∩ Low then 1 else 0) +
        (if x ∈ A2 ∩ Low then 1 else 0) + (if x ∈ Aoe3 ∩ Low then 1 else 0) + (if x ∈ Aeo3 ∩ Low then 1 else 0) +
        (if x ∈ D ∩ Low then 1 else 0) ≤ if x ∈ Low then 1 else 0 := by
      have hne_even_odd (n : ℕ) (he : Even n) (h135 : n = 1 ∨ n = 3 ∨ n = 5) : False := by
        rcases h135 with rfl | rfl | rfl <;> exact absurd he (by decide)
      by_cases hxL : x ∈ Low
      · rw [if_pos hxL]
        by_cases hxA : x ∈ A
        · have hnb1 : x ∉ S_bee := fun h => by dsimp only [S_bee] at h; split_ifs at h; exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h).1; simp at h
          have hnb2 : x ∉ S_boe := fun h => by
            dsimp only [S_boe] at h; split_ifs at h
            · rcases mem_union.mp h with h1 | h1 <;> exact Finset.disjoint_left.mp oc.tc.hAB hxA (mem_filter.mp h1).1
            · simp at h
          rw [if_neg hnb1, if_neg hnb2]
          by_cases hpe : Even (G.dist p x) <;> by_cases hqe : Even (G.dist q x)
          · -- EE in A: only S_44, S_ep, S_eq, D cap Low possible
            have h1 : x ∉ S_spec := fun h => by
              simp only [S_spec, mem_union] at h
              rcases h with (h' | h') | h'
              · exact hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp h').2.1))
              · exact hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp h').2.1))
              · exact hne_even_odd _ hpe (Or.inr (Or.inr (mem_filter.mp h').2.1))
            have h2 : x ∉ S_14 := fun h => by dsimp only [S_14] at h; split_ifs at h; exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h).1).2.1) hpe; simp at h
            have h3 : x ∉ S_41 := fun h => by dsimp only [S_41] at h; split_ifs at h; exact (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_filter.mp h).1).2.2) hqe; simp at h
            have h4 : x ∉ A1 ∩ Low := fun h => hne_even_odd _ hpe (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.1)
            have h5 : x ∉ A2 ∩ Low := fun h => hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.1))
            have h6 : x ∉ Aoe3 ∩ Low := fun h => (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.1) hpe
            have h7 : x ∉ Aeo3 ∩ Low := fun h => (Nat.not_even_iff_odd.mpr (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.2) hqe
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
            by_cases hp2 : G.dist p x = 2 <;> by_cases hq2 : G.dist q x = 2
            · have ha : x ∉ S_44 := fun h => (mem_filter.mp h).2.1 hp2
              have hb' : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mpr ⟨hxA, hp2, hq2⟩); simp at h
              have hc' : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact (mem_filter.mp h).2.1 hp2; simp at h
              rw [if_neg ha, if_neg hb', if_neg hc']; split_ifs <;> decide
            · have ha : x ∉ S_44 := fun h => (mem_filter.mp h).2.1 hp2
              have hc' : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact (mem_filter.mp h).2.1 hp2; simp at h
              have hd' : x ∉ D ∩ Low := fun h => hq2 (mem_filter.mp (mem_inter.mp h).1).2.2
              rw [if_neg ha, if_neg hc', if_neg hd']; split_ifs <;> decide
            · have ha : x ∉ S_44 := fun h => (mem_filter.mp h).2.2 hq2
              have hb' : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hp2 (mem_filter.mp h).2; simp at h
              have hd' : x ∉ D ∩ Low := fun h => hp2 (mem_filter.mp (mem_inter.mp h).1).2.1
              rw [if_neg ha, if_neg hb', if_neg hd']; split_ifs <;> decide
            · have hb' : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hp2 (mem_filter.mp h).2; simp at h
              have hc' : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact hq2 (mem_filter.mp h).2.2; simp at h
              have hd' : x ∉ D ∩ Low := fun h => hp2 (mem_filter.mp (mem_inter.mp h).1).2.1
              rw [if_neg hb', if_neg hc', if_neg hd']; split_ifs <;> decide
          · -- EO in A: only S_41 and Aeo3 cap Low
            have h1 : x ∉ S_spec := fun h => by
              simp only [S_spec, mem_union] at h
              rcases h with (h' | h') | h'
              · exact hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp h').2.1))
              · exact hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp h').2.1))
              · exact hne_even_odd _ hpe (Or.inr (Or.inr (mem_filter.mp h').2.1))
            have h2 : x ∉ S_44 := fun h => hqe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.2
            have h3 : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hqe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.2; simp at h
            have h4 : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact hqe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.2; simp at h
            have h5 : x ∉ S_14 := fun h => by dsimp only [S_14] at h; split_ifs at h; exact hqe (mem_filter.mp (mem_filter.mp h).1).2.2; simp at h
            have h6 : x ∉ A1 ∩ Low := fun h => hne_even_odd _ hpe (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.1)
            have h7 : x ∉ A2 ∩ Low := fun h => hne_even_odd _ hpe (Or.inr (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.1))
            have h8 : x ∉ Aoe3 ∩ Low := fun h => hqe (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.2
            have h9 : x ∉ D ∩ Low := fun h => hqe (by rw [(mem_filter.mp (mem_inter.mp h).1).2.2]; exact even_two)
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9]
            by_cases h41 : x ∈ A41
            · have hn : x ∉ Aeo3 ∩ Low := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 h41
              rw [if_neg hn]; split_ifs <;> decide
            · have hn : x ∉ S_41 := fun h => by dsimp only [S_41] at h; split_ifs at h; exact h41 h; simp at h
              rw [if_neg hn]; split_ifs <;> decide
          · -- OE in A: only S_14 and Aoe3 cap Low
            have h1 : x ∉ S_spec := fun h => by
              simp only [S_spec, mem_union] at h
              rcases h with (h' | h') | h'
              · exact hne_even_odd _ hqe (Or.inr (Or.inl (mem_filter.mp h').2.2))
              · exact hne_even_odd _ hqe (Or.inr (Or.inr (mem_filter.mp h').2.2))
              · exact hne_even_odd _ hqe (Or.inr (Or.inl (mem_filter.mp h').2.2))
            have h2 : x ∉ S_44 := fun h => hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1
            have h3 : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1; simp at h
            have h4 : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1; simp at h
            have h5 : x ∉ S_41 := fun h => by dsimp only [S_41] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_filter.mp h).1).2.1; simp at h
            have h6 : x ∉ A1 ∩ Low := fun h => hne_even_odd _ hqe (Or.inr (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.2))
            have h7 : x ∉ A2 ∩ Low := fun h => hne_even_odd _ hqe (Or.inl (mem_filter.mp (mem_inter.mp h).1).2.2)
            have h8 : x ∉ Aeo3 ∩ Low := fun h => hpe (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.1
            have h9 : x ∉ D ∩ Low := fun h => hpe (by rw [(mem_filter.mp (mem_inter.mp h).1).2.1]; exact even_two)
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9]
            by_cases h14 : x ∈ A14
            · have hn : x ∉ Aoe3 ∩ Low := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 h14
              rw [if_neg hn]; split_ifs <;> decide
            · have hn : x ∉ S_14 := fun h => by dsimp only [S_14] at h; split_ifs at h; exact h14 h; simp at h
              rw [if_neg hn]; split_ifs <;> decide
          · -- OO in A: only S_spec, A1 cap Low, A2 cap Low
            have h2 : x ∉ S_44 := fun h => hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1
            have h3 : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1; simp at h
            have h4 : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.1; simp at h
            have h5 : x ∉ S_14 := fun h => by dsimp only [S_14] at h; split_ifs at h; exact hqe (mem_filter.mp (mem_filter.mp h).1).2.2; simp at h
            have h6 : x ∉ S_41 := fun h => by dsimp only [S_41] at h; split_ifs at h; exact hpe (mem_filter.mp (mem_filter.mp h).1).2.1; simp at h
            have h7 : x ∉ Aoe3 ∩ Low := fun h => hqe (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.2
            have h8 : x ∉ Aeo3 ∩ Low := fun h => hpe (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2.1
            have h9 : x ∉ D ∩ Low := fun h => hpe (by rw [(mem_filter.mp (mem_inter.mp h).1).2.1]; exact even_two)
            rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9]
            by_cases h13 : G.dist p x = 1 ∧ G.dist q x = 3
            · have ha : x ∉ S_spec := fun h => by
                simp only [S_spec, mem_union] at h
                rcases h with (h' | h') | h' <;> (have := (mem_filter.mp h').2.1; linarith only [this, h13.1])
              have hb' : x ∉ A2 ∩ Low := fun h => by have := (mem_filter.mp (mem_inter.mp h).1).2.1; linarith only [this, h13.1]
              rw [if_neg ha, if_neg hb']; split_ifs <;> decide
            · by_cases h31 : G.dist p x = 3 ∧ G.dist q x = 1
              · have ha : x ∉ S_spec := fun h => by
                  simp only [S_spec, mem_union] at h
                  rcases h with (h' | h') | h' <;> (have := (mem_filter.mp h').2.2; linarith only [this, h31.2])
                have hb' : x ∉ A1 ∩ Low := fun h => by have := (mem_filter.mp (mem_inter.mp h).1).2.1; linarith only [this, h31.1]
                rw [if_neg ha, if_neg hb']; split_ifs <;> decide
              · have ha : x ∉ A1 ∩ Low := fun h => h13 (mem_filter.mp (mem_inter.mp h).1).2
                have hb' : x ∉ A2 ∩ Low := fun h => h31 (mem_filter.mp (mem_inter.mp h).1).2
                rw [if_neg ha, if_neg hb']; split_ifs <;> decide
        · -- x not in A: only S_bee, S_boe possible (and they are disjoint!)
          have h1 : x ∉ S_spec := fun h => by simp only [S_spec, mem_union] at h; rcases h with (h' | h') | h' <;> exact hxA (mem_filter.mp h').1
          have h2 : x ∉ S_44 := fun h => hxA (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
          have h3 : x ∉ S_ep := fun h => by dsimp only [S_ep] at h; split_ifs at h; exact hxA (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1; simp at h
          have h4 : x ∉ S_eq := fun h => by dsimp only [S_eq] at h; split_ifs at h; exact hxA (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1; simp at h
          have h5 : x ∉ S_14 := fun h => by dsimp only [S_14] at h; split_ifs at h; exact hxA (mem_filter.mp (mem_filter.mp h).1).1; simp at h
          have h6 : x ∉ S_41 := fun h => by dsimp only [S_41] at h; split_ifs at h; exact hxA (mem_filter.mp (mem_filter.mp h).1).1; simp at h
          have h7 : x ∉ A1 ∩ Low := fun h => hxA (mem_filter.mp (mem_inter.mp h).1).1
          have h8 : x ∉ A2 ∩ Low := fun h => hxA (mem_filter.mp (mem_inter.mp h).1).1
          have h9 : x ∉ Aoe3 ∩ Low := fun h => hxA (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
          have h10 : x ∉ Aeo3 ∩ Low := fun h => hxA (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
          have h11 : x ∉ D ∩ Low := fun h => hxA (mem_filter.mp (mem_inter.mp h).1).1
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
          by_cases hbee : x ∈ S_bee
          · have hnb : x ∉ S_boe := fun h => by
              dsimp only [S_bee, S_boe] at hbee h; split_ifs at hbee h
              · rcases mem_union.mp h with h' | h'
                · exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h').2.1) (mem_filter.mp hbee).2.1
                · exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h').2.2) (mem_filter.mp hbee).2.2
              · simp at h
              · simp at hbee
              · simp at hbee
            rw [if_neg hnb]; split_ifs; decide
          · rw [if_neg hbee]; split_ifs <;> decide
      · rw [if_neg hxL]
        have hn (T : Finset V) (hTL : T ⊆ Low) : x ∉ T := fun h => hxL (hTL h)
        have h1 : x ∉ S_spec := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; left; left; left; left; left; exact hz))
        have h2 : x ∉ S_bee := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; left; left; left; left; right; exact hz))
        have h3 : x ∉ S_boe := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; left; left; left; right; exact hz))
        have h4 : x ∉ S_44 := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; left; left; right; exact hz))
        have h5 : x ∉ S_ep := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; left; right; exact hz))
        have h6 : x ∉ S_eq := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; left; right; exact hz))
        have h7 : x ∉ S_14 := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; left; right; exact hz))
        have h8 : x ∉ S_41 := hn _ (fun z hz => hsub_all (by simp only [mem_union]; left; left; left; left; left; right; exact hz))
        have h9 : x ∉ A1 ∩ Low := fun h => hxL (mem_inter.mp h).2
        have h10 : x ∉ A2 ∩ Low := fun h => hxL (mem_inter.mp h).2
        have h11 : x ∉ Aoe3 ∩ Low := fun h => hxL (mem_inter.mp h).2
        have h12 : x ∉ Aeo3 ∩ Low := fun h => hxL (mem_inter.mp h).2
        have h13 : x ∉ D ∩ Low := fun h => hxL (mem_inter.mp h).2
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13]
    have hsum_le := sum_le_sum (s := univ) (fun x _ => htag x)
    simp only [sum_add_distrib, sum_boole, Nat.cast_id] at hsum_le
    have hc_eq (S : Finset V) : (univ.filter (fun x => x ∈ S)).card = S.card := by
      congr 1; ext x; simp
    simp only [hc_eq] at hsum_le
    have hS_spec : S_spec.card = if A33.card = 1 ∨ L5p.card + L5q.card = 1 then 1 else 0 := by
      dsimp only [S_spec]
      rw [card_union_of_disjoint hd_A33L5p_L5q, card_union_of_disjoint hd_A33_L5p]
      split_ifs <;> omega
    have hS_bee : S_bee.card = if B.card ≤ k then bee else 0 := by dsimp only [S_bee]; split_ifs <;> simp [bee]
    have hS_boe : S_boe.card = if B.card < k then boe + beo else 0 := by
      dsimp only [S_boe]; split_ifs
      · have hd : Disjoint (pOE G p q B) (pEO G p q B) := by
          rw [Finset.disjoint_left]; intro x h1 h2; exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
        rw [card_union_of_disjoint hd]
      · simp
    have hS_ep : S_ep.card = if 0 < Aee_p.card ∧ A1.card + (Aee_rem.card - 1) + Aeo3.card + aoe + A33.card + L5p.card < k then Aee_p.card else 0 := by
      dsimp only [S_ep]; split_ifs <;> simp
    have hS_eq : S_eq.card = if 0 < Aee_q.card ∧ A2.card + (Aee_rem.card - 1) + Aoe3.card + aeo + A33.card + L5q.card < k then Aee_q.card else 0 := by
      dsimp only [S_eq]; split_ifs <;> simp
    have hS_14 : S_14.card = low_14 := by dsimp only [S_14, low_14, d3Low14]; split_ifs <;> simp
    have hS_41 : S_41.card = low_41 := by dsimp only [S_41, low_41, d3Low14]; split_ifs <;> simp
    have hLow1 : Low.card ≤ 1 := card_low_univ_le_one (G := G)
    dsimp only [low_fixed, low_B_special, low_ee, d3LowB, d3LowEe, S_44, lA1, lA2, lOE3, lEO3, lD]
    linarith only [hsum_le, hS_spec, hS_bee, hS_boe, hS_ep, hS_eq, hS_14, hS_41, hLow1]
  -- Double-counting edge bounds e(A1, D) and e(A2, D)!
  let min_du := max 1 (k - (A1.card + Aee_p.card + Aeo3.card + A14.card))
  let min_dv := max 1 (k - (A2.card + Aee_q.card + Aoe3.card + A41.card))
  let e1_lb := d3Elb A1.card lA1 min_du
  let e2_lb := d3Elb A2.card lA2 min_dv
  have hdu_ge (u : V) (hu : u ∈ A1) : (if u ∈ Low then 1 else min_du) ≤ (G.neighborFinset u ∩ D).card := by
    obtain ⟨d, hd, hud⟩ := hA1_has_D u hu
    have h1 : 1 ≤ (G.neighborFinset u ∩ D).card := card_pos.mpr ⟨d, mem_inter.mpr ⟨(G.mem_neighborFinset u d).mpr hud, hd⟩⟩
    split_ifs with huL
    · exact h1
    · have hhi : k ≤ G.degree u := by by_contra! h; exact huL (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hdeg := hdeg_A1 u hu
      have hA1_in : (A1 ∩ G.neighborFinset u).card ≤ A1.card - 1 := by
        have hsub : A1 ∩ G.neighborFinset u ⊆ A1.erase u := by
          intro w hw; exact mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp (mem_inter.mp hw).2).ne.symm, (mem_inter.mp hw).1⟩
        have := card_le_card hsub; have := card_erase_add_one hu; omega
      dsimp only [min_du]; omega
  have hdv_ge (v : V) (hv : v ∈ A2) : (if v ∈ Low then 1 else min_dv) ≤ (G.neighborFinset v ∩ D).card := by
    obtain ⟨d, hd, hvd⟩ := hA2_has_D v hv
    have h1 : 1 ≤ (G.neighborFinset v ∩ D).card := card_pos.mpr ⟨d, mem_inter.mpr ⟨(G.mem_neighborFinset v d).mpr hvd, hd⟩⟩
    split_ifs with hvL
    · exact h1
    · have hhi : k ≤ G.degree v := by by_contra! h; exact hvL (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hdeg := hdeg_A2 v hv
      have hA2_in : (A2 ∩ G.neighborFinset v).card ≤ A2.card - 1 := by
        have hsub : A2 ∩ G.neighborFinset v ⊆ A2.erase v := by
          intro w hw; exact mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (mem_inter.mp hw).2).ne.symm, (mem_inter.mp hw).1⟩
        have := card_le_card hsub; have := card_erase_add_one hv; omega
      dsimp only [min_dv]; omega
  have he1_lb_le : e1_lb ≤ edgeSum (G := G) D A1 := by
    rw [edgeSum_comm]; unfold edgeSum
    calc e1_lb = ∑ u ∈ A1, if u ∈ Low then 1 else min_du := by
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
          have h1 : (A1.filter (fun u => u ∈ Low)) = A1 ∩ Low := by ext u; simp
          have h2 : (A1.filter (fun u => u ∉ Low)).card + lA1 = A1.card := by
            have := card_filter_add_card_filter_not (s := A1) (p := fun u => u ∈ Low)
            rw [h1] at this; dsimp only [lA1]; exact Nat.add_comm _ _ ▸ this
          have h3 : (A1.filter (fun u => u ∉ Low)).card = A1.card - lA1 :=
            Nat.eq_sub_of_add_eq h2
          rw [h1, h3]; dsimp only [e1_lb, d3Elb, lA1]; exact Nat.add_comm _ _
      _ ≤ ∑ u ∈ A1, (G.neighborFinset u ∩ D).card := sum_le_sum hdu_ge
  have he2_lb_le : e2_lb ≤ edgeSum (G := G) D A2 := by
    rw [edgeSum_comm]; unfold edgeSum
    calc e2_lb = ∑ v ∈ A2, if v ∈ Low then 1 else min_dv := by
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
          have h1 : (A2.filter (fun v => v ∈ Low)) = A2 ∩ Low := by ext v; simp
          have h2 : (A2.filter (fun v => v ∉ Low)).card + lA2 = A2.card := by
            have := card_filter_add_card_filter_not (s := A2) (p := fun v => v ∈ Low)
            rw [h1] at this; dsimp only [lA2]; exact Nat.add_comm _ _ ▸ this
          have h3 : (A2.filter (fun v => v ∉ Low)).card = A2.card - lA2 :=
            Nat.eq_sub_of_add_eq h2
          rw [h1, h3]; dsimp only [e2_lb, d3Elb, lA2]; exact Nat.add_comm _ _
      _ ≤ ∑ v ∈ A2, (G.neighborFinset v ∩ D).card := sum_le_sum hdv_ge
  -- Also upper bound on sum x_d, sum y_d using w_in_D when A33.card = 1!
  let cap_x := min A1.card capX
  let cap_y := min A2.card capY
  have hxd_le (d : V) (hd : d ∈ D) : (G.neighborFinset d ∩ A1).card ≤ cap_x := by
    have h1 := hX_le_capX d hd; have h2 := hX_split d
    have h3 : (G.neighborFinset d ∩ A1).card ≤ A1.card := card_le_card inter_subset_right
    dsimp only [cap_x]; omega
  have hyd_le (d : V) (hd : d ∈ D) : (G.neighborFinset d ∩ A2).card ≤ cap_y := by
    have h1 := hY_le_capY d hd; have h2 := hY_split d
    have h3 : (G.neighborFinset d ∩ A2).card ≤ A2.card := card_le_card inter_subset_right
    dsimp only [cap_y]; omega
  let w_in_D := d3WinD A33.card Aee_rem.card Aeo3.card Aoe3.card
  let max_sum_x := d3MaxSum w_in_D A1.card capX D.card cap_x
  let max_sum_y := d3MaxSum w_in_D A2.card capY D.card cap_y
  have hsum_x_le : edgeSum (G := G) D A1 ≤ max_sum_x := by
    unfold edgeSum
    by_cases h33 : A33.card = 1
    · obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < A33.card)
      have hnb := hA33_nb_D w hw
      let Dw := D ∩ G.neighborFinset w
      have hDw_eq : Dw = G.neighborFinset w ∩ D := inter_comm _ _
      have hDw_ge : w_in_D ≤ Dw.card := by dsimp only [w_in_D, d3WinD]; rw [if_pos h33, hDw_eq]; omega
      have hDw_le : Dw.card ≤ D.card := card_le_card inter_subset_left
      have h1 : (∑ d ∈ D, (G.neighborFinset d ∩ A1).card) =
          (∑ d ∈ Dw, (G.neighborFinset d ∩ A1).card) + ∑ d ∈ D \ Dw, (G.neighborFinset d ∩ A1).card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset inter_subset_left]
      have h2 : (∑ d ∈ Dw, (G.neighborFinset d ∩ A1).card) ≤ Dw.card * min A1.card (capX - 1) := by
        calc _ ≤ ∑ _d ∈ Dw, min A1.card (capX - 1) := sum_le_sum fun d hd => by
              have hdD := (mem_inter.mp hd).1
              have hdw : G.Adj w d := (G.mem_neighborFinset w d).mp (mem_inter.mp hd).2
              have hw_in : 1 ≤ (G.neighborFinset d ∩ A33).card :=
                card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset d w).mpr hdw.symm, hw⟩⟩
              have := hX_le_capX d hdD; have := hX_split d
              have : (G.neighborFinset d ∩ A1).card ≤ A1.card := card_le_card inter_subset_right
              exact le_min this (by omega)
          _ = Dw.card * min A1.card (capX - 1) := by simp
      have h3 : (∑ d ∈ D \ Dw, (G.neighborFinset d ∩ A1).card) ≤ (D.card - Dw.card) * cap_x := by
        calc _ ≤ ∑ _d ∈ D \ Dw, cap_x := sum_le_sum fun d hd => hxd_le d (mem_sdiff.mp hd).1
          _ = (D \ Dw).card * cap_x := by simp
          _ = (D.card - Dw.card) * cap_x := by rw [card_sdiff_of_subset inter_subset_left]
      have hmono := sum_swap_le hDw_ge hDw_le (min_le_min_left A1.card (Nat.sub_le capX 1))
      dsimp only [max_sum_x, d3MaxSum]
      exact h1.le.trans ((Nat.add_le_add h2 h3).trans hmono)
    · have hw0 : w_in_D = 0 := by dsimp only [w_in_D, d3WinD]; rw [if_neg h33]
      dsimp only [max_sum_x, d3MaxSum]; rw [hw0, zero_mul, zero_add, Nat.sub_zero]
      calc _ ≤ ∑ _d ∈ D, cap_x := sum_le_sum hxd_le
        _ = D.card * cap_x := by simp
  have hsum_y_le : edgeSum (G := G) D A2 ≤ max_sum_y := by
    unfold edgeSum
    by_cases h33 : A33.card = 1
    · obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < A33.card)
      have hnb := hA33_nb_D w hw
      let Dw := D ∩ G.neighborFinset w
      have hDw_eq : Dw = G.neighborFinset w ∩ D := inter_comm _ _
      have hDw_ge : w_in_D ≤ Dw.card := by dsimp only [w_in_D, d3WinD]; rw [if_pos h33, hDw_eq]; omega
      have hDw_le : Dw.card ≤ D.card := card_le_card inter_subset_left
      have h1 : (∑ d ∈ D, (G.neighborFinset d ∩ A2).card) =
          (∑ d ∈ Dw, (G.neighborFinset d ∩ A2).card) + ∑ d ∈ D \ Dw, (G.neighborFinset d ∩ A2).card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset inter_subset_left]
      have h2 : (∑ d ∈ Dw, (G.neighborFinset d ∩ A2).card) ≤ Dw.card * min A2.card (capY - 1) := by
        calc _ ≤ ∑ _d ∈ Dw, min A2.card (capY - 1) := sum_le_sum fun d hd => by
              have hdD := (mem_inter.mp hd).1
              have hdw : G.Adj w d := (G.mem_neighborFinset w d).mp (mem_inter.mp hd).2
              have hw_in : 1 ≤ (G.neighborFinset d ∩ A33).card :=
                card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset d w).mpr hdw.symm, hw⟩⟩
              have := hY_le_capY d hdD; have := hY_split d
              have : (G.neighborFinset d ∩ A2).card ≤ A2.card := card_le_card inter_subset_right
              exact le_min this (by omega)
          _ = Dw.card * min A2.card (capY - 1) := by simp
      have h3 : (∑ d ∈ D \ Dw, (G.neighborFinset d ∩ A2).card) ≤ (D.card - Dw.card) * cap_y := by
        calc _ ≤ ∑ _d ∈ D \ Dw, cap_y := sum_le_sum fun d hd => hyd_le d (mem_sdiff.mp hd).1
          _ = (D \ Dw).card * cap_y := by simp
          _ = (D.card - Dw.card) * cap_y := by rw [card_sdiff_of_subset inter_subset_left]
      have hmono := sum_swap_le hDw_ge hDw_le (min_le_min_left A2.card (Nat.sub_le capY 1))
      dsimp only [max_sum_y, d3MaxSum]
      exact h1.le.trans ((Nat.add_le_add h2 h3).trans hmono)
    · have hw0 : w_in_D = 0 := by dsimp only [w_in_D, d3WinD]; rw [if_neg h33]
      dsimp only [max_sum_y, d3MaxSum]; rw [hw0, zero_mul, zero_add, Nat.sub_zero]
      calc _ ≤ ∑ _d ∈ D, cap_y := sum_le_sum hyd_le
        _ = D.card * cap_y := by simp
  -- Main bridge lemma: given d1 in D satisfying mode (0,1,2,3), dValid ... = true!
  let rem_low := 1 - low_fixed
  let rem_low_D := rem_low - lA1 - lA2 - lOE3 - lEO3
  have hlD_le : lD ≤ rem_low_D := by
    have haux : ∀ a b c d e f : ℕ, a + b + c + d + e + f ≤ 1 → f ≤ 1 - a - b - c - d - e := by
      intro a b c d e f h; clear * - h; omega
    exact haux low_fixed lA1 lA2 lOE3 lEO3 lD hlow_budget
  have hdValid_of (d1 : V) (hd1 : d1 ∈ D) (mode : ℕ)
      (hmode_hi : (mode ≤ 1 ∧ rem_low_D < D.card) ∨ rem_low_D = 0 → k ≤ G.degree d1)
      (hmode_minx : mode = 0 → rem_low_D < D.card → ∀ d ∈ D, k ≤ G.degree d → (G.neighborFinset d1 ∩ A1).card ≤ (G.neighborFinset d ∩ A1).card)
      (hmode_miny : mode = 1 → rem_low_D < D.card → ∀ d ∈ D, k ≤ G.degree d → (G.neighborFinset d1 ∩ A2).card ≤ (G.neighborFinset d ∩ A2).card)
      (hmode_t32 : mode = 2 → 1 ≤ (G.neighborFinset d1 ∩ A32).card)
      (hmode_t23 : mode = 3 → 1 ≤ (G.neighborFinset d1 ∩ A23).card) :
      dValid k A1.card A2.card boe beo bee A14.card Aoe3.card A41.card Aeo3.card A33.card Aee_p.card Aee_q.card D.card
        capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb mode = true :=
    d3_hdValid hc hb oc hyp1 hyq1 A1 A2 A33 D A14 A41 A23 A32 Low
      Aee_p.card Aee_q.card Aeo3.card Aoe3.card capX capY rem_low_D min_du min_dv e1_lb e2_lb
      (fun u hu => mem_filter.mp hu)
      (fun v hv => mem_filter.mp hv)
      (fun w hw => mem_filter.mp hw)
      (fun d hd => mem_filter.mp hd)
      (fun w hw => ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1).1, (mem_filter.mp hw).2⟩)
      (fun w hw => ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1).1, (mem_filter.mp hw).2⟩)
      (card_le_card (filter_subset _ _)) (card_le_card (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))
      hA14_type hA41_type
      (fun v => by simp only [Low, mem_filter, mem_univ, true_and]; rfl)
      hD_has_A1 hD_has_A2 hA1_has_D hA2_has_D hX_le_capX hY_le_capY hX_split hY_split
      hXset_sub_Ez hYset_sub_Eu hxd_le hyd_le
      (fun d hd => by have h := hdeg_D d hd; have hx := hX_split d; dsimp only [Xset, Yset] at h hx; clear * - h hx; omega)
      (fun u hu => by have h := hdeg_A1 u hu; clear * - h; omega)
      (fun v hv => by have h := hdeg_A2 v hv; clear * - h; omega)
      hdu_ge hdv_ge he1_lb_le he2_lb_le
      (fun d1 u1 z1 hd1 hu1 hz1 hdu hdz => by
        have h := (htriple_bd d1 u1 z1 hd1 hu1 hz1 hdu hdz).2.2
        rw [inter_comm (A1 \ _) _, inter_comm (A2 \ _) _]
        exact h)
      hlD_le (le_max_left 1 _) (le_max_left 1 _)
      d1 hd1 mode hmode_hi hmode_minx hmode_miny hmode_t32 hmode_t23
  -- Now instantiate mode 0, 1, 2, 3 and feed into d3_check_contra!
  have hd_m0 : dValid k A1.card A2.card boe beo bee A14.card Aoe3.card A41.card Aeo3.card A33.card Aee_p.card Aee_q.card D.card
      capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 0 = true := by
    by_cases hhi : rem_low_D < D.card
    · have hne : (D \ Low).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hsub : D ⊆ D ∩ Low := fun d hd => mem_inter.mpr ⟨hd, (sdiff_eq_empty_iff_subset.mp hemp) hd⟩
        have hle := card_le_card hsub; linarith only [hle, hlD_le, hhi]
      obtain ⟨d1, hd1, hminx⟩ := Finset.exists_min_image (D \ Low) (fun d => (G.neighborFinset d ∩ A1).card) hne
      have hd1D := (mem_sdiff.mp hd1).1
      have hd1hi : k ≤ G.degree d1 := by by_contra! h; exact (mem_sdiff.mp hd1).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact hdValid_of d1 hd1D 0 (fun _ => hd1hi)
        (fun _ _ d hd hdh => hminx d (mem_sdiff.mpr ⟨hd, fun hL => Nat.not_lt_of_ge hdh (mem_filter.mp hL).2⟩))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · obtain ⟨d1, hd1⟩ := hD_ne
      exact hdValid_of d1 hd1 0
        (fun h => by rcases h with ⟨_, hlt⟩ | h0; exact absurd hlt hhi; exact absurd (h0 ▸ hm_pos) hhi)
        (fun _ h => absurd h hhi) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hd_m1 : dValid k A1.card A2.card boe beo bee A14.card Aoe3.card A41.card Aeo3.card A33.card Aee_p.card Aee_q.card D.card
      capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 1 = true := by
    by_cases hhi : rem_low_D < D.card
    · have hne : (D \ Low).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hsub : D ⊆ D ∩ Low := fun d hd => mem_inter.mpr ⟨hd, (sdiff_eq_empty_iff_subset.mp hemp) hd⟩
        have hle := card_le_card hsub; linarith only [hle, hlD_le, hhi]
      obtain ⟨d1, hd1, hminy⟩ := Finset.exists_min_image (D \ Low) (fun d => (G.neighborFinset d ∩ A2).card) hne
      have hd1D := (mem_sdiff.mp hd1).1
      have hd1hi : k ≤ G.degree d1 := by by_contra! h; exact (mem_sdiff.mp hd1).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact hdValid_of d1 hd1D 1 (fun _ => hd1hi)
        (fun h => absurd h (by decide))
        (fun _ _ d hd hdh => hminy d (mem_sdiff.mpr ⟨hd, fun hL => Nat.not_lt_of_ge hdh (mem_filter.mp hL).2⟩))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · obtain ⟨d1, hd1⟩ := hD_ne
      exact hdValid_of d1 hd1 1
        (fun h => by rcases h with ⟨_, hlt⟩ | h0; exact absurd hlt hhi; exact absurd (h0 ▸ hm_pos) hhi)
        (fun h => absurd h (by decide)) (fun _ h => absurd h hhi) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hd_m2 : lOE3 < Aoe3.card ∧ A2.card + Aee_rem.card + aeo + (aoe - 1) + A33.card + (L5p.card + L5q.card) < k →
      dValid k A1.card A2.card boe beo bee A14.card Aoe3.card A41.card Aeo3.card A33.card Aee_p.card Aee_q.card D.card
        capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 2 = true := by
    rintro ⟨hlt, hdeg_lt⟩
    have hne : (Aoe3 \ Low).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hemp
      have hsub : Aoe3 ⊆ Aoe3 ∩ Low := fun w hw => mem_inter.mpr ⟨hw, (sdiff_eq_empty_iff_subset.mp hemp) hw⟩
      have hle := card_le_card hsub; linarith only [hle, hlt]
    obtain ⟨w, hw⟩ := hne
    have hw3 := (mem_sdiff.mp hw).1
    have hwhi : k ≤ G.degree w := by by_contra! h; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hhasD : ∃ d1 ∈ D, G.Adj w d1 := by
      by_contra! hnoD
      have hdg := hdeg_Aoe3_noD w hw3 hnoD; linarith only [hdg, hwhi, hdeg_lt]
    obtain ⟨d1, hd1, hwd1⟩ := hhasD
    have hw32 : w ∈ A32 := by
      have hdp := hwd1.diff_dist_adj (u := p); have hdq := hwd1.diff_dist_adj (u := q)
      have hd22 := (mem_filter.mp hd1).2
      have hp3 := hAoe3_ge3 w hw3
      have hqe := (mem_filter.mp (mem_sdiff.mp hw3).1).2.2
      obtain ⟨m, hm⟩ := hqe
      have hpos := (oc.tc.dist_pos_A hc (mem_filter.mp (mem_sdiff.mp hw3).1).1).2
      exact mem_filter.mpr ⟨hw3, by clear * - hdp hd22 hp3; omega, by clear * - hdq hd22 hm hpos; omega⟩
    exact hdValid_of d1 hd1 2
      (fun h => by
        rcases h with ⟨h1, _⟩ | h0
        · exact absurd h1 (by decide)
        · by_contra! hlt'; have hmem : d1 ∈ D ∩ Low := mem_inter.mpr ⟨hd1, mem_filter.mpr ⟨mem_univ _, hlt'⟩⟩
          have hpos := card_pos.mpr ⟨d1, hmem⟩; linarith only [hpos, hlD_le, h0])
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ => card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset d1 w).mpr hwd1.symm, hw32⟩⟩)
      (fun h => absurd h (by decide))
  have hd_m3 : lEO3 < Aeo3.card ∧ A1.card + Aee_rem.card + aoe + (aeo - 1) + A33.card + (L5p.card + L5q.card) < k →
      dValid k A1.card A2.card boe beo bee A14.card Aoe3.card A41.card Aeo3.card A33.card Aee_p.card Aee_q.card D.card
        capX capY rem_low_D lA1 lA2 min_du min_dv e1_lb e2_lb 3 = true := by
    rintro ⟨hlt, hdeg_lt⟩
    have hne : (Aeo3 \ Low).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hemp
      have hsub : Aeo3 ⊆ Aeo3 ∩ Low := fun w hw => mem_inter.mpr ⟨hw, (sdiff_eq_empty_iff_subset.mp hemp) hw⟩
      have hle := card_le_card hsub; linarith only [hle, hlt]
    obtain ⟨w, hw⟩ := hne
    have hw3 := (mem_sdiff.mp hw).1
    have hwhi : k ≤ G.degree w := by by_contra! h; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hhasD : ∃ d1 ∈ D, G.Adj w d1 := by
      by_contra! hnoD
      have hdg := hdeg_Aeo3_noD w hw3 hnoD; linarith only [hdg, hwhi, hdeg_lt]
    obtain ⟨d1, hd1, hwd1⟩ := hhasD
    have hw23 : w ∈ A23 := by
      have hdp := hwd1.diff_dist_adj (u := p); have hdq := hwd1.diff_dist_adj (u := q)
      have hd22 := (mem_filter.mp hd1).2
      have hq3 := hAeo3_ge3 w hw3
      have hpe := (mem_filter.mp (mem_sdiff.mp hw3).1).2.1
      obtain ⟨m, hm⟩ := hpe
      have hpos := (oc.tc.dist_pos_A hc (mem_filter.mp (mem_sdiff.mp hw3).1).1).1
      exact mem_filter.mpr ⟨hw3, by clear * - hdp hd22 hm hpos; omega, by clear * - hdq hd22 hq3; omega⟩
    exact hdValid_of d1 hd1 3
      (fun h => by
        rcases h with ⟨h1, _⟩ | h0
        · exact absurd h1 (by decide)
        · by_contra! hlt'; have hmem : d1 ∈ D ∩ Low := mem_inter.mpr ⟨hd1, mem_filter.mpr ⟨mem_univ _, hlt'⟩⟩
          have hpos := card_pos.mpr ⟨d1, hmem⟩; linarith only [hpos, hlD_le, h0])
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ => card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset d1 w).mpr hwd1.symm, hw23⟩⟩)
  -- Check high-deg D existence bound:
  have hD_hi_deg : D.card ≤ rem_low_D ∨ k ≤ min capX (A1.card + Aeo3.card + A33.card) + min capY (A2.card + Aoe3.card + A33.card) + (D.card - 1) := by
    by_cases hle : D.card ≤ rem_low_D
    · exact Or.inl hle
    · right
      have hne : (D \ Low).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hsub : D ⊆ D ∩ Low := fun d hd => mem_inter.mpr ⟨hd, (sdiff_eq_empty_iff_subset.mp hemp) hd⟩
        have hle' := card_le_card hsub; linarith only [hle, hle', hlD_le]
      obtain ⟨d, hd⟩ := hne
      have hdD := (mem_sdiff.mp hd).1
      have hdhi : k ≤ G.degree d := by by_contra! h; exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have h1 := hdeg_D d hdD; have h2 := hX_le_capX d hdD; have h3 := hY_le_capY d hdD
      have h4 := hX_split d; have h5 := hY_split d
      have h6 : (G.neighborFinset d ∩ A1).card ≤ A1.card := card_le_card inter_subset_right
      have h7 : (G.neighborFinset d ∩ A23).card ≤ Aeo3.card := (card_le_card inter_subset_right).trans (card_le_card (filter_subset _ _))
      have h8 : (G.neighborFinset d ∩ A33).card ≤ A33.card := card_le_card inter_subset_right
      have h9 : (G.neighborFinset d ∩ A2).card ≤ A2.card := card_le_card inter_subset_right
      have h10 : (G.neighborFinset d ∩ A32).card ≤ Aoe3.card := (card_le_card inter_subset_right).trans (card_le_card (filter_subset _ _))
      have hx_min : (Xset d).card ≤ min capX (A1.card + Aeo3.card + A33.card) :=
        le_min h2 (by linarith only [h4, h6, h7, h8])
      have hy_min : (Yset d).card ≤ min capY (A2.card + Aoe3.card + A33.card) :=
        le_min h3 (by linarith only [h5, h9, h10, h8])
      linarith only [hdhi, h1, hx_min, hy_min]
  have hA33_nb_ge3 : A33.card = 1 → 3 ≤ aee + Aeo3.card + Aoe3.card := by
    intro h33
    obtain ⟨w, hw⟩ := card_pos.mp (by linarith only [h33] : 0 < A33.card)
    have h1 := hA33_nb_D w hw
    have h2 : (G.neighborFinset w ∩ D).card ≤ D.card := card_le_card inter_subset_right
    clear * - h1 h2 hAee_rem_card hm_le_aee; omega
  have hcap_ge1_x : 1 ≤ min A1.card capX := by
    obtain ⟨d, hd⟩ := hD_ne
    obtain ⟨u, hu, hdu⟩ := hD_has_A1 d hd
    have h1 : 1 ≤ (G.neighborFinset d ∩ A1).card :=
      card_pos.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset d u).mpr hdu, hu⟩⟩
    exact h1.trans (hxd_le d hd)
  have hcap_ge1_y : 1 ≤ min A2.card capY := by
    obtain ⟨d, hd⟩ := hD_ne
    obtain ⟨v, hv, hdv⟩ := hD_has_A2 d hd
    have h1 : 1 ≤ (G.neighborFinset d ∩ A2).card :=
      card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr hdv, hv⟩⟩
    exact h1.trans (hyd_le d hd)
  have hlOE3_le : lOE3 ≤ Aoe3.card := card_le_card inter_subset_left
  have hlEO3_le : lEO3 ≤ Aeo3.card := card_le_card inter_subset_left
  exact d3_check_contra k sp sq s1 s2 aee bee aeo aoe boe beo A1.card A2.card A33.card L5p.card L5q.card B.card
    A14.card Aoe3.card A41.card Aeo3.card D.card Aee_rem.card Aee_p.card Aee_q.card Aee_44.card lA1 lA2 lOE3 lEO3
    hk hk_le11 (hm_pos.trans hm_le_aee) hST hspec_le1
    (by clear * - hbp_bd hA13_card; dsimp only [s1, aoe]; omega)
    (by clear * - hbq_bd hA31_card; dsimp only [s2, aeo]; omega)
    (by clear * - hq_bd; dsimp only [sq, aee, bee, aoe, boe]; omega)
    (by clear * - hp_bd; dsimp only [sp, aee, bee, aeo, beo]; omega)
    (by have hB0c : (pOO G p q B).card = 0 := by rw [hB0, card_empty]
        clear * - hBcard hB0c; dsimp only [boe, beo, bee]; omega)
    (by clear * - hAoe3_card hA14_le; omega)
    (by clear * - hAeo3_card hA41_le; omega)
    hcover3 hm_pos
    (by clear * - hAee_rem_card hm_le_aee; omega)
    hAee_rem_split.symm hL5_nb_ge3 hA33_nb_ge3 hcap_ge1_x hcap_ge1_y
    (by clear * - hlow_budget; dsimp only [low_fixed, low_B_special, low_ee, low_14, low_41] at hlow_budget; omega)
    hlOE3_le hlEO3_le (he1_lb_le.trans hsum_x_le) (he2_lb_le.trans hsum_y_le) hD_hi_deg
    hd_m0 hd_m1 hd_m2 hd_m3

private lemma branch_3A (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hk : 7 ≤ G.secondSmallestDegree)
    (hbig : 3 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    (hmin : 3 ≤ G.minDegree)
    (hfloor : 4 * G.secondSmallestDegree ≤ Fintype.card V + 5)
    {A B : Finset V} {p q xp xq yp yq : V}
    (oc : OrientedCut G A B p q xp xq yp yq)
    (hB0 : pOO G p q B = ∅) : False := by
  classical
  have hyp_qe : Even (G.dist q yp) := by
    by_contra h
    have hmem : yp ∈ pOO G p q B := mem_filter.mpr ⟨oc.hypB, oc.hyp_o, Nat.not_even_iff_odd.mp h⟩
    rw [hB0] at hmem; simp at hmem
  have hyq_pe : Even (G.dist p yq) := by
    by_contra h
    have hmem : yq ∈ pOO G p q B := mem_filter.mpr ⟨oc.hyqB, Nat.not_even_iff_odd.mp h, oc.hyq_o⟩
    rw [hB0] at hmem; simp at hmem
  by_cases hyp3 : fval G p q yp ≤ -3
  · exact branch_3A_fval_le3 hc hb hbig oc hB0 hyp3
  · by_cases hyq3 : 3 ≤ fval G p q yq
    · have hB0' : pOO G q p B = ∅ := by
        ext u; rw [← hB0]; simp only [pOO, mem_filter]
        exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
      have hyq3' : fval G q p yq ≤ -3 := by unfold fval at hyq3 ⊢; omega
      exact branch_3A_fval_le3 hc hb hbig oc.flipPQ hB0' hyq3'
    · have hyp1 : fval G p q yp = -1 := by
        obtain ⟨m1, hm1⟩ := oc.hyp_o; obtain ⟨m2, hm2⟩ := hyp_qe
        unfold fval at hyp3 ⊢; have := oc.hyp0; unfold fval at this; omega
      have hyq1 : fval G p q yq = 1 := by
        obtain ⟨m1, hm1⟩ := hyq_pe; obtain ⟨m2, hm2⟩ := oc.hyq_o
        unfold fval at hyq3 ⊢; have := oc.hyq0; unfold fval at this; omega
      -- Construct bp = B(1,2) and bq = B(2,1)
      obtain ⟨bp, hbpB, hpbp⟩ := oc.tc.hp_adjB
      have hbp_p1 : G.dist p bp = 1 := dist_eq_one_iff_adj.mpr hpbp
      have hbp_qe : Even (G.dist q bp) := by
        by_contra h
        have hmem : bp ∈ pOO G p q B := mem_filter.mpr ⟨hbpB, by rw [hbp_p1]; exact odd_one, Nat.not_even_iff_odd.mp h⟩
        rw [hB0] at hmem; simp at hmem
      have hbp_q2 : G.dist q bp = 2 := by
        have hge := oc.hBpo bp hbpB (by rw [hbp_p1]; exact odd_one)
        have hpos := (oc.tc.swap.dist_pos_A hc hbpB).2
        unfold fval at hge hyp1; obtain ⟨m, hm⟩ := hbp_qe; omega
      obtain ⟨bq, hbqB, hqbq⟩ := oc.tc.hq_adjB
      have hbq_q1 : G.dist q bq = 1 := dist_eq_one_iff_adj.mpr hqbq
      have hbq_pe : Even (G.dist p bq) := by
        by_contra h
        have hmem : bq ∈ pOO G p q B := mem_filter.mpr ⟨hbqB, Nat.not_even_iff_odd.mp h, by rw [hbq_q1]; exact odd_one⟩
        rw [hB0] at hmem; simp at hmem
      have hbq_p2 : G.dist p bq = 2 := by
        have hle := oc.hBqo bq hbqB (by rw [hbq_q1]; exact odd_one)
        have hpos := (oc.tc.swap.dist_pos_A hc hbqB).1
        unfold fval at hle hyq1; obtain ⟨m, hm⟩ := hbq_pe; omega
      have hpq_le3 : G.dist p q ≤ 3 := by
        have htri := hc.dist_triangle (u := p) (v := bp) (w := q)
        rw [SimpleGraph.dist_comm (u := bp) (v := q)] at htri; omega
      have hpq_ge2 : 2 ≤ G.dist p q := by
        have htri1 := hc.dist_triangle (u := p) (v := q) (w := xp)
        have htri2 := hc.dist_triangle (u := q) (v := p) (w := xp)
        rw [SimpleGraph.dist_comm (u := q) (v := p)] at htri2
        have hS1 := oc.hS1; unfold fval at hS1 hyq1; omega
      have h23 : G.dist p q = 2 ∨ G.dist p q = 3 := by omega
      rcases h23 with hpq2 | hpq3
      · exact branch_3A_d2 hc hb hk hfloor oc hB0 bp bq hbpB ⟨hbp_p1, hbp_q2⟩ hbqB ⟨hbq_p2, hbq_q1⟩ hpq2
      · exact branch_3A_d3 hc hb hk hmin hfloor oc hB0 hyp1 hyq1 bp bq hbpB ⟨hbp_p1, hbp_q2⟩ hbqB ⟨hbq_p2, hbq_q1⟩ hpq3

end Branch3A

end Graph189TwoCutH3

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H3 := by
  intro V _ _ _ G _ hc hb hk hbig hfloor hmin hconn
  exfalso
  obtain ⟨A, B, p, q, tc⟩ := Graph189TwoCutH3.exists_two_cut hc hconn (by omega)
  obtain ⟨A', B', xp, xq, yp, yq, oc⟩ := Graph189TwoCutH3.sign_trichotomy hc hb hbig tc
  by_cases hB : (Graph189TwoCutH3.pOO G p q B').Nonempty
  · exact Graph189TwoCutH3.branch_3B hc hb hk hmin hfloor oc hB
  · exact Graph189TwoCutH3.branch_3A hc hb hk hbig hmin hfloor oc (Finset.not_nonempty_iff_eq_empty.mp hB)
