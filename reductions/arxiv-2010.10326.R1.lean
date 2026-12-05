import OMAStatements.S_arxiv_2010_10326

-- Reduction arxiv-2010.10326.R1 of Conjecture 14 of Sedlar and Skrekovski
-- Settles all trees (cyclomatic number 0, i.e., |E(G)| = n - 1, including n = 1) directly in main
-- by proving the Kelenc-Tratnik-Yero equivalence ResolvesVertices G S <-> ResolvesEdges G S for
-- every tree on n >= 3 vertices, hence metricDim G = edgeMetricDim G. Splits the remaining
-- connected graphs with cyclomatic number >= 1 into unicyclic graphs (H1, c(G) = 1, proved by
-- Sedlar and Skrekovski 2021/2022) and graphs with cyclomatic number >= 2 (H2, the open core).

namespace OMA.R_arxiv_2010_10326_R1

open SimpleGraph
open OMA.S_arxiv_2010_10326

private lemma edgeDist_eq_min {n : ℕ} (G : SimpleGraph (Fin n)) (s u v : Fin n) :
    edgeDist G s s(u, v) = min (G.dist s u) (G.dist s v) := by
  have hset : {k : ℕ | ∃ x ∈ s(u, v), G.dist s x = k} = {G.dist s u, G.dist s v} := by
    ext k
    simp only [Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨v, Or.inr rfl, rfl⟩
  unfold edgeDist
  rw [hset]
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · exact Nat.sInf_le (by simp)
    · exact Nat.sInf_le (by simp)
  · apply le_csInf
    · exact ⟨G.dist s u, by simp⟩
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _

private lemma isPath_of_length_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (p : G.Walk u v) (hlen : p.length = G.dist u v) : p.IsPath := by
  have hle : p.length ≤ p.bypass.length := by
    rw [hlen]
    exact SimpleGraph.dist_le p.bypass
  have heq : p.bypass = p := Walk.bypass_eq_self_of_length_le_length_bypass p hle
  rw [← heq]
  exact p.bypass_isPath

private lemma not_two_closer_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    (s v a b : Fin n) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (ha : G.dist s a + 1 = G.dist s v) (hb : G.dist s b + 1 = G.dist s v) : False := by
  obtain ⟨qa, hqa_len⟩ := hT.connected.exists_walk_length_eq_dist s a
  obtain ⟨qb, hqb_len⟩ := hT.connected.exists_walk_length_eq_dist s b
  let pa : G.Walk s v := qa.concat hva.symm
  let pb : G.Walk s v := qb.concat hvb.symm
  have hpa_len : pa.length = G.dist s v := by
    simp only [pa, Walk.length_concat, hqa_len, ha]
  have hpb_len : pb.length = G.dist s v := by
    simp only [pb, Walk.length_concat, hqb_len, hb]
  have hpa_path : pa.IsPath := isPath_of_length_eq_dist pa hpa_len
  have hpb_path : pb.IsPath := isPath_of_length_eq_dist pb hpb_len
  have hpeq : pa = pb := (hT.existsUnique_path s v).unique hpa_path hpb_path
  have hrev : pa.reverse = pb.reverse := congrArg Walk.reverse hpeq
  have hra : pa.reverse = Walk.cons hva qa.reverse := by
    simp only [pa, Walk.reverse_concat]
  have hrb : pb.reverse = Walk.cons hvb qb.reverse := by
    simp only [pb, Walk.reverse_concat]
  rw [hra, hrb] at hrev
  have hget := congrArg (fun w => w.getVert 1) hrev
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget
  exact hab hget

private lemma v_shape_of_step_one_no_local_max (f : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ i, i < k → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)
    (hnomax : ∀ i, 0 < i → i < k → ¬ (f i = f (i - 1) + 1 ∧ f i = f (i + 1) + 1)) :
    ∃ j ≤ k, ∀ i ≤ k, f i = f j + Nat.dist i j := by
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range (k + 1)) f hne
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
  have hmin : ∀ i ≤ k, f j ≤ f i := fun i hi =>
    hjmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hup : ∀ t, j + t ≤ k → f (j + t) = f j + t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      match t with
      | 0 => simp
      | 1 =>
        have hs := hstep j (by omega)
        have hle := hmin (j + 1) (by omega)
        omega
      | t + 2 =>
        have h1 := ih (t + 1) (by omega) (by omega)
        have h0 := ih t (by omega) (by omega)
        have hs := hstep (j + (t + 1)) (by omega)
        have hnm := hnomax (j + (t + 1)) (by omega) (by omega)
        have hsub : j + (t + 1) - 1 = j + t := by omega
        have hadd : j + (t + 1) + 1 = j + (t + 2) := by omega
        rw [hsub, hadd] at hnm
        rw [hadd] at hs
        omega
  have hdown : ∀ t, t ≤ j → f (j - t) = f j + t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      match t with
      | 0 => simp
      | 1 =>
        have hs := hstep (j - 1) (by omega)
        have hadd : j - 1 + 1 = j := by omega
        rw [hadd] at hs
        have hle := hmin (j - 1) (by omega)
        omega
      | t + 2 =>
        have h1 := ih (t + 1) (by omega) (by omega)
        have h0 := ih t (by omega) (by omega)
        have hs := hstep (j - (t + 2)) (by omega)
        have hnm := hnomax (j - (t + 1)) (by omega) (by omega)
        have hsub : j - (t + 1) - 1 = j - (t + 2) := by omega
        have hadd1 : j - (t + 2) + 1 = j - (t + 1) := by omega
        have hadd2 : j - (t + 1) + 1 = j - t := by omega
        rw [hsub, hadd2] at hnm
        rw [hadd1] at hs
        omega
  refine ⟨j, hjk, fun i hi => ?_⟩
  by_cases hij : j ≤ i
  · have h := hup (i - j) (by omega)
    have hadd : j + (i - j) = i := by omega
    rw [hadd] at h
    rw [h, Nat.dist_eq_sub_of_le_right hij]
  · have h := hdown (j - i) (by omega)
    have hsub : j - (j - i) = i := by omega
    rw [hsub] at h
    rw [h, Nat.dist_eq_sub_of_le (by omega)]

private lemma tree_dist_along_path {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    {u w : Fin n} (p : G.Walk u w) (hp : p.IsPath) (s : Fin n) :
    ∃ j ≤ p.length, ∀ i ≤ p.length,
      G.dist s (p.getVert i) = G.dist s (p.getVert j) + Nat.dist i j := by
  apply v_shape_of_step_one_no_local_max (fun i => G.dist s (p.getVert i)) p.length
  · intro i hi
    exact (hT.dist_eq_dist_add_one_of_adj s (p.adj_getVert_succ hi)).symm
  · intro i hi0 hik ⟨h1, h2⟩
    have hva : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have hadj := p.adj_getVert_succ (show i - 1 < p.length by omega)
      have hadd : i - 1 + 1 = i := by omega
      rw [hadd] at hadj
      exact hadj.symm
    have hvb : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hik
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro heq
      have hnodup := hp.support_nodup
      have hlen : p.support.length = p.length + 1 := Walk.length_support p
      have h1' : p.support[i - 1]'(by omega) = p.getVert (i - 1) :=
        Walk.getVert_eq_support_getElem p (by omega) |>.symm
      have h2' : p.support[i + 1]'(by omega) = p.getVert (i + 1) :=
        Walk.getVert_eq_support_getElem p (by omega) |>.symm
      have hind := (List.Nodup.getElem_inj_iff hnodup).mp (h1'.trans (heq.trans h2'.symm))
      omega
    exact not_two_closer_neighbors hT s (p.getVert i) (p.getVert (i - 1)) (p.getVert (i + 1))
      hva hvb hne h1.symm h2.symm

private lemma tree_resolvesVertices_imp_resolvesEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (hT : G.IsTree) (S : Finset (Fin n)) (hV : ResolvesVertices G S) :
    ResolvesEdges G S := by
  intro e he f hf hdist
  induction e using Sym2.ind with
  | _ u v =>
    induction f using Sym2.ind with
    | _ x y =>
      have huv : G.Adj u v := he
      have hxy : G.Adj x y := hf
      have hmin : ∀ s ∈ S, min (G.dist s u) (G.dist s v) = min (G.dist s x) (G.dist s y) := by
        intro s hs
        have h := hdist s hs
        rwa [edgeDist_eq_min, edgeDist_eq_min] at h
      -- Case 1: e and f share a vertex.
      by_cases hshare : u = x ∨ u = y ∨ v = x ∨ v = y
      · -- Helper for two edges sharing a common endpoint c: s(c, a) and s(c, b).
        have hshared : ∀ (c a b : Fin n), G.Adj c a → G.Adj c b →
            (∀ s ∈ S, min (G.dist s c) (G.dist s a) = min (G.dist s c) (G.dist s b)) →
            a = b := by
          intro c a b hca hcb hmeq
          by_contra hab
          let p : G.Walk a b := Walk.cons hca.symm (Walk.cons hcb Walk.nil)
          have hp : p.IsPath := by
            rw [Walk.isPath_def]
            simp [p, G.ne_of_adj hca.symm, G.ne_of_adj hcb, hab]
          have heq_ab : ∀ s ∈ S, G.dist s a = G.dist s b := by
            intro s hs
            obtain ⟨j, hj2, hdj⟩ := tree_dist_along_path hT p hp s
            have hlen : p.length = 2 := rfl
            rw [hlen] at hj2 hdj
            have ha0 := hdj 0 (by omega)
            have hc1 := hdj 1 (by omega)
            have hb2 := hdj 2 (by omega)
            simp only [p, Walk.getVert_zero, Walk.getVert_cons_succ] at ha0 hc1 hb2
            have hm := hmeq s hs
            rw [ha0, hc1, hb2] at hm
            rw [ha0, hb2]
            have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hjcases with rfl | rfl | rfl <;> simp [Nat.dist] at hm ⊢
          exact hab (hV a b heq_ab)
        rcases hshare with rfl | rfl | rfl | rfl
        · have := hshared u v y huv hxy hmin
          rw [this]
        · have hmin' : ∀ s ∈ S, min (G.dist s u) (G.dist s v) = min (G.dist s u) (G.dist s x) := by
            intro s hs; rw [hmin s hs, min_comm]
          have := hshared u v x huv hxy.symm hmin'
          rw [this, Sym2.eq_swap]
        · have hmin' : ∀ s ∈ S, min (G.dist s v) (G.dist s u) = min (G.dist s v) (G.dist s y) := by
            intro s hs; rw [min_comm (G.dist s v), hmin s hs]
          have := hshared v u y huv.symm hxy hmin'
          rw [this, Sym2.eq_swap]
        · have hmin' : ∀ s ∈ S, min (G.dist s v) (G.dist s u) = min (G.dist s v) (G.dist s x) := by
            intro s hs; rw [min_comm (G.dist s v), hmin s hs, min_comm]
          have := hshared v u x huv.symm hxy.symm hmin'
          rw [this]
      · -- Case 2: e and f are vertex-disjoint.
        push Not at hshare
        rcases hshare with ⟨hux, huy, hvx, hvy⟩
        -- Orient (u', v') for e and (x', y') for f so the unique path u' -> y' has length >= 3,
        -- starts with u' - v', and ends with x' - y'.
        have hdisj_contra : ∀ (u' v' x' y' : Fin n),
            G.Adj u' v' → G.Adj x' y' →
            v' ≠ x' →
            G.dist u' x' = G.dist v' x' + 1 →
            G.dist v' y' = G.dist v' x' + 1 →
            (∀ s ∈ S, min (G.dist s u') (G.dist s v') = min (G.dist s x') (G.dist s y')) →
            False := by
          intro u' v' x' y' huv' hxy' hvx' hdux hdvy hmeq
          obtain ⟨q, hq_len⟩ := hT.connected.exists_walk_length_eq_dist v' x'
          have hq_path : q.IsPath := isPath_of_length_eq_dist q hq_len
          let q1 : G.Walk u' x' := Walk.cons huv' q
          have hq1_len : q1.length = G.dist u' x' := by
            simp only [q1, Walk.length_cons, hq_len, hdux]
          have hq1_path : q1.IsPath := isPath_of_length_eq_dist q1 hq1_len
          have hu'_not_mem : u' ∉ q.support := by
            have hnd := hq1_path.support_nodup
            simp only [q1, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          let q2 : G.Walk v' y' := q.concat hxy'
          have hq2_len : q2.length = G.dist v' y' := by
            simp only [q2, Walk.length_concat, hq_len, hdvy]
          have hq2_path : q2.IsPath := isPath_of_length_eq_dist q2 hq2_len
          have hy'_not_mem : y' ∉ q.support := by
            have hnd := hq2_path.reverse.support_nodup
            simp only [q2, Walk.reverse_concat, Walk.support_cons, List.nodup_cons,
              Walk.support_reverse, List.mem_reverse] at hnd
            exact hnd.1
          have hu'y' : u' ≠ y' := by
            intro heq
            subst heq
            have h1 := hq1_len
            have h2 := hq2_len
            have hsym : G.dist u' x' = G.dist x' u' := SimpleGraph.dist_comm
            have hle : G.dist v' u' ≤ 1 := by
              have : G.dist v' u' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv'.symm
              omega
            have hge : 1 ≤ G.dist v' x' := by
              have hne0 : G.dist v' x' ≠ 0 := by
                intro h0
                exact hvx' ((hT.connected.dist_eq_zero_iff).mp h0)
              omega
            omega
          let p : G.Walk u' y' := Walk.cons huv' q2
          have hp_path : p.IsPath := by
            rw [Walk.isPath_def]
            have hq2_nd := hq2_path.support_nodup
            simp only [p, Walk.support_cons, List.nodup_cons]
            refine ⟨?_, hq2_nd⟩
            simp only [q2, Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (hmem | rfl)
            · exact hu'_not_mem hmem
            · exact hu'y' rfl
          have hp_len : p.length = q.length + 2 := by
            simp only [p, q2, Walk.length_cons, Walk.length_concat]
          have hq_pos : 1 ≤ q.length := by
            have hne0 : G.dist v' x' ≠ 0 := fun h0 =>
              hvx' ((hT.connected.dist_eq_zero_iff).mp h0)
            omega
          have hp_v : p.getVert 1 = v' := by
            simp only [p, Walk.getVert_cons_succ, Walk.getVert_zero]
          have hp_x : p.getVert (q.length + 1) = x' := by
            simp only [p, Walk.getVert_cons_succ]
            have hget : (q.concat hxy').getVert q.length = q.getVert q.length := by
              rw [Walk.concat_eq_append, Walk.getVert_append]
              simp
            rw [hget, Walk.getVert_length]
          have hp_y : p.getVert (q.length + 2) = y' := by
            rw [← hp_len, Walk.getVert_length]
          have hdist_vx : ∀ s ∈ S, G.dist s v' = G.dist s x' := by
            intro s hs
            obtain ⟨j, hjp, hdj⟩ := tree_dist_along_path hT p hp_path s
            rw [hp_len] at hjp hdj
            have h0 := hdj 0 (by omega)
            have h1 := hdj 1 (by omega)
            have hx := hdj (q.length + 1) (by omega)
            have hy := hdj (q.length + 2) (by omega)
            rw [Walk.getVert_zero] at h0
            rw [hp_v] at h1
            rw [hp_x] at hx
            rw [hp_y] at hy
            have hm := hmeq s hs
            rw [h0, h1, hx, hy] at hm
            rw [h1, hx]
            by_cases hj0 : j = 0
            · subst hj0
              simp only [Nat.dist_self, Nat.add_zero, Nat.dist_zero_right] at hm
              omega
            · by_cases hjk : j = q.length + 2
              · subst hjk
                simp only [Nat.dist_self, Nat.add_zero,
                  Nat.dist_eq_sub_of_le (show 0 ≤ q.length + 2 by omega),
                  Nat.dist_eq_sub_of_le (show 1 ≤ q.length + 2 by omega),
                  Nat.dist_eq_sub_of_le (show q.length + 1 ≤ q.length + 2 by omega)] at hm
                omega
              · have hj1 : 1 ≤ j := by omega
                have hj2 : j ≤ q.length + 1 := by omega
                have d0 : Nat.dist 0 j = j := by rw [Nat.dist_zero_left]
                have d1 : Nat.dist 1 j = j - 1 := by rw [Nat.dist_eq_sub_of_le hj1]
                have dx : Nat.dist (q.length + 1) j = q.length + 1 - j := by
                  rw [Nat.dist_eq_sub_of_le_right hj2]
                have dy : Nat.dist (q.length + 2) j = q.length + 2 - j := by
                  rw [Nat.dist_eq_sub_of_le_right (by omega)]
                rw [d0, d1, dx, dy] at hm
                rw [d1, dx]
                omega
          exact hvx' (hV v' x' hdist_vx)
        -- Now choose orientations of (u, v) and (x, y) using IsTree.dist_eq_dist_add_one_of_adj.
        have hstep1 := hT.dist_eq_dist_add_one_of_adj x huv
        rcases hstep1 with h1 | h1
        · -- dist x u = dist x v + 1, so dist u x = dist v x + 1
          have hdux : G.dist u x = G.dist v x + 1 := by
            rw [SimpleGraph.dist_comm (u := u) (v := x), SimpleGraph.dist_comm (u := v) (v := x)]
            exact h1
          have hstep2 := hT.dist_eq_dist_add_one_of_adj v hxy
          rcases hstep2 with h2 | h2
          · -- dist v x = dist v y + 1: orient f as (y, x) and check dist u y = dist v y + 1!
            have hduy : G.dist u y = G.dist v y + 1 := by
              have hstep3 := hT.dist_eq_dist_add_one_of_adj y huv
              rcases hstep3 with h3 | h3
              · rw [SimpleGraph.dist_comm (u := u) (v := y), SimpleGraph.dist_comm (u := v) (v := y)]
                exact h3
              · have htri : G.dist u x ≤ G.dist u y + G.dist y x := hT.connected.dist_triangle
                have hdyx : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
                rw [SimpleGraph.dist_comm (u := y) (v := v), SimpleGraph.dist_comm (u := y) (v := u)] at h3
                omega
            exact absurd (hdisj_contra u v y x huv hxy.symm hvy hduy h2
              (fun s hs => by rw [hmin s hs, min_comm])) False.elim
          · exact absurd (hdisj_contra u v x y huv hxy hvx hdux h2 hmin) False.elim
        · -- dist x v = dist x u + 1, so dist v x = dist u x + 1
          have hdvx : G.dist v x = G.dist u x + 1 := by
            rw [SimpleGraph.dist_comm (u := v) (v := x), SimpleGraph.dist_comm (u := u) (v := x)]
            exact h1
          have hstep2 := hT.dist_eq_dist_add_one_of_adj u hxy
          rcases hstep2 with h2 | h2
          · -- dist u x = dist u y + 1: orient e as (v, u) and f as (y, x)
            have hdvy : G.dist v y = G.dist u y + 1 := by
              have hstep3 := hT.dist_eq_dist_add_one_of_adj y huv
              rcases hstep3 with h3 | h3
              · have htri : G.dist v x ≤ G.dist v y + G.dist y x := hT.connected.dist_triangle
                have hdyx : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
                rw [SimpleGraph.dist_comm (u := y) (v := u), SimpleGraph.dist_comm (u := y) (v := v)] at h3
                omega
              · rw [SimpleGraph.dist_comm (u := v) (v := y), SimpleGraph.dist_comm (u := u) (v := y)]
                exact h3
            exact absurd (hdisj_contra v u y x huv.symm hxy.symm huy hdvy h2
              (fun s hs => by rw [min_comm (G.dist s v), hmin s hs, min_comm])) False.elim
          · exact absurd (hdisj_contra v u x y huv.symm hxy hux hdvx h2
              (fun s hs => by rw [min_comm (G.dist s v), hmin s hs])) False.elim

private lemma tree_resolvesEdges_imp_resolvesVertices {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn3 : 3 ≤ n) (hT : G.IsTree) (S : Finset (Fin n))
    (hE : ResolvesEdges G S) : ResolvesVertices G S := by
  have hcard_edges : G.edgeFinset.card = n - 1 := by
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge2 : 1 < G.edgeFinset.card := by omega
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hge2
    have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
    have hf' : f ∈ G.edgeSet := mem_edgeFinset.mp hf
    exact hef (hE e he' f hf' (fun s hs => by rw [hemp] at hs; exact absurd hs (Finset.notMem_empty s)))
  intro u w hdist
  by_contra huw
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist u w
  have hp_path : p.IsPath := isPath_of_length_eq_dist p hp_len
  have hp_pos : 1 ≤ p.length := by
    have hne0 : G.dist u w ≠ 0 := fun h0 => huw ((hT.connected.dist_eq_zero_iff).mp h0)
    omega
  -- Pick s0 ∈ S to deduce p.length is even: p.length = 2 * r with r ≥ 1.
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨j₀, hj₀le, hdj₀⟩ := tree_dist_along_path hT p hp_path s₀
  have h0_s0 := hdj₀ 0 (by omega)
  have hk_s0 := hdj₀ p.length (le_refl _)
  rw [Walk.getVert_zero] at h0_s0
  rw [Walk.getVert_length] at hk_s0
  have heq_s0 := hdist s₀ hs₀
  rw [h0_s0, hk_s0, Nat.dist_zero_left, Nat.dist_eq_sub_of_le_right hj₀le] at heq_s0
  have hp_even : p.length = 2 * j₀ := by omega
  have hr_pos : 1 ≤ j₀ := by omega
  let m := p.getVert j₀
  let a := p.getVert (j₀ - 1)
  let b := p.getVert (j₀ + 1)
  have hma : G.Adj m a := by
    have hadj := p.adj_getVert_succ (show j₀ - 1 < p.length by omega)
    have hadd : j₀ - 1 + 1 = j₀ := by omega
    rw [hadd] at hadj
    exact hadj.symm
  have hmb : G.Adj m b := p.adj_getVert_succ (show j₀ < p.length by omega)
  have hab : a ≠ b := by
    intro heq
    have hnodup := hp_path.support_nodup
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    have h1' : p.support[j₀ - 1]'(by omega) = a :=
      Walk.getVert_eq_support_getElem p (by omega) |>.symm
    have h2' : p.support[j₀ + 1]'(by omega) = b :=
      Walk.getVert_eq_support_getElem p (by omega) |>.symm
    have hind := (List.Nodup.getElem_inj_iff hnodup).mp (h1'.trans (heq.trans h2'.symm))
    omega
  have hedge_eq : ∀ s ∈ S, edgeDist G s s(m, a) = edgeDist G s s(m, b) := by
    intro s hs
    rw [edgeDist_eq_min, edgeDist_eq_min]
    obtain ⟨j, hjle, hdj⟩ := tree_dist_along_path hT p hp_path s
    have h0 := hdj 0 (by omega)
    have hk := hdj p.length (le_refl _)
    rw [Walk.getVert_zero] at h0
    rw [Walk.getVert_length] at hk
    have heq := hdist s hs
    rw [h0, hk, Nat.dist_zero_left, Nat.dist_eq_sub_of_le_right hjle] at heq
    have hj_eq : j = j₀ := by omega
    subst hj_eq
    have hm_d := hdj j (by omega)
    have ha_d := hdj (j - 1) (by omega)
    have hb_d := hdj (j + 1) (by omega)
    change G.dist s m = _ at hm_d
    change G.dist s a = _ at ha_d
    change G.dist s b = _ at hb_d
    have d1 : Nat.dist (j - 1) j = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    have d2 : Nat.dist (j + 1) j = 1 := by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    rw [hm_d, ha_d, hb_d, Nat.dist_self, Nat.add_zero, d1, d2]
  have hs_eq := hE s(m, a) hma s(m, b) hmb hedge_eq
  rw [Sym2.eq_iff] at hs_eq
  rcases hs_eq with ⟨_, h⟩ | ⟨h, _⟩
  · exact hab h
  · exact G.ne_of_adj hmb h

private lemma connected_card_edgeFinset_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) : n - 1 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hle := Finset.card_le_card hsub
  omega

private lemma isTree_of_connected_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : G.edgeFinset.card = n - 1) :
    G.IsTree := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hfeq : T.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hGeq : T = G := by
    ext u v
    constructor
    · exact fun h => hTG h
    · intro huv
      have hm : s(u, v) ∈ T.edgeFinset := by
        rw [hfeq, mem_edgeFinset]
        exact huv
      exact mem_edgeFinset.mp hm
  rw [← hGeq]
  exact hT

private lemma tree_case {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn2 : n ≠ 2) (hcard : G.edgeFinset.card = n - 1) :
    |(metricDim G : ℤ) - (edgeMetricDim G : ℤ)| ≤ (G.edgeFinset.card : ℤ) - n + 1 := by
  have hn_pos : 1 ≤ n := by
    have := hconn.nonempty
    exact Fintype.card_pos_iff.mpr this |>.trans_eq (Fintype.card_fin n)
  by_cases hn1 : n = 1
  · subst hn1
    have hV0 : ResolvesVertices G ∅ := fun u v _ => Subsingleton.elim u v
    have hE0 : ResolvesEdges G ∅ := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        exact absurd (Subsingleton.elim u v) (G.ne_of_adj huv)
    have hdim0 : metricDim G = 0 := by
      unfold metricDim
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, hV0⟩)
    have hedim0 : edgeMetricDim G = 0 := by
      unfold edgeMetricDim
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, hE0⟩)
    rw [hdim0, hedim0, hcard]
    norm_num
  · have hn3 : 3 ≤ n := by omega
    have hT : G.IsTree := isTree_of_connected_card_edgeFinset G hconn hcard
    have heq_set :
        {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesVertices G S} =
        {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesEdges G S} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨S, hSc, hV⟩
        exact ⟨S, hSc, tree_resolvesVertices_imp_resolvesEdges hT S hV⟩
      · rintro ⟨S, hSc, hE⟩
        exact ⟨S, hSc, tree_resolvesEdges_imp_resolvesVertices hn3 hT S hE⟩
    have hdim_eq : metricDim G = edgeMetricDim G := by
      unfold metricDim edgeMetricDim
      rw [heq_set]
    rw [hdim_eq, sub_self, abs_zero]
    omega

/-- The unicyclic case (cyclomatic number 1, i.e., `|E(G)| = n`): every connected unicyclic graph
satisfies `|dim(G) - edim(G)| ≤ 1` (proved by Sedlar and Skrekovski, Discrete Appl. Math. 2022). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.edgeFinset.card = n →
      |(metricDim G : ℤ) - (edgeMetricDim G : ℤ)| ≤ 1

/-- The higher-cyclomatic case (cyclomatic number at least 2, i.e., `|E(G)| ≥ n + 1`): the open
core of Conjecture 14 of Sedlar and Skrekovski. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → n + 1 ≤ G.edgeFinset.card →
      |(metricDim G : ℤ) - (edgeMetricDim G : ℤ)| ≤ (G.edgeFinset.card : ℤ) - n + 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_10326.main := by
  intro h1 h2 n G _ hconn hn2
  have hge := connected_card_edgeFinset_ge G hconn
  by_cases hc0 : G.edgeFinset.card = n - 1
  · exact tree_case G hconn hn2 hc0
  · by_cases hc1 : G.edgeFinset.card = n
    · have h := h1 n G hconn hc1
      omega
    · have hc2 : n + 1 ≤ G.edgeFinset.card := by omega
      exact h2 n G hconn hc2

end OMA.R_arxiv_2010_10326_R1
