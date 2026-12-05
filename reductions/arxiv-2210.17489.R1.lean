import OMAStatements.S_arxiv_2210_17489
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

-- Reduction arxiv-2210.17489.R1 of Clique factors in powers of graphs
-- Credit: @Corcholog
--
-- Proves the cases r = 0 (vacuous for n >= 3), r = 1 (singleton partition),
-- r = n (single clique via simple path length < n), and r = 2 (perfect matching in G^2
-- for every connected graph of even order, proved via deepest-vertex BFS-distance induction).
-- Remaining hypotheses:
--   H1: the known cases r = 3 and r = 4 (with r < n, r | n).
--   H2: the open core r >= 5 (with r < n, r | n).

namespace OMA.R_arxiv_2210_17489_R1

open OMA.S_arxiv_2210_17489

private lemma graphPower_adj_of_walk {n k : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hne : u ≠ v) (p : G.Walk u v) (hp : p.length ≤ k) :
    (graphPower G k).Adj u v := by
  exact ⟨hne, Or.inl ⟨p, hp⟩⟩

private lemma case_r1 {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasCliqueFactor (graphPower G 1) 1 := by
  refine ⟨⟨Finset.univ.image (fun v : Fin n => ({v} : Finset (Fin n))), ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
    have huv : u ≠ v := fun h => hne (congrArg _ h)
    exact Finset.disjoint_singleton.mpr huv
  · ext x
    simp
  · simp
  · intro s hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨Finset.card_singleton v, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim

private lemma case_rn {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    HasCliqueFactor (graphPower G n) n := by
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    intro h
    have hcard := congrArg Finset.card h
    simp at hcard
    omega
  refine ⟨Finpartition.indiscrete hne, ?_⟩
  intro s hs
  have hs_eq : s = Finset.univ := by simpa [Finpartition.indiscrete] using hs
  subst hs_eq
  refine ⟨by simp, ?_⟩
  intro u _ v _ huv
  obtain ⟨w⟩ := hconn u v
  let p := w.toPath
  have hlen : p.val.length < n := by
    have h1 := p.property.length_lt
    simpa [Fintype.card_fin] using h1
  exact graphPower_adj_of_walk huv p.val hlen.le

private lemma walk_in_induce_of_subset {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {u v : {x : Fin n // x ∈ S}}
    (w : (G.induce (S : Set (Fin n))).Walk u v)
    (hsub : ∀ x ∈ w.support, x.val ∈ T) :
    (G.induce (T : Set (Fin n))).Reachable
      ⟨u.val, hsub u (SimpleGraph.Walk.start_mem_support w)⟩
      ⟨v.val, hsub v (SimpleGraph.Walk.end_mem_support w)⟩ := by
  induction w with
  | nil =>
    exact SimpleGraph.Reachable.refl _
  | @cons a b c hab rest ih =>
    have haT : a.val ∈ T := hsub a (SimpleGraph.Walk.start_mem_support _)
    have hrest : ∀ x ∈ rest.support, x.val ∈ T :=
      fun x hx => hsub x (List.mem_cons_of_mem a hx)
    have hbT : b.val ∈ T := hrest b (SimpleGraph.Walk.start_mem_support rest)
    have hadj : (G.induce (T : Set (Fin n))).Adj ⟨a.val, haT⟩ ⟨b.val, hbT⟩ := hab
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) (ih hrest)

private lemma walk_dist_strict_prefix {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r z : V} (p : G.Walk r z) (hmin : p.length = G.dist r z) :
    ∀ v ∈ p.support, v ≠ z → G.dist r v < G.dist r z := by
  intro v hv hvz
  have htake := p.take_spec hv
  have hlen : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    have h := congrArg SimpleGraph.Walk.length htake
    rw [SimpleGraph.Walk.length_append] at h
    exact h
  have hdrop_pos : 0 < (p.dropUntil v hv).length := by
    by_contra h0
    have h0' : (p.dropUntil v hv).length = 0 := by omega
    exact hvz (SimpleGraph.Walk.eq_of_length_eq_zero h0')
  have hdist_le : G.dist r v ≤ (p.takeUntil v hv).length := SimpleGraph.dist_le _
  omega

private lemma walk_next_after {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r z : V} (p : G.Walk r z) (hmin : p.length = G.dist r z)
    {v : V} (hv : v ∈ p.support) (hvz : v ≠ z) :
    ∃ w ∈ p.support, G.Adj v w ∧ G.dist r w = G.dist r v + 1 := by
  let q := p.dropUntil v hv
  have htake := p.take_spec hv
  have hlen_sum : (p.takeUntil v hv).length + q.length = p.length := by
    have h := congrArg SimpleGraph.Walk.length htake
    rw [SimpleGraph.Walk.length_append] at h
    exact h
  have htake_eq : (p.takeUntil v hv).length = G.dist r v := by
    apply le_antisymm
    · by_contra hgt
      have hlt : G.dist r v < (p.takeUntil v hv).length := by omega
      have hreach : G.Reachable r v := ⟨p.takeUntil v hv⟩
      obtain ⟨p', hp'⟩ := hreach.exists_walk_length_eq_dist
      have hcomb := SimpleGraph.dist_le (p'.append q)
      rw [SimpleGraph.Walk.length_append, hp'] at hcomb
      omega
    · exact SimpleGraph.dist_le _
  cases hq : q with
  | nil =>
    exact (hvz rfl).elim
  | @cons _ w _ hvw rest =>
    have hw_q : w ∈ q.support := by
      rw [hq]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
    have hw_p : w ∈ p.support := SimpleGraph.Walk.support_dropUntil_subset p hv hw_q
    refine ⟨w, hw_p, hvw, ?_⟩
    have h1 : G.dist r w ≤ G.dist r v + 1 := by
      have hstep := SimpleGraph.dist_le ((p.takeUntil v hv).append (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil))
      simpa [SimpleGraph.Walk.length_append, htake_eq] using hstep
    have h2 : G.dist r v + 1 ≤ G.dist r w := by
      have hreach_w : G.Reachable r w := ⟨(p.takeUntil v hv).append (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil)⟩
      obtain ⟨pw, hpw⟩ := hreach_w.exists_walk_length_eq_dist
      have hcomb := SimpleGraph.dist_le (pw.append rest)
      rw [SimpleGraph.Walk.length_append, hpw] at hcomb
      have hqlen : q.length = rest.length + 1 := by rw [hq]; simp
      omega
    omega

private lemma matching_in_square {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    ∀ (S : Finset (Fin n)), S.card ≤ m → Even S.card →
      (S.Nonempty → (G.induce (S : Set (Fin n))).Connected) →
      ∃ P : Finset (Finset (Fin n)),
        (∀ s ∈ P, s.card = 2 ∧ (graphPower G 2).IsClique (s : Set (Fin n))) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        P.sup id = S := by
  classical
  induction m with
  | zero =>
    intro S hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    intro S hcard heven hconn_imp
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    have hconn : (G.induce (S : Set (Fin n))).Connected := hconn_imp hne
    have hcard2 : 2 ≤ S.card := by
      obtain ⟨k, hk⟩ := heven
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨r0, hr0⟩ := hne
    let H := G.induce (S : Set (Fin n))
    change H.Connected at hconn
    let rH : {x : Fin n // x ∈ S} := ⟨r0, hr0⟩
    have huniv_ne : (Finset.univ : Finset {x : Fin n // x ∈ S}).Nonempty := ⟨rH, Finset.mem_univ _⟩
    obtain ⟨uH, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun x => H.dist rH x) huniv_ne
    have hu_dist_pos : 0 < H.dist rH uH := by
      have hex : ∃ v ∈ S, v ≠ r0 := by
        by_contra hall
        push_neg at hall
        have hsub : S ⊆ {r0} := fun v hv => Finset.mem_singleton.mpr (hall v hv)
        have := Finset.card_le_card hsub
        simp at this
        omega
      obtain ⟨v, hvS, hvr⟩ := hex
      have hne_H : rH ≠ ⟨v, hvS⟩ := fun h => hvr (congrArg Subtype.val h).symm
      have hv_pos : 0 < H.dist rH ⟨v, hvS⟩ := SimpleGraph.Connected.pos_dist_of_ne hconn hne_H
      exact lt_of_lt_of_le hv_pos (hu_max ⟨v, hvS⟩ (Finset.mem_univ _))
    obtain ⟨pu, hpu_len⟩ := (hconn rH uH).exists_walk_length_eq_dist
    have hrH_ne_uH : rH ≠ uH := by
      intro h; subst h; simp at hu_dist_pos
    -- Find parent pH of uH on shortest walk pu (take penultimate vertex via reverse)
    obtain ⟨pH, hpH_adj, hpH_dist⟩ : ∃ pH : {x : Fin n // x ∈ S}, H.Adj pH uH ∧ H.dist rH pH + 1 = H.dist rH uH := by
      let rev := pu.reverse
      cases hrev : rev with
      | nil =>
        exact (hrH_ne_uH rfl).elim
      | @cons _ pH _ hup rest =>
        refine ⟨pH, hup.symm, ?_⟩
        have hlen_rev : rev.length = H.dist rH uH := by simp [rev, hpu_len]
        have hlen_rest : rest.length + 1 = H.dist rH uH := by
          rw [hrev] at hlen_rev
          simpa using hlen_rev
        have h1 : H.dist rH pH ≤ rest.length := by simpa using SimpleGraph.dist_le rest.reverse
        have h2 : H.dist rH uH ≤ H.dist rH pH + 1 := by
          obtain ⟨qp, hqp⟩ := (hconn rH pH).exists_walk_length_eq_dist
          have h := SimpleGraph.dist_le (qp.append (SimpleGraph.Walk.cons hup.symm SimpleGraph.Walk.nil))
          simpa [SimpleGraph.Walk.length_append, hqp] using h
        omega
    have hu_ne_p : uH.val ≠ pH.val := fun h => hpH_adj.ne (Subtype.ext h.symm)
    -- Helper to combine a pair {a, b} with an IH partition of S'
    have extend_pair : ∀ (a b : Fin n) (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
        (hclique : (graphPower G 2).Adj a b)
        (hconn' : ((S.erase a).erase b).Nonempty → (G.induce (((S.erase a).erase b : Finset (Fin n)) : Set (Fin n))).Connected),
        ∃ P : Finset (Finset (Fin n)),
          (∀ s ∈ P, s.card = 2 ∧ (graphPower G 2).IsClique (s : Set (Fin n))) ∧
          (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          P.sup id = S := by
      intro a b haS hbS hab hclique hconn'
      let S' := (S.erase a).erase b
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_er
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
        omega
      have hS'_le : S'.card ≤ m := by omega
      have hS'_even : Even S'.card := by
        obtain ⟨k, hk⟩ := heven
        exact ⟨k - 1, by omega⟩
      obtain ⟨P', hP'_cl, hP'_disj, hP'_sup⟩ := ih S' hS'_le hS'_even hconn'
      have hpair_disj : ∀ s ∈ P', Disjoint ({a, b} : Finset (Fin n)) s := by
        intro s hs
        rw [Finset.disjoint_left]
        intro x hx hxs
        have hxS' : x ∈ S' := by
          rw [← hP'_sup]
          exact Finset.mem_sup.mpr ⟨s, hs, hxs⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Finset.notMem_erase x S) (Finset.mem_of_mem_erase hxS')
        · exact (Finset.notMem_erase x (S.erase a)) hxS'
      have hpair_not : ({a, b} : Finset (Fin n)) ∉ P' := by
        intro hmem
        have hd := hpair_disj {a, b} hmem
        exact (Finset.disjoint_left.mp hd (Finset.mem_insert_self a {b})) (Finset.mem_insert_self a {b})
      refine ⟨insert ({a, b} : Finset (Fin n)) P', ?_, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · refine ⟨Finset.card_pair hab, ?_⟩
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hclique
          · exact hclique.symm
          · exact (hxy rfl).elim
        · exact hP'_cl s hs
      · rw [Finset.coe_insert]
        exact hP'_disj.insert fun s hs _ => hpair_disj s hs
      · rw [Finset.sup_insert, id_eq, hP'_sup]
        ext x
        change x ∈ ({a, b} : Finset (Fin n)) ∪ S' ↔ x ∈ S
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S', Finset.mem_erase]
        constructor
        · rintro ((rfl | rfl) | ⟨_, _, hxS⟩)
          · exact haS
          · exact hbS
          · exact hxS
        · intro hxS
          by_cases hxa : x = a
          · exact Or.inl (Or.inl hxa)
          · by_cases hxb : x = b
            · exact Or.inl (Or.inr hxb)
            · exact Or.inr ⟨hxb, hxa, hxS⟩
    by_cases hsib : ∃ wH : {x : Fin n // x ∈ S}, wH ≠ uH ∧ H.Adj pH wH ∧ H.dist rH wH = H.dist rH uH
    · -- Case A: uH has a sibling wH at maximum distance
      obtain ⟨wH, hwu, hpw, hw_dist⟩ := hsib
      have hwu_val : uH.val ≠ wH.val := fun h => hwu (Subtype.ext h.symm)
      have hclique : (graphPower G 2).Adj uH.val wH.val :=
        graphPower_adj_of_walk hwu_val
          (SimpleGraph.Walk.cons hpH_adj.symm (SimpleGraph.Walk.cons hpw SimpleGraph.Walk.nil))
          le_rfl
      apply extend_pair uH.val wH.val uH.property wH.property hwu_val hclique
      intro hS'_ne
      have hr0_mem : r0 ∈ (S.erase uH.val).erase wH.val := by
        have hr_ne_u : r0 ≠ uH.val := fun h => hrH_ne_uH (Subtype.ext h)
        have hr_ne_w : r0 ≠ wH.val := by
          intro h
          have : rH = wH := Subtype.ext h
          rw [← this] at hw_dist
          simp at hw_dist
          omega
        exact Finset.mem_erase.mpr ⟨hr_ne_w, Finset.mem_erase.mpr ⟨hr_ne_u, hr0⟩⟩
      let S' := (S.erase uH.val).erase wH.val
      have hreach_r0 : ∀ z : {x : Fin n // x ∈ S'},
          (G.induce (S' : Set (Fin n))).Reachable ⟨r0, hr0_mem⟩ z := by
        intro ⟨z, hzS'⟩
        have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS')
        have hzu : z ≠ uH.val := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzS')).1
        have hzw : z ≠ wH.val := (Finset.mem_erase.mp hzS').1
        obtain ⟨pz, hpz⟩ := (hconn rH ⟨z, hzS⟩).exists_walk_length_eq_dist
        have hsub : ∀ v ∈ pz.support, v.val ∈ S' := by
          intro v hv
          by_cases hvz : v = ⟨z, hzS⟩
          · subst hvz; exact hzS'
          · have hlt := walk_dist_strict_prefix pz hpz v hv hvz
            have hle_z := hu_max ⟨z, hzS⟩ (Finset.mem_univ _)
            have hvu : v.val ≠ uH.val := by
              intro h; have : v = uH := Subtype.ext h; subst this; omega
            have hvw : v.val ≠ wH.val := by
              intro h; have : v = wH := Subtype.ext h; subst this; omega
            exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hvu, v.property⟩⟩
        exact walk_in_induce_of_subset pz hsub
      haveI : Nonempty {x : Fin n // x ∈ S'} := ⟨⟨r0, hr0_mem⟩⟩
      exact SimpleGraph.Connected.mk fun a b => (hreach_r0 a).symm.trans (hreach_r0 b)
    · -- Case B: no other neighbor of pH is at max distance; pair {uH, pH}
      push_neg at hsib
      have hclique : (graphPower G 2).Adj uH.val pH.val :=
        graphPower_adj_of_walk hu_ne_p
          (SimpleGraph.Walk.cons hpH_adj.symm SimpleGraph.Walk.nil)
          (Nat.le_succ 1)
      apply extend_pair uH.val pH.val uH.property pH.property hu_ne_p hclique
      intro hS'_ne
      let S' := (S.erase uH.val).erase pH.val
      have hr0_mem : r0 ∈ S' := by
        have hr_ne_u : r0 ≠ uH.val := fun h => hrH_ne_uH (Subtype.ext h)
        by_cases hr_eq_p : r0 = pH.val
        · -- If r0 = pH, then every z in S' has a shortest walk from rH = pH whose first step is at dist 1 = dist uH, impossible!
          exfalso
          obtain ⟨z, hzS'⟩ := hS'_ne
          have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS')
          have hzu : z ≠ uH.val := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzS')).1
          have hzp : z ≠ pH.val := (Finset.mem_erase.mp hzS').1
          have hr_pH : rH = pH := Subtype.ext hr_eq_p
          obtain ⟨pz, hpz⟩ := (hconn rH ⟨z, hzS⟩).exists_walk_length_eq_dist
          have hr_ne_z : rH ≠ ⟨z, hzS⟩ := fun h => hzp (hr_eq_p.symm.trans (congrArg Subtype.val h)).symm
          obtain ⟨wH, hw_supp, hrw, hw_dist⟩ :=
            walk_next_after pz hpz (SimpleGraph.Walk.start_mem_support pz) hr_ne_z
          have hw_ne_u : wH ≠ uH := by
            intro h
            rw [h] at hw_supp
            by_cases hwu_z : uH = ⟨z, hzS⟩
            · exact hzu (congrArg Subtype.val hwu_z).symm
            · have hlt := walk_dist_strict_prefix pz hpz uH hw_supp hwu_z
              have hle := hu_max ⟨z, hzS⟩ (Finset.mem_univ _)
              omega
          have hpw : H.Adj pH wH := hr_pH ▸ hrw
          have hdist_eq : H.dist rH wH = H.dist rH uH := by
            rw [← hr_pH] at hpH_dist
            omega
          exact hsib wH hw_ne_u hpw hdist_eq
        · exact Finset.mem_erase.mpr ⟨hr_eq_p, Finset.mem_erase.mpr ⟨hr_ne_u, hr0⟩⟩
      have hreach_r0 : ∀ z : {x : Fin n // x ∈ S'},
          (G.induce (S' : Set (Fin n))).Reachable ⟨r0, hr0_mem⟩ z := by
        intro ⟨z, hzS'⟩
        have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS')
        have hzu : z ≠ uH.val := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzS')).1
        have hzp : z ≠ pH.val := (Finset.mem_erase.mp hzS').1
        obtain ⟨pz, hpz⟩ := (hconn rH ⟨z, hzS⟩).exists_walk_length_eq_dist
        have hsub : ∀ v ∈ pz.support, v.val ∈ S' := by
          intro v hv
          by_cases hvz : v = ⟨z, hzS⟩
          · subst hvz; exact hzS'
          · have hlt := walk_dist_strict_prefix pz hpz v hv hvz
            have hle_z := hu_max ⟨z, hzS⟩ (Finset.mem_univ _)
            have hvu : v.val ≠ uH.val := by
              intro h; have : v = uH := Subtype.ext h; subst this; omega
            have hvp : v.val ≠ pH.val := by
              intro h
              have hv_eq : v = pH := Subtype.ext h
              subst hv_eq
              obtain ⟨wH, hw_supp, hpw, hw_dist⟩ := walk_next_after pz hpz hv hvz
              have hw_ne_u : wH ≠ uH := by
                intro heq
                rw [heq] at hw_supp
                by_cases huz : uH = ⟨z, hzS⟩
                · exact hzu (congrArg Subtype.val huz).symm
                · have hlt_u := walk_dist_strict_prefix pz hpz uH hw_supp huz
                  omega
              exact hsib wH hw_ne_u hpw (by omega)
            exact Finset.mem_erase.mpr ⟨hvp, Finset.mem_erase.mpr ⟨hvu, v.property⟩⟩
        exact walk_in_induce_of_subset pz hsub
      haveI : Nonempty {x : Fin n // x ∈ S'} := ⟨⟨r0, hr0_mem⟩⟩
      exact SimpleGraph.Connected.mk fun a b => (hreach_r0 a).symm.trans (hreach_r0 b)

private lemma case_r2 {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (h2 : 2 ∣ n) :
    HasCliqueFactor (graphPower G 2) 2 := by
  classical
  have heven : Even (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact even_iff_two_dvd.mpr h2
  have hconn_univ : (Finset.univ : Finset (Fin n)).Nonempty →
      (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected := by
    intro hne
    obtain ⟨v0, hv0⟩ := hne
    haveI : Nonempty {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} := ⟨⟨v0, hv0⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨a, _⟩ ⟨b, _⟩ => ?_
    obtain ⟨w⟩ := hconn a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (show (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Adj ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ from hxy))
        (ih (Finset.mem_univ y) (Finset.mem_univ z))
  obtain ⟨P, hP_cl, hP_disj, hP_sup⟩ :=
    matching_in_square G n Finset.univ (by simp) heven hconn_univ
  have hbot : ⊥ ∉ P := by
    intro hmem
    have := (hP_cl ⊥ hmem).1
    simp at this
  exact ⟨⟨P, Finset.supIndep_iff_pairwiseDisjoint.mpr hP_disj, hP_sup, hbot⟩, hP_cl⟩

/-- Known cases r = 3 and r = 4 (with r < n and r | n). -/
def H1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), IsTwoConnected G → (r = 3 ∨ r = 4) → r < n → r ∣ n →
    HasCliqueFactor (graphPower G r) r

/-- Open core: r >= 5 (with r < n and r | n). -/
def H2 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), IsTwoConnected G → 5 ≤ r → r < n → r ∣ n →
    HasCliqueFactor (graphPower G r) r

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_17489.main := by
  intro h1 h2 n r G h2c hrn
  have hn3 : 3 ≤ n := h2c.1
  have hconn : G.Connected := h2c.2.1
  by_cases hr0 : r = 0
  · subst hr0
    have hn0 : n = 0 := zero_dvd_iff.mp hrn
    omega
  by_cases hr1 : r = 1
  · subst hr1
    exact case_r1 G
  by_cases hr2 : r = 2
  · subst hr2
    exact case_r2 G hconn hrn
  have hr_le : r ≤ n := Nat.le_of_dvd (by omega) hrn
  by_cases hr_eq : r = n
  · subst hr_eq
    exact case_rn hn3 G hconn
  have hr_lt : r < n := lt_of_le_of_ne hr_le hr_eq
  by_cases hr4 : r ≤ 4
  · exact h1 n r G h2c (by omega) hr_lt hrn
  · exact h2 n r G h2c (by omega) hr_lt hrn

end OMA.R_arxiv_2210_17489_R1
