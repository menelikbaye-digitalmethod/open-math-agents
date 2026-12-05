import OMAStatements.S_arxiv_2409_20478
import Mathlib

/-!
# The Kneser chromatic function distinguishes trees (arXiv:2409.20478)

Proof of OMA.S_arxiv_2409_20478.main (Theorem 1.5 of Nishimura, arXiv:2409.20478):
1. Part 1 (Forest Extraction): Using inclusion-exclusion on the edge set of G and downward strong
   induction on the number of connected components of n-edge forests F in Fin (2 * n), the
   two-subset Kneser chromatic function kneserChromatic G determines the number of vertices n and
   the set of admissible (n + 1)-vertex trees T for any tree G on Fin n.
2. Part 2 (Tree Reconstruction): Among all admissible trees T on Fin (n + 1) whose identity
   ordering is a rooted vertex sequence, a lexicographically minimal degree sequence satisfies
   r(T) <=_lex (1, 2, r(G)_1, ..., r(G)_{n-1}). Removing the minimum leaf 0 yields a tree T_0
   isomorphic to G via the maximum-endpoint bijection tau_phi, proved by strong induction on vertex
   index using rooted distance preservation and the lexicographic squeeze.
-/

namespace OMA.Arxiv240920478

open OMA.S_arxiv_2409_20478 SimpleGraph Finset
open scoped Classical BigOperators

/-! ### Section 1: Elementary tree, path, and distance lemmas -/

private lemma tree_unique_path_length {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have heq : p = q.bypass := (hT.existsUnique_path u v).unique hp hqp
  have hle1 : T.dist u v ≤ q.bypass.length := SimpleGraph.dist_le q.bypass
  have hle2 : q.bypass.length ≤ q.length := q.length_bypass_le_length
  rw [heq]
  omega

private lemma tree_adj_dist_diff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u v : V) (huv : T.Adj u v) :
    T.dist r v = T.dist r u + 1 ∨ T.dist r u = T.dist r v + 1 := by
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path r u
  have hplen : p.length = T.dist r u := tree_unique_path_length hT p hp
  by_cases hv : v ∈ p.support
  · right
    let q := p.takeUntil v hv
    have hq_path : q.IsPath := hp.takeUntil hv
    have hq_len : q.length = T.dist r v := tree_unique_path_length hT q hq_path
    have hu_not : u ∉ q.support := by
      intro huq
      have hne : v ≠ u := huv.ne.symm
      have hnodup := hp.support_nodup
      have hsplit := SimpleGraph.Walk.take_spec p hv
      let hdrop := p.dropUntil v hv
      have hdrop_ne : ¬ hdrop.Nil := by
        intro hnil
        exact hne (SimpleGraph.Walk.Nil.eq hnil)
      have hsupp : p.support = q.support ++ hdrop.support.tail := by
        conv_lhs => rw [← hsplit]
        exact SimpleGraph.Walk.support_append q hdrop
      rw [hsupp, List.nodup_append] at hnodup
      have hu_end : u ∈ hdrop.support.tail := by
        revert hdrop_ne
        cases hdrop with
        | nil => intro hnil; exact absurd SimpleGraph.Walk.Nil.nil hnil
        | cons h w =>
          intro _
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact SimpleGraph.Walk.end_mem_support w
      exact hnodup.2.2 u huq u hu_end rfl
    have hq'_path : (q.concat huv.symm).IsPath := hq_path.concat hu_not huv.symm
    have hpeq : q.concat huv.symm = p := huniq (q.concat huv.symm) hq'_path
    rw [← hplen, ← hpeq, SimpleGraph.Walk.length_concat, hq_len]
  · left
    have hp'_path : (p.concat huv).IsPath := hp.concat hv huv
    have hp'_len : (p.concat huv).length = T.dist r v := tree_unique_path_length hT _ hp'_path
    rw [SimpleGraph.Walk.length_concat, hplen] at hp'_len
    exact hp'_len.symm

private lemma tree_dist_le_of_mem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x : V} {p : T.Walk r u} (hp : p.IsPath) (hx : x ∈ p.support) :
    T.dist r x ≤ T.dist r u := by
  have hq : (p.takeUntil x hx).IsPath := hp.takeUntil hx
  have h1 : (p.takeUntil x hx).length = T.dist r x := tree_unique_path_length hT _ hq
  have h2 : p.length = T.dist r u := tree_unique_path_length hT p hp
  have hspec := SimpleGraph.Walk.take_spec p hx
  have hlen : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  omega

private lemma tree_existsUnique_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) (hu : u ≠ r) :
    ∃! p : V, T.Adj p u ∧ T.dist r p + 1 = T.dist r u := by
  obtain ⟨w, hw, _⟩ := hT.existsUnique_path r u
  have hwlen : w.length = T.dist r u := tree_unique_path_length hT w hw
  have hrev_path : w.reverse.IsPath := hw.reverse
  cases hwr : w.reverse with
  | nil => exact absurd (SimpleGraph.Walk.Nil.eq (hwr ▸ SimpleGraph.Walk.Nil.nil)) hu
  | @cons _ p _ hup w' =>
    have hp_len : T.dist r p + 1 = T.dist r u := by
      have hw'_path : w'.reverse.IsPath := by
        have hp_cons : (SimpleGraph.Walk.cons hup w').IsPath := hwr ▸ hrev_path
        exact hp_cons.of_cons.reverse
      have hlen1 := tree_unique_path_length hT _ hw'_path
      have hlen_rev : w.reverse.length = w.length := SimpleGraph.Walk.length_reverse w
      rw [hwr, SimpleGraph.Walk.length_cons] at hlen_rev
      rw [SimpleGraph.Walk.length_reverse] at hlen1
      omega
    refine ⟨p, ⟨hup.symm, hp_len⟩, ?_⟩
    intro p' ⟨hp'u, hdist'⟩
    obtain ⟨q1, hq1, _⟩ := hT.existsUnique_path r p
    obtain ⟨q2, hq2, _⟩ := hT.existsUnique_path r p'
    have hu1 : u ∉ q1.support := by
      intro hmem
      have hle := tree_dist_le_of_mem_support hT hq1 hmem
      omega
    have hu2 : u ∉ q2.support := by
      intro hmem
      have hle := tree_dist_le_of_mem_support hT hq2 hmem
      omega
    have hc1 : (q1.concat hup.symm).IsPath := hq1.concat hu1 hup.symm
    have hc2 : (q2.concat hp'u).IsPath := hq2.concat hu2 hp'u
    have heq : q1.concat hup.symm = q2.concat hp'u :=
      (hT.existsUnique_path r u).unique hc1 hc2
    have hrev := congr_arg SimpleGraph.Walk.reverse heq
    rw [SimpleGraph.Walk.reverse_concat, SimpleGraph.Walk.reverse_concat] at hrev
    exact (SimpleGraph.Walk.cons.inj hrev).1.symm

private lemma tree_no_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) : False := by
  have hp1 : (SimpleGraph.Walk.cons hac SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hac.ne]
  have hp2 : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hab.ne, hbc.ne, hac.ne]
  have heq := (hT.existsUnique_path a c).unique hp1 hp2
  have hlen := congr_arg SimpleGraph.Walk.length heq
  simp at hlen

private lemma isAcyclic_of_le {V : Type*} {G H : SimpleGraph V}
    (hG : G.IsAcyclic) (hle : H ≤ G) : H.IsAcyclic := by
  intro v c hc
  exact hG (c.mapLe hle) (hc.mapLe hle)

private lemma isAcyclic_of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.IsAcyclic) (f : G →g H) (hf : Function.Injective f) : G.IsAcyclic := by
  intro v c hc
  exact hH (c.map f) (hc.map hf)

private lemma tree_spanning_connected_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hle : H ≤ G) (hconn : H.Connected) : H = G := by
  have hH : H.IsTree := ⟨hconn, isAcyclic_of_le hG.isAcyclic hle⟩
  have hcard : H.edgeFinset.card = G.edgeFinset.card := by
    have h1 := hH.card_edgeFinset
    have h2 := hG.card_edgeFinset
    omega
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have heq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  ext u v
  have := Finset.ext_iff.mp heq s(u, v)
  simpa [SimpleGraph.mem_edgeFinset] using this

private lemma connected_degree_pos {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩

/-! ### Section 2: Part 1 — Forest extraction from kneserChromatic -/

private lemma sum_powerset_neg_one_pow {α : Type*} (B : Finset α) :
    ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [h1, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congr_arg (fun t => t.erase a) hxy
        rwa [Finset.erase_insert hax, Finset.erase_insert hay] at this
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx'
      rcases hx' with ⟨y, -, rfl⟩
      exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))

private lemma kneserChromatic_eq_of_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : kneserChromatic G = kneserChromatic H := by
  funext c
  dsimp only [kneserChromatic]
  rw [Set.ncard_def, Set.ncard_def]
  symm
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨f, hf⟩ => ⟨f.comp e.toHom, ?_⟩
      invFun := fun ⟨g, hg⟩ => ⟨g.comp e.symm.toHom, ?_⟩
      left_inv := by
        rintro ⟨f, hf⟩
        ext v
        simp
      right_inv := by
        rintro ⟨g, hg⟩
        ext v
        simp }
  · have hsum : ∑ v : Fin n, Finsupp.single (f (e v)) 1 = ∑ w : Fin m, Finsupp.single (f w) 1 :=
      Equiv.sum_comp e.toEquiv (fun w => Finsupp.single (f w) 1)
    simpa [hsum] using hf
  · have hsum : ∑ w : Fin m, Finsupp.single (g (e.symm w)) 1 = ∑ v : Fin n, Finsupp.single (g v) 1 :=
      Equiv.sum_comp e.symm.toEquiv (fun v => Finsupp.single (g v) 1)
    simpa [hsum] using hg

private def disjColor (i : ℕ) : PairColor :=
  ⟨{2 * i, 2 * i + 1}, by
    rw [Finset.card_pair]
    omega⟩

private lemma disjColor_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (disjColor i).val (disjColor j).val := by
  simp only [disjColor, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  intro x hx1 hx2
  omega

private lemma card_eq_of_kneserChromatic_eq {n m : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (h : kneserChromatic G = kneserChromatic H) : n = m := by
  let e₀ : PairColor →₀ ℕ := ∑ i : Fin n, Finsupp.single (disjColor i.val) 1
  have hval := congr_fun h e₀
  dsimp only [kneserChromatic] at hval
  have hf₀ : ∃ f : G →g kneser, (∑ v : Fin n, Finsupp.single (f v) 1) = e₀ :=
    ⟨⟨fun v => disjColor v.val, fun {u v} huv =>
      disjColor_disjoint (fun h => huv.ne (Fin.ext h))⟩, rfl⟩
  have hfin : Finite {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e₀} := by
    refine Finite.of_injective
      (f := fun x : {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e₀} =>
        fun v : Fin n => (⟨x.1 v, by
          have hval : (∑ u : Fin n, Finsupp.single (x.1 u) 1) (x.1 v) = e₀ (x.1 v) :=
            congr_arg (fun c : PairColor →₀ ℕ => c (x.1 v)) x.2
          have hmem : 0 < e₀ (x.1 v) := by
            rw [← hval, Finsupp.finsetSum_apply]
            have hle : Finsupp.single (x.1 v) 1 (x.1 v) ≤
                ∑ u : Fin n, Finsupp.single (x.1 u) 1 (x.1 v) :=
              Finset.single_le_sum (f := fun u : Fin n => Finsupp.single (x.1 u) 1 (x.1 v))
                (fun u _ => Nat.zero_le _) (Finset.mem_univ v)
            simp at hle
            omega
          exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hmem)⟩ : e₀.support)) ?_
    intro x y hxy
    exact Subtype.ext (RelHom.ext fun v => congr_arg Subtype.val (congr_fun hxy v))
  have : Nonempty {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e₀} :=
    ⟨⟨hf₀.choose, hf₀.choose_spec⟩⟩
  have hposG : 0 < {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e₀}.ncard := by
    rw [Set.ncard_def]
    exact Nat.card_pos
  rw [hval] at hposG
  have hneH : {f : H →g kneser | (∑ v : Fin m, Finsupp.single (f v) 1) = e₀}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hposG)
  rcases hneH with ⟨g, hg⟩
  have hsum_finset : ∀ {k : ℕ} (f : Fin k → PairColor) (s : Finset (Fin k)),
      (∑ v ∈ s, Finsupp.single (f v) 1).sum (fun _ c => c) = s.card := by
    intro k f s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index (by intros; rfl) (by intros; rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
      omega
  have hm := hsum_finset g Finset.univ
  have hn := hsum_finset (fun i : Fin n => disjColor i.val) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hm hn
  rw [hg] at hm
  exact hn.symm.trans hm

private def edgeToPair {N : ℕ} (e : Sym2 (Fin N)) (he : ¬ e.IsDiag) : PairColor :=
  ⟨e.toFinset.image Fin.val, by
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      Sym2.card_toFinset_of_not_isDiag e he]⟩

private lemma edgeToPair_injective {N : ℕ} {e₁ e₂ : Sym2 (Fin N)}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : edgeToPair e₁ h₁ = edgeToPair e₂ h₂) :
    e₁ = e₂ := by
  have hval : e₁.toFinset.image Fin.val = e₂.toFinset.image Fin.val := congr_arg Subtype.val heq
  have hfin : e₁.toFinset = e₂.toFinset := by
    ext x
    have hx : x.val ∈ e₁.toFinset.image Fin.val ↔ x.val ∈ e₂.toFinset.image Fin.val := by
      rw [hval]
    simp only [Finset.mem_image, Fin.val_inj, exists_eq_right] at hx
    exact hx
  ext x
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hfin]

private lemma edgeToPair_disjoint_iff {N : ℕ} {e₁ e₂ : Sym2 (Fin N)}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) :
    Disjoint (edgeToPair e₁ h₁).val (edgeToPair e₂ h₂).val ↔
      Disjoint e₁.toFinset e₂.toFinset := by
  simp only [edgeToPair, Finset.disjoint_left, Finset.mem_image]
  constructor
  · intro h x hx1 hx2
    exact h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩
  · rintro h _ ⟨x, hx1, rfl⟩ ⟨y, hy2, hyx⟩
    have hxy : x = y := Fin.ext hyx.symm
    subst hxy
    exact h hx1 hy2

private noncomputable def eForest {n : ℕ} (F : SimpleGraph (Fin (2 * n))) : PairColor →₀ ℕ :=
  ∑ e ∈ F.edgeFinset.attach,
    Finsupp.single (edgeToPair e.1 (F.not_isDiag_of_mem_edgeFinset e.2)) 1

private lemma eForest_apply {n : ℕ} (F : SimpleGraph (Fin (2 * n))) (c : PairColor) :
    eForest F c = if ∃ e : F.edgeFinset, edgeToPair e.1 (F.not_isDiag_of_mem_edgeFinset e.2) = c
      then 1 else 0 := by
  unfold eForest
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ e : F.edgeFinset, edgeToPair e.1 (F.not_isDiag_of_mem_edgeFinset e.2) = c
  · rw [if_pos h]
    rcases h with ⟨e₀, he₀⟩
    rw [Finset.sum_eq_single e₀]
    · simp [he₀]
    · intro e _ hne
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hne
      apply Subtype.ext
      exact edgeToPair_injective _ _ (heq.trans he₀.symm)
    · intro hnot
      exact absurd (Finset.mem_attach _ e₀) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Finsupp.single_apply, if_neg]
    intro heq
    exact h ⟨e, heq⟩

private def edgesMeet {N : ℕ} (e₁ e₂ : Sym2 (Fin N)) : Prop :=
  ¬ Disjoint e₁.toFinset e₂.toFinset

private lemma edgesMeet_iff_exists {N : ℕ} (e₁ e₂ : Sym2 (Fin N)) :
    edgesMeet e₁ e₂ ↔ ∃ x : Fin N, x ∈ e₁ ∧ x ∈ e₂ := by
  simp only [edgesMeet, Finset.not_disjoint_iff, Sym2.mem_toFinset]

private lemma edgesMeet_symm {N : ℕ} {e₁ e₂ : Sym2 (Fin N)} (h : edgesMeet e₁ e₂) :
    edgesMeet e₂ e₁ := by
  rw [edgesMeet_iff_exists] at h ⊢
  rcases h with ⟨x, h1, h2⟩
  exact ⟨x, h2, h1⟩

private def SAdm {n : ℕ} {F : SimpleGraph (Fin (2 * n))}
    (S : Finset (Sym2 (Fin n))) (φ : Fin n ≃ F.edgeFinset) : Prop :=
  ∀ u v : Fin n, s(u, v) ∈ S → edgesMeet (φ u).1 (φ v).1

private lemma kneserChromatic_eForest_eq_card {n : ℕ} (G : SimpleGraph (Fin n))
    (F : SimpleGraph (Fin (2 * n))) (hFcard : F.edgeFinset.card = n) :
    kneserChromatic G (eForest F) =
      (Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset =>
        ∀ u v : Fin n, G.Adj u v → Disjoint (φ u).1.toFinset (φ v).1.toFinset).card := by
  dsimp only [kneserChromatic]
  rw [Set.ncard_def, ← Fintype.card_coe]
  let P := fun φ : Fin n ≃ F.edgeFinset =>
    ∀ u v : Fin n, G.Adj u v → Disjoint (φ u).1.toFinset (φ v).1.toFinset
  let pairOf : F.edgeFinset → PairColor := fun e =>
    edgeToPair e.1 (F.not_isDiag_of_mem_edgeFinset e.2)
  have hpair_inj : Function.Injective pairOf := fun e₁ e₂ h =>
    Subtype.ext (edgeToPair_injective _ _ h)
  have hf_mem : ∀ (f : G →g kneser), (∑ v : Fin n, Finsupp.single (f v) 1) = eForest F →
      ∀ v : Fin n, ∃ e : F.edgeFinset, pairOf e = f v := by
    intro f hf v
    have hpos : 0 < eForest F (f v) := by
      rw [← hf, Finsupp.finsetSum_apply]
      have hle : Finsupp.single (f v) 1 (f v) ≤
          ∑ u : Fin n, Finsupp.single (f u) 1 (f v) :=
        Finset.single_le_sum (f := fun u : Fin n => Finsupp.single (f u) 1 (f v))
          (fun u _ => Nat.zero_le _) (Finset.mem_univ v)
      simp at hle
      omega
    rw [eForest_apply] at hpos
    by_contra hnot
    rw [if_neg hnot] at hpos
    omega
  let toPhi : {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = eForest F} →
      (Finset.univ.filter P) := fun ⟨f, hf⟩ => by
    let g : Fin n → F.edgeFinset := fun v => (hf_mem f hf v).choose
    have hg_spec : ∀ v, pairOf (g v) = f v := fun v => (hf_mem f hf v).choose_spec
    have hg_inj : Function.Injective g := by
      intro u v huv
      by_contra hne
      have h2 : 2 ≤ eForest F (f u) := by
        rw [← hf, Finsupp.finsetSum_apply]
        have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun x : Fin n => Finsupp.single (f x) 1 (f u)) hsub (fun x _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hle
        have hfu : f v = f u := by rw [← hg_spec u, ← hg_spec v, huv]
        simp only [hfu, Finsupp.single_eq_same] at hle
        omega
      rw [eForest_apply] at h2
      split_ifs at h2 <;> omega
    have hcard_eq : Fintype.card (Fin n) = Fintype.card F.edgeFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, hFcard]
    let φ : Fin n ≃ F.edgeFinset := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩⟩
    have hadj : Disjoint (f u).val (f v).val := f.map_rel huv
    rw [← hg_spec u, ← hg_spec v] at hadj
    exact (edgeToPair_disjoint_iff _ _).mp hadj
  have htoPhi_spec : ∀ x v, pairOf ((toPhi x).1 v) = x.1 v := by
    rintro ⟨f, hf⟩ v
    exact (hf_mem f hf v).choose_spec
  let fromPhi : (Finset.univ.filter P) →
      {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = eForest F} := fun ⟨φ, hφ⟩ => by
    have hφ' : P φ := (Finset.mem_filter.mp hφ).2
    refine ⟨⟨fun v => pairOf (φ v), fun {u v} huv =>
      (edgeToPair_disjoint_iff _ _).mpr (hφ' u v huv)⟩, ?_⟩
    show (∑ v : Fin n, Finsupp.single (pairOf (φ v)) 1) = eForest F
    unfold eForest
    have heq : (∑ e : F.edgeFinset, Finsupp.single (pairOf e) 1) =
        ∑ e ∈ F.edgeFinset.attach,
          Finsupp.single (edgeToPair e.1 (F.not_isDiag_of_mem_edgeFinset e.2)) 1 := by
      rw [Finset.univ_eq_attach]
    rw [← heq]
    exact Equiv.sum_comp φ (fun e => Finsupp.single (pairOf e) 1)
  have hbij : {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = eForest F} ≃
      (Finset.univ.filter P) :=
    { toFun := toPhi
      invFun := fromPhi
      left_inv := fun x => Subtype.ext (RelHom.ext fun v => htoPhi_spec x v)
      right_inv := fun y => Subtype.ext (Equiv.ext fun v => hpair_inj (htoPhi_spec (fromPhi y) v)) }
  exact (Nat.card_congr hbij).trans Nat.card_eq_fintype_card

private lemma kneserChromatic_eForest_ie {n : ℕ} (G : SimpleGraph (Fin n))
    (F : SimpleGraph (Fin (2 * n))) (hFcard : F.edgeFinset.card = n) :
    (kneserChromatic G (eForest F) : ℤ) =
      ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card *
        ((Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm S φ).card : ℤ) := by
  rw [kneserChromatic_eForest_eq_card G F hFcard]
  have hrhs : ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card *
      ((Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm S φ).card : ℤ) =
      ∑ φ : Fin n ≃ F.edgeFinset,
        ∑ S ∈ G.edgeFinset.powerset, if SAdm S φ then (-1 : ℤ) ^ S.card else 0 := by
    calc ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card *
            ((Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm S φ).card : ℤ)
        = ∑ S ∈ G.edgeFinset.powerset,
            ∑ φ : Fin n ≃ F.edgeFinset, if SAdm S φ then (-1 : ℤ) ^ S.card else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_filter]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          split_ifs <;> ring
      _ = ∑ φ : Fin n ≃ F.edgeFinset,
            ∑ S ∈ G.edgeFinset.powerset, if SAdm S φ then (-1 : ℤ) ^ S.card else 0 :=
          Finset.sum_comm
  rw [hrhs, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun φ _ => ?_
  let B : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter fun e => ∃ u v : Fin n, e = s(u, v) ∧ edgesMeet (φ u).1 (φ v).1
  have hB_pow : ∑ S ∈ G.edgeFinset.powerset, (if SAdm S φ then (-1 : ℤ) ^ S.card else 0) =
      ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, B]
    constructor
    · rintro ⟨hSG, hSadm⟩ e he
      refine Finset.mem_filter.mpr ⟨hSG he, ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, v, rfl, hSadm u v he⟩
    · intro hSB
      refine ⟨fun e he => (Finset.mem_filter.mp (hSB he)).1, fun u v huv => ?_⟩
      rcases (Finset.mem_filter.mp (hSB huv)).2 with ⟨u', v', heq, hmeet⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmeet
      · exact edgesMeet_symm hmeet
  rw [hB_pow, sum_powerset_neg_one_pow]
  have hB_empty : B = ∅ ↔ ∀ u v : Fin n, G.Adj u v → Disjoint (φ u).1.toFinset (φ v).1.toFinset := by
    simp only [B, Finset.filter_eq_empty_iff, SimpleGraph.mem_edgeFinset]
    constructor
    · intro h u v huv
      by_contra hnd
      exact h huv ⟨u, v, rfl, hnd⟩
    · rintro h e he ⟨u, v, rfl, hmeet⟩
      exact hmeet (h u v he)
  by_cases hdisj : ∀ u v : Fin n, G.Adj u v → Disjoint (φ u).1.toFinset (φ v).1.toFinset
  · rw [if_pos hdisj, if_pos (hB_empty.mpr hdisj)]
  · rw [if_neg hdisj, if_neg (mt hB_empty.mp hdisj)]

private def subGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n) where
  Adj u v := s(u, v) ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩

private lemma subGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) :
    subGraph G S ≤ G := fun _ _ h => h.2

private lemma subGraph_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Sym2 (Fin n))}
    (hS : S ⊆ G.edgeFinset) (u v : Fin n) : (subGraph G S).Adj u v ↔ s(u, v) ∈ S :=
  ⟨fun h => h.1, fun h => ⟨h, SimpleGraph.mem_edgeFinset.mp (hS h)⟩⟩

private def vertsOf {N : ℕ} (E : Finset (Sym2 (Fin N))) : Finset (Fin N) :=
  E.biUnion Sym2.toFinset

private lemma mem_vertsOf {N : ℕ} {E : Finset (Sym2 (Fin N))} {x : Fin N} :
    x ∈ vertsOf E ↔ ∃ e ∈ E, x ∈ e := by
  simp [vertsOf, Sym2.mem_toFinset]

private def subOfEdges {N : ℕ} (E : Finset (Sym2 (Fin N))) : SimpleGraph (vertsOf E) where
  Adj x y := s(x.1, y.1) ∈ E ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def IsEdgeConn {N : ℕ} (E : Finset (Sym2 (Fin N))) : Prop :=
  E.Nonempty ∧ (subOfEdges E).Connected

private lemma subOfEdges_edgeFinset_card {N : ℕ} {F : SimpleGraph (Fin N)}
    {E : Finset (Sym2 (Fin N))} (hE : E ⊆ F.edgeFinset) :
    (subOfEdges E).edgeFinset.card = E.card := by
  have himg : (subOfEdges E).edgeFinset.image (Sym2.map Subtype.val) = E := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y => exact he'.1
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.mp (hE he)).ne
        have hx : x ∈ vertsOf E := mem_vertsOf.mpr ⟨s(x, y), he, Sym2.mem_mk_left x y⟩
        have hy : y ∈ vertsOf E := mem_vertsOf.mpr ⟨s(x, y), he, Sym2.mem_mk_right x y⟩
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨he, fun h => hxy (congr_arg Subtype.val h)⟩, rfl⟩
  conv_rhs => rw [← himg]
  rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma subOfEdges_isTree {N : ℕ} {F : SimpleGraph (Fin N)} (hF : F.IsAcyclic)
    {E : Finset (Sym2 (Fin N))} (hE : E ⊆ F.edgeFinset) (hconn : IsEdgeConn E) :
    (subOfEdges E).IsTree := by
  refine ⟨hconn.2, isAcyclic_of_inj_hom hF ⟨Subtype.val, fun {x y} hxy => ?_⟩ Subtype.val_injective⟩
  exact SimpleGraph.mem_edgeFinset.mp (hE hxy.1)

private lemma vertsOf_card_of_isEdgeConn {N : ℕ} {F : SimpleGraph (Fin N)} (hF : F.IsAcyclic)
    {E : Finset (Sym2 (Fin N))} (hE : E ⊆ F.edgeFinset) (hconn : IsEdgeConn E) :
    (vertsOf E).card = E.card + 1 := by
  have hT := subOfEdges_isTree hF hE hconn
  have h1 := hT.card_edgeFinset
  rw [subOfEdges_edgeFinset_card hE, Fintype.card_coe] at h1
  exact h1.symm

private noncomputable def ECPart {n : ℕ} (F : SimpleGraph (Fin (2 * n))) :
    Finset (Finset (Sym2 (Fin (2 * n)))) → Prop := fun π =>
  (∀ E ∈ π, E ⊆ F.edgeFinset ∧ IsEdgeConn E) ∧
    (π : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id ∧
    π.biUnion id = F.edgeFinset

private noncomputable def ecPartFinset {n : ℕ} (F : SimpleGraph (Fin (2 * n))) :
    Finset (Finset (Finset (Sym2 (Fin (2 * n))))) :=
  F.edgeFinset.powerset.powerset.filter (ECPart F)

private lemma mem_ecPartFinset {n : ℕ} {F : SimpleGraph (Fin (2 * n))}
    {π : Finset (Finset (Sym2 (Fin (2 * n))))} :
    π ∈ ecPartFinset F ↔ ECPart F π := by
  simp only [ecPartFinset, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun E hE => Finset.mem_powerset.mpr (h.1 E hE).1, h⟩⟩

private noncomputable def partOf {n : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin (2 * n)))
    (S : Finset (Sym2 (Fin n))) (φ : Fin n ≃ F.edgeFinset) :
    Finset (Finset (Sym2 (Fin (2 * n)))) :=
  (Finset.univ : Finset (subGraph G S).ConnectedComponent).image fun C =>
    (Finset.univ.filter fun v : Fin n => (subGraph G S).connectedComponentMk v = C).image
      (fun v => (φ v).1)

private lemma partOf_mem_ecPart {n : ℕ} {G : SimpleGraph (Fin n)} {F : SimpleGraph (Fin (2 * n))}
    {S : Finset (Sym2 (Fin n))} (hS : S ⊆ G.edgeFinset)
    {φ : Fin n ≃ F.edgeFinset} (hφ : SAdm S φ) :
    partOf G F S φ ∈ ecPartFinset F := by
  rw [mem_ecPartFinset]
  let GS := subGraph G S
  let blk : GS.ConnectedComponent → Finset (Sym2 (Fin (2 * n))) := fun C =>
    (Finset.univ.filter fun v : Fin n => GS.connectedComponentMk v = C).image (fun v => (φ v).1)
  have hblk_sub : ∀ C, blk C ⊆ F.edgeFinset := by
    intro C e he
    rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩
    exact (φ v).2
  have hblk_conn : ∀ C, IsEdgeConn (blk C) := by
    intro C
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    have hv₀' : GS.connectedComponentMk v₀ = C := by simpa using hv₀
    have hne : (blk C).Nonempty := ⟨(φ v₀).1, Finset.mem_image.mpr
      ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀'⟩, rfl⟩⟩
    refine ⟨hne, ?_⟩
    have hneV : Nonempty (vertsOf (blk C)) := by
      have he0 := hne.choose_spec
      induction h : hne.choose using Sym2.ind with
      | _ a b => exact ⟨⟨a, mem_vertsOf.mpr ⟨s(a, b), h ▸ he0, Sym2.mem_mk_left a b⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨e₁, he₁, hx₁⟩ := mem_vertsOf.mp x.2
    obtain ⟨e₂, he₂, hy₂⟩ := mem_vertsOf.mp y.2
    rcases Finset.mem_image.mp he₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨v, hv, rfl⟩
    have huC : GS.connectedComponentMk u = C := (Finset.mem_filter.mp hu).2
    have hvC : GS.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
    have hreach : GS.Reachable u v := by
      rw [← SimpleGraph.ConnectedComponent.eq, huC, hvC]
    obtain ⟨w⟩ := hreach
    have hstep : ∀ {a b : Fin n} (p : GS.Walk a b),
        GS.connectedComponentMk a = C →
        ∀ (xa : vertsOf (blk C)) (xb : vertsOf (blk C)),
          xa.1 ∈ (φ a).1 → xb.1 ∈ (φ b).1 → (subOfEdges (blk C)).Reachable xa xb := by
      intro a b p
      induction p with
      | @nil a =>
        intro haC xa xb hxa hxb
        by_cases hxy : xa = xb
        · subst hxy; exact SimpleGraph.Reachable.refl xa
        · have he_mem : (φ a).1 ∈ blk C :=
            Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
          have hpair : s(xa.1, xb.1) = (φ a).1 := by
            have hnd : ¬ (φ a).1.IsDiag := F.not_isDiag_of_mem_edgeFinset (φ a).2
            induction hfa : (φ a).1 using Sym2.ind with
            | _ p1 p2 =>
              rw [hfa] at hxa hxb hnd
              simp only [Sym2.mem_iff] at hxa hxb
              rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb
              · exact absurd (Subtype.ext (hxa.trans hxb.symm)) hxy
              · rw [hxa, hxb]
              · rw [hxa, hxb, Sym2.eq_swap]
              · exact absurd (Subtype.ext (hxa.trans hxb.symm)) hxy
          exact SimpleGraph.Adj.reachable ⟨hpair ▸ he_mem, hxy⟩
      | @cons a d b had p ih =>
        intro haC xa xb hxa hxb
        have hdC : GS.connectedComponentMk d = C := by
          rw [← haC]
          exact (SimpleGraph.ConnectedComponent.eq.mpr had.reachable).symm
        have hmeet : edgesMeet (φ a).1 (φ d).1 := hφ a d had.1
        rw [edgesMeet_iff_exists] at hmeet
        rcases hmeet with ⟨z, hza, hzd⟩
        have he_a : (φ a).1 ∈ blk C :=
          Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
        have hz_mem : z ∈ vertsOf (blk C) := mem_vertsOf.mpr ⟨(φ a).1, he_a, hza⟩
        let zm : vertsOf (blk C) := ⟨z, hz_mem⟩
        have h1 : (subOfEdges (blk C)).Reachable xa zm := by
          by_cases hxz : xa = zm
          · subst hxz; exact SimpleGraph.Reachable.refl zm
          · have hpair : s(xa.1, zm.1) = (φ a).1 := by
              induction hfa : (φ a).1 using Sym2.ind with
              | _ p1 p2 =>
                rw [hfa] at hxa hza
                simp only [Sym2.mem_iff] at hxa hza
                dsimp only [zm]
                rcases hxa with hxa | hxa <;> rcases hza with hza | hza
                · exact absurd (Subtype.ext (hxa.trans hza.symm)) hxz
                · rw [hxa, hza]
                · rw [hxa, hza, Sym2.eq_swap]
                · exact absurd (Subtype.ext (hxa.trans hza.symm)) hxz
            exact SimpleGraph.Adj.reachable ⟨hpair ▸ he_a, hxz⟩
        exact h1.trans (ih hdC zm xb hzd hxb)
    exact hstep w huC x y hx₁ hy₂
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_image.mp hE with ⟨C, -, rfl⟩
    exact ⟨hblk_sub C, hblk_conn C⟩
  · intro E₁ hE₁ E₂ hE₂ hne
    rcases Finset.mem_image.mp hE₁ with ⟨C₁, -, rfl⟩
    rcases Finset.mem_image.mp hE₂ with ⟨C₂, -, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (congr_arg blk h)
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨v, hv, huv⟩
    have huv' : u = v := φ.injective (Subtype.ext huv.symm)
    subst huv'
    exact hCne ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  · ext e
    simp only [Finset.mem_biUnion, id_eq, partOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨E, ⟨C, rfl⟩, he⟩
      exact hblk_sub C he
    · intro he
      let v : Fin n := φ.symm ⟨e, he⟩
      refine ⟨blk (GS.connectedComponentMk v), ⟨GS.connectedComponentMk v, rfl⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      simp [v]

private noncomputable def wPart {n : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin (2 * n)))
    (π : Finset (Finset (Sym2 (Fin (2 * n))))) : ℤ :=
  ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card *
    ((Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset =>
      SAdm S φ ∧ partOf G F S φ = π).card : ℤ)

private lemma kneserChromatic_eForest_eq_sum_wPart {n : ℕ} (G : SimpleGraph (Fin n))
    (F : SimpleGraph (Fin (2 * n))) (hFcard : F.edgeFinset.card = n) :
    (kneserChromatic G (eForest F) : ℤ) = ∑ π ∈ ecPartFinset F, wPart G F π := by
  rw [kneserChromatic_eForest_ie G F hFcard]
  unfold wPart
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hS' : S ⊆ G.edgeFinset := Finset.mem_powerset.mp hS
  norm_cast
  rw [← Finset.card_biUnion]
  · congr 1
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hφ
      exact ⟨partOf G F S φ, partOf_mem_ecPart hS' hφ, hφ, rfl⟩
    · rintro ⟨_, -, hφ, -⟩
      exact hφ
  · intro π₁ _ π₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro φ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

private noncomputable def compEdges {N : ℕ} (F : SimpleGraph (Fin N))
    (C : F.ConnectedComponent) : Finset (Sym2 (Fin N)) :=
  F.edgeFinset.filter fun e => ∃ x ∈ e, F.connectedComponentMk x = C

private noncomputable def compPart {n : ℕ} (F : SimpleGraph (Fin (2 * n))) :
    Finset (Finset (Sym2 (Fin (2 * n)))) :=
  ((Finset.univ : Finset F.ConnectedComponent).image (compEdges F)).filter Finset.Nonempty

private lemma mem_compEdges_iff {N : ℕ} {F : SimpleGraph (Fin N)} {C : F.ConnectedComponent}
    {e : Sym2 (Fin N)} (he : e ∈ F.edgeFinset) :
    e ∈ compEdges F C ↔ ∀ x ∈ e, F.connectedComponentMk x = C := by
  simp only [compEdges, Finset.mem_filter, he, true_and]
  constructor
  · rintro ⟨x, hx, hxC⟩ y hy
    by_cases hxy : x = y
    · subst hxy; exact hxC
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : F.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        simp only [Sym2.mem_iff] at hx hy
        have hreach : F.Reachable x y := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hadj.reachable
          · exact hadj.symm.reachable
          · exact SimpleGraph.Reachable.refl _
        rw [← hxC]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
  · intro h
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b, h a (Sym2.mem_mk_left a b)⟩

private lemma compEdges_isEdgeConn {N : ℕ} (F : SimpleGraph (Fin N)) (C : F.ConnectedComponent)
    (hne : (compEdges F C).Nonempty) : IsEdgeConn (compEdges F C) := by
  refine ⟨hne, ?_⟩
  have hneV : Nonempty (vertsOf (compEdges F C)) := by
    have he := hne.choose_spec
    induction h : hne.choose using Sym2.ind with
    | _ a b => exact ⟨⟨a, mem_vertsOf.mpr ⟨s(a, b), h ▸ he, Sym2.mem_mk_left a b⟩⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨ex, hex, hx⟩ := mem_vertsOf.mp x.2
  obtain ⟨ey, hey, hy⟩ := mem_vertsOf.mp y.2
  have hxC : F.connectedComponentMk x.1 = C :=
    (mem_compEdges_iff (Finset.mem_filter.mp hex).1).mp hex x.1 hx
  have hyC : F.connectedComponentMk y.1 = C :=
    (mem_compEdges_iff (Finset.mem_filter.mp hey).1).mp hey y.1 hy
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hxC.trans hyC.symm)
  have hwalk : ∀ {a b : Fin N} (p : F.Walk a b)
      (ha : a ∈ vertsOf (compEdges F C)) (hb : b ∈ vertsOf (compEdges F C))
      (haC : F.connectedComponentMk a = C),
      (subOfEdges (compEdges F C)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | @nil a =>
      intro ha hb _
      exact SimpleGraph.Reachable.refl _
    | @cons a d b had p ih =>
      intro ha hb haC
      have he_ad : s(a, d) ∈ compEdges F C :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr had, a, Sym2.mem_mk_left a d, haC⟩
      have hd : d ∈ vertsOf (compEdges F C) :=
        mem_vertsOf.mpr ⟨s(a, d), he_ad, Sym2.mem_mk_right a d⟩
      have hdC : F.connectedComponentMk d = C := by
        rw [← haC]
        exact (SimpleGraph.ConnectedComponent.eq.mpr had.reachable).symm
      have h1 : (subOfEdges (compEdges F C)).Adj ⟨a, ha⟩ ⟨d, hd⟩ :=
        ⟨he_ad, fun h => had.ne (congr_arg Subtype.val h)⟩
      exact h1.reachable.trans (ih hd hb hdC)
  exact hwalk w x.2 y.2 hxC

private lemma compPart_mem_ecPart {n : ℕ} (F : SimpleGraph (Fin (2 * n))) :
    compPart F ∈ ecPartFinset F := by
  rw [mem_ecPartFinset]
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨himg, hne⟩
    rcases Finset.mem_image.mp himg with ⟨C, -, rfl⟩
    exact ⟨Finset.filter_subset _ _, compEdges_isEdgeConn F C hne⟩
  · intro E₁ hE₁ E₂ hE₂ hne
    rcases Finset.mem_filter.mp hE₁ with ⟨h1, _⟩
    rcases Finset.mem_filter.mp hE₂ with ⟨h2, _⟩
    rcases Finset.mem_image.mp h1 with ⟨C₁, -, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨C₂, -, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (congr_arg (compEdges F) h)
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro e he₁ he₂
    have heF : e ∈ F.edgeFinset := (Finset.mem_filter.mp he₁).1
    induction e using Sym2.ind with
    | _ a b =>
      have h1' := (mem_compEdges_iff heF).mp he₁ a (Sym2.mem_mk_left a b)
      have h2' := (mem_compEdges_iff heF).mp he₂ a (Sym2.mem_mk_left a b)
      exact hCne (h1'.symm.trans h2')
  · ext e
    simp only [Finset.mem_biUnion, id_eq, compPart, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨E, ⟨⟨C, rfl⟩, -⟩, he⟩
      exact (Finset.mem_filter.mp he).1
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        let C := F.connectedComponentMk a
        have heC : s(a, b) ∈ compEdges F C :=
          Finset.mem_filter.mpr ⟨he, a, Sym2.mem_mk_left a b, rfl⟩
        exact ⟨compEdges F C, ⟨⟨C, rfl⟩, ⟨s(a, b), heC⟩⟩, heC⟩

private lemma vertsOf_edgeFinset_card {n : ℕ} {F : SimpleGraph (Fin (2 * n))}
    (hF : F.IsAcyclic) (hFcard : F.edgeFinset.card = n) :
    (vertsOf F.edgeFinset).card = n + (compPart F).card := by
  have hcp := mem_ecPartFinset.mp (compPart_mem_ecPart F)
  have hdisjV : (compPart F : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint vertsOf := by
    intro E₁ hE₁ E₂ hE₂ hne
    rcases Finset.mem_filter.mp hE₁ with ⟨h1, _⟩
    rcases Finset.mem_filter.mp hE₂ with ⟨h2, _⟩
    rcases Finset.mem_image.mp h1 with ⟨C₁, -, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨C₂, -, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (congr_arg (compEdges F) h)
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, he₁, hxe₁⟩ := mem_vertsOf.mp hx₁
    obtain ⟨e₂, he₂, hxe₂⟩ := mem_vertsOf.mp hx₂
    have h1' := (mem_compEdges_iff (Finset.mem_filter.mp he₁).1).mp he₁ x hxe₁
    have h2' := (mem_compEdges_iff (Finset.mem_filter.mp he₂).1).mp he₂ x hxe₂
    exact hCne (h1'.symm.trans h2')
  have hunion : (compPart F).biUnion vertsOf = vertsOf F.edgeFinset := by
    ext x
    simp only [Finset.mem_biUnion, mem_vertsOf]
    constructor
    · rintro ⟨E, hE, e, he, hxe⟩
      exact ⟨e, (hcp.1 E hE).1 he, hxe⟩
    · rintro ⟨e, he, hxe⟩
      rw [← hcp.2.2, Finset.mem_biUnion] at he
      rcases he with ⟨E, hE, heE⟩
      exact ⟨E, hE, e, heE, hxe⟩
  rw [← hunion, Finset.card_biUnion hdisjV]
  have hsum : ∑ E ∈ compPart F, (vertsOf E).card = ∑ E ∈ compPart F, (E.card + 1) := by
    refine Finset.sum_congr rfl fun E hE => ?_
    exact vertsOf_card_of_isEdgeConn hF (hcp.1 E hE).1 (hcp.1 E hE).2
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsumE : ∑ E ∈ compPart F, E.card = n := by
    calc ∑ E ∈ compPart F, E.card
        = ((compPart F).biUnion id).card := (Finset.card_biUnion hcp.2.1).symm
      _ = F.edgeFinset.card := by rw [hcp.2.2]
      _ = n := hFcard
  rw [hsumE]

private lemma ecPart_card_ge_compPart {n : ℕ} {F : SimpleGraph (Fin (2 * n))}
    {π : Finset (Finset (Sym2 (Fin (2 * n))))} (hπ : π ∈ ecPartFinset F) :
    (compPart F).card ≤ π.card ∧ ((compPart F).card = π.card ↔ π = compPart F) := by
  have hπ' := mem_ecPartFinset.mp hπ
  have hcp := mem_ecPartFinset.mp (compPart_mem_ecPart F)
  have hsub_comp : ∀ E ∈ π, ∃ K ∈ compPart F, E ⊆ K := by
    intro E hE
    rcases hπ'.1 E hE with ⟨hEF, hne, hconn⟩
    obtain ⟨e₀, he₀⟩ := hne
    have he₀F : e₀ ∈ F.edgeFinset := hEF he₀
    have he₀_cp := he₀F
    rw [← hcp.2.2, Finset.mem_biUnion] at he₀_cp
    rcases he₀_cp with ⟨K, hK, he₀K⟩
    rcases Finset.mem_filter.mp hK with ⟨hKimg, _⟩
    rcases Finset.mem_image.mp hKimg with ⟨C, -, rfl⟩
    refine ⟨compEdges F C, hK, fun e he => ?_⟩
    have heF : e ∈ F.edgeFinset := hEF he
    induction e₀ using Sym2.ind with
    | _ a₀ b₀ =>
      induction e using Sym2.ind with
      | _ a b =>
        have ha₀ : a₀ ∈ vertsOf E := mem_vertsOf.mpr ⟨s(a₀, b₀), he₀, Sym2.mem_mk_left a₀ b₀⟩
        have ha : a ∈ vertsOf E := mem_vertsOf.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
        obtain ⟨w⟩ := hconn ⟨a₀, ha₀⟩ ⟨a, ha⟩
        have hreach : F.Reachable a₀ a := by
          let f : subOfEdges E →g F :=
            ⟨Subtype.val, fun {x y} hxy => SimpleGraph.mem_edgeFinset.mp (hEF hxy.1)⟩
          exact ⟨w.map f⟩
        have ha₀C : F.connectedComponentMk a₀ = C :=
          (mem_compEdges_iff he₀F).mp he₀K a₀ (Sym2.mem_mk_left a₀ b₀)
        have haC : F.connectedComponentMk a = C := by
          rw [← ha₀C]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
        exact Finset.mem_filter.mpr ⟨heF, a, Sym2.mem_mk_left a b, haC⟩
  let f : Finset (Sym2 (Fin (2 * n))) → Finset (Sym2 (Fin (2 * n))) := fun E =>
    if h : E ∈ π then (hsub_comp E h).choose else ∅
  have hf_mem : ∀ E (hE : E ∈ π), f E ∈ compPart F ∧ E ⊆ f E := fun E hE => by
    simp only [f, dif_pos hE]
    exact (hsub_comp E hE).choose_spec
  have hf_surj : Finset.image f π = compPart F := by
    ext K
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨E, hE, rfl⟩
      exact (hf_mem E hE).1
    · intro hK
      obtain ⟨e, heK⟩ := (hcp.1 K hK).2.1
      have heF : e ∈ F.edgeFinset := (hcp.1 K hK).1 heK
      rw [← hπ'.2.2, Finset.mem_biUnion] at heF
      rcases heF with ⟨E, hE, heE⟩
      refine ⟨E, hE, ?_⟩
      have he_fE : e ∈ f E := (hf_mem E hE).2 heE
      by_contra hne
      exact Finset.disjoint_left.mp (hcp.2.1 (hf_mem E hE).1 hK hne) he_fE heK
  have hle : (compPart F).card ≤ π.card := by
    rw [← hf_surj]
    exact Finset.card_image_le
  refine ⟨hle, ⟨?_, fun h => by rw [h]⟩⟩
  intro hcard
  have hinj : Set.InjOn f π := by
    apply Finset.injOn_of_card_image_eq
    rw [hf_surj, hcard]
  have heq_f : ∀ E ∈ π, E = f E := by
    intro E hE
    refine Finset.Subset.antisymm (hf_mem E hE).2 fun e he => ?_
    have heF : e ∈ F.edgeFinset := (hcp.1 (f E) (hf_mem E hE).1).1 he
    rw [← hπ'.2.2, Finset.mem_biUnion] at heF
    rcases heF with ⟨E', hE', heE'⟩
    have he_fE' : e ∈ f E' := (hf_mem E' hE').2 heE'
    have hf_eq : f E' = f E := by
      by_contra hne
      exact Finset.disjoint_left.mp (hcp.2.1 (hf_mem E' hE').1 (hf_mem E hE).1 hne) he_fE' he
    have hEE' : E' = E := hinj hE' hE hf_eq
    rwa [← hEE']
  rw [← hf_surj]
  ext K
  simp only [Finset.mem_image]
  constructor
  · intro hK
    exact ⟨K, hK, (heq_f K hK).symm⟩
  · rintro ⟨E, hE, rfl⟩
    rwa [← heq_f E hE]

private lemma ecPart_sum_vertsOf_le {n : ℕ} {F : SimpleGraph (Fin (2 * n))}
    (hF : F.IsAcyclic) (hFcard : F.edgeFinset.card = n)
    {π : Finset (Finset (Sym2 (Fin (2 * n))))} (hπ : π ∈ ecPartFinset F) :
    Fintype.card (Σ E : π, vertsOf E.1) = n + π.card ∧ n + π.card ≤ 2 * n := by
  have hπ' := mem_ecPartFinset.mp hπ
  have hsumE : ∑ E ∈ π, E.card = n := by
    calc ∑ E ∈ π, E.card
        = (π.biUnion id).card := (Finset.card_biUnion hπ'.2.1).symm
      _ = F.edgeFinset.card := by rw [hπ'.2.2]
      _ = n := hFcard
  have hsum : ∑ E ∈ π, (vertsOf E).card = n + π.card := by
    have h1 : ∑ E ∈ π, (vertsOf E).card = ∑ E ∈ π, (E.card + 1) :=
      Finset.sum_congr rfl fun E hE => vertsOf_card_of_isEdgeConn hF (hπ'.1 E hE).1 (hπ'.1 E hE).2
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsumE]
  have hcard_sigma : Fintype.card (Σ E : π, vertsOf E.1) = n + π.card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    rw [Finset.sum_coe_sort π (fun E => (vertsOf E).card)]
    exact hsum
  have hπ_le : π.card ≤ n := by
    have h1 : ∑ _E ∈ π, 1 ≤ ∑ E ∈ π, E.card :=
      Finset.sum_le_sum fun E hE => Finset.Nonempty.card_pos (hπ'.1 E hE).2.1
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hsumE] at h1
    exact h1
  exact ⟨hcard_sigma, by omega⟩

private def splitForestGraph {n : ℕ} (π : Finset (Finset (Sym2 (Fin (2 * n)))))
    (ι : (Σ E : π, vertsOf E.1) ↪ Fin (2 * n)) : SimpleGraph (Fin (2 * n)) where
  Adj a b := ∃ (E : π) (x y : vertsOf E.1),
    ι ⟨E, x⟩ = a ∧ ι ⟨E, y⟩ = b ∧ (subOfEdges E.1).Adj x y
  symm := ⟨by
    rintro a b ⟨E, x, y, rfl, rfl, hxy⟩
    exact ⟨E, y, x, rfl, rfl, hxy.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨E, x, y, ha1, ha2, hxy⟩
    have hxy_eq := ι.injective (ha1.trans ha2.symm)
    have hxy' : x = y := eq_of_heq (Sigma.ext_iff.mp hxy_eq).2
    exact hxy.2 hxy'⟩

private lemma exists_splitForest {n : ℕ}
    (F : SimpleGraph (Fin (2 * n))) (hF : F.IsAcyclic) (hFcard : F.edgeFinset.card = n)
    (π : Finset (Finset (Sym2 (Fin (2 * n))))) (hπ : π ∈ ecPartFinset F) :
    ∃ F' : SimpleGraph (Fin (2 * n)),
      F'.IsAcyclic ∧ F'.edgeFinset.card = n ∧
      (vertsOf F'.edgeFinset).card = n + π.card ∧
      ∀ G' : SimpleGraph (Fin n), wPart G' F π = wPart G' F' (compPart F') := by
  have hπ' := mem_ecPartFinset.mp hπ
  obtain ⟨hcard_sig, hle_2n⟩ := ecPart_sum_vertsOf_le hF hFcard hπ
  have hle_card : Fintype.card (Σ E : π, vertsOf E.1) ≤ Fintype.card (Fin (2 * n)) := by
    rw [hcard_sig, Fintype.card_fin]
    exact hle_2n
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hle_card
  have hσ_eq : ∀ {E₁ E₂ : π} {x₁ : Fin (2 * n)} {hx₁ : x₁ ∈ vertsOf E₁.1}
      {x₂ : Fin (2 * n)} {hx₂ : x₂ ∈ vertsOf E₂.1},
      ι ⟨E₁, ⟨x₁, hx₁⟩⟩ = ι ⟨E₂, ⟨x₂, hx₂⟩⟩ → E₁ = E₂ ∧ x₁ = x₂ := by
    intro E₁ E₂ x₁ hx₁ x₂ hx₂ h
    have hs := ι.injective h
    cases hs
    exact ⟨rfl, rfl⟩
  have hσ_mk : ∀ {E₁ E₂ : π} (hE : E₁ = E₂) {x : Fin (2 * n)}
      (hx₁ : x ∈ vertsOf E₁.1) (hx₂ : x ∈ vertsOf E₂.1),
      ι ⟨E₁, ⟨x, hx₁⟩⟩ = ι ⟨E₂, ⟨x, hx₂⟩⟩ := by
    rintro E₁ _ rfl x hx₁ hx₂
    rfl
  let F' : SimpleGraph (Fin (2 * n)) := splitForestGraph π ι
  have hblock_adj : ∀ (E : π) (x y : vertsOf E.1),
      F'.Adj (ι ⟨E, x⟩) (ι ⟨E, y⟩) ↔ (subOfEdges E.1).Adj x y := by
    intro E x y
    constructor
    · rintro ⟨E', x', y', hx, hy, hxy'⟩
      have h1 := ι.injective hx
      have h2 := ι.injective hy
      have hE : E' = E := congr_arg Sigma.fst h1
      subst hE
      have hx' : x' = x := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hy' : y' = y := eq_of_heq (Sigma.ext_iff.mp h2).2
      subst hx'; subst hy'
      exact hxy'
    · intro hxy
      exact ⟨E, x, y, rfl, rfl, hxy⟩
  let fE : ∀ E : π, subOfEdges E.1 →g F' := fun E =>
    ⟨fun z => ι ⟨E, z⟩, fun {z1 z2} hz => (hblock_adj E z1 z2).mpr hz⟩
  have hfE_inj : ∀ E : π, Function.Injective (fE E) := by
    intro E x y hxy
    exact eq_of_heq (Sigma.ext_iff.mp (ι.injective hxy)).2
  have hlift : ∀ (E : π) {a b : Fin (2 * n)} (p : F'.Walk a b) (xa : vertsOf E.1)
      (ha : ι ⟨E, xa⟩ = a),
      ∃ (xb : vertsOf E.1) (hb : ι ⟨E, xb⟩ = b) (q : (subOfEdges E.1).Walk xa xb),
        (q.map (fE E)).copy ha hb = p := by
    intro E a b p
    induction p with
    | nil =>
      intro xa ha
      subst ha
      exact ⟨xa, rfl, SimpleGraph.Walk.nil, rfl⟩
    | @cons a d b had p ih =>
      intro xa ha
      rcases had with ⟨E', x', y', hx', hy', hxy'⟩
      have h1 := ι.injective (hx'.trans ha.symm)
      have hE : E' = E := congr_arg Sigma.fst h1
      subst hE
      have hx_eq : x' = xa := eq_of_heq (Sigma.ext_iff.mp h1).2
      subst hx_eq
      obtain ⟨xb, hb, q, hq⟩ := ih y' hy'
      refine ⟨xb, hb, SimpleGraph.Walk.cons hxy' q, ?_⟩
      subst ha; subst hy'; subst hb
      rw [SimpleGraph.Walk.copy_rfl_rfl] at hq ⊢
      have had' : F'.Adj (ι ⟨E', x'⟩) (ι ⟨E', y'⟩) := ⟨E', x', y', rfl, rfl, hxy'⟩
      exact congr_arg (SimpleGraph.Walk.cons had') hq
  have hF'_acyc : F'.IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons v u _ hvu w =>
      rcases hvu with ⟨E, x, y, hv, hu, hxy⟩
      obtain ⟨xb, hbv, q, hq⟩ := hlift E (SimpleGraph.Walk.cons ⟨E, x, y, hv, hu, hxy⟩ w) x hv
      have hxb : xb = x := eq_of_heq (Sigma.ext_iff.mp (ι.injective (hbv.trans hv.symm))).2
      subst hxb
      subst hv
      simp only [SimpleGraph.Walk.copy_rfl_rfl] at hq
      have hqmap_cyc : (q.map (fE E)).IsCycle := hq.symm ▸ hc
      have hq_cyc : q.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hnodup : (q.map (fE E)).edges.Nodup := hqmap_cyc.edges_nodup
          rw [SimpleGraph.Walk.edges_map] at hnodup
          exact List.Nodup.of_map _ hnodup
        · intro hnil
          subst hnil
          exact hqmap_cyc.ne_nil rfl
        · have hnodup : (q.map (fE E)).support.tail.Nodup := hqmap_cyc.support_nodup
          rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnodup
          exact List.Nodup.of_map _ hnodup
      exact (subOfEdges_isTree hF (hπ'.1 E.1 E.2).1 (hπ'.1 E.1 E.2).2).isAcyclic q hq_cyc
  have hex_block : ∀ e : F.edgeFinset, ∃ E : π, e.1 ∈ E.1 := by
    intro e
    have he : e.1 ∈ π.biUnion id := hπ'.2.2.symm ▸ e.2
    rcases Finset.mem_biUnion.mp he with ⟨E, hE, heE⟩
    exact ⟨⟨E, hE⟩, heE⟩
  let blockOf : F.edgeFinset → π := fun e => (hex_block e).choose
  have hblockOf_mem : ∀ e : F.edgeFinset, e.1 ∈ (blockOf e).1 := fun e => (hex_block e).choose_spec
  have hblockOf_uniq : ∀ (e : F.edgeFinset) (E : π), e.1 ∈ E.1 → blockOf e = E := by
    intro e E heE
    by_contra hne
    have hne' : (blockOf e).1 ≠ E.1 := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hπ'.2.1 (blockOf e).2 E.2 hne') (hblockOf_mem e) heE
  let mapEdge : ∀ (E : π), Sym2 (Fin (2 * n)) → Sym2 (Fin (2 * n)) := fun E e =>
    e.map (fun x => if hx : x ∈ vertsOf E.1 then ι ⟨E, ⟨x, hx⟩⟩ else x)
  have hmapEdge_pair : ∀ (E : π) {a b : Fin (2 * n)} (hab : s(a, b) ∈ E.1),
      ∃ (ha : a ∈ vertsOf E.1) (hb : b ∈ vertsOf E.1),
        mapEdge E s(a, b) = s(ι ⟨E, ⟨a, ha⟩⟩, ι ⟨E, ⟨b, hb⟩⟩) := by
    intro E a b hab
    have ha : a ∈ vertsOf E.1 := mem_vertsOf.mpr ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩
    have hb : b ∈ vertsOf E.1 := mem_vertsOf.mpr ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩
    refine ⟨ha, hb, ?_⟩
    simp [mapEdge, ha, hb]
  have hmapEdge_mem : ∀ (E : π) {e : Sym2 (Fin (2 * n))} (he : e ∈ E.1),
      mapEdge E e ∈ F'.edgeFinset := by
    intro E e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, hme⟩ := hmapEdge_pair E he
      rw [hme, SimpleGraph.mem_edgeFinset]
      have hab_ne : a ≠ b := (SimpleGraph.mem_edgeFinset.mp ((hπ'.1 E.1 E.2).1 he)).ne
      exact (hblock_adj E ⟨a, ha⟩ ⟨b, hb⟩).mpr ⟨he, fun h => hab_ne (congr_arg Subtype.val h)⟩
  let ψFun : F.edgeFinset → F'.edgeFinset := fun e =>
    ⟨mapEdge (blockOf e) e.1, hmapEdge_mem (blockOf e) (hblockOf_mem e)⟩
  have hψ_inj : Function.Injective ψFun := by
    intro e₁ e₂ h12
    have hval : (ψFun e₁).1 = (ψFun e₂).1 := congr_arg Subtype.val h12
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        obtain ⟨ha₁, hb₁, hm₁⟩ := hmapEdge_pair (blockOf ⟨s(a₁, b₁), he₁⟩) (hblockOf_mem ⟨s(a₁, b₁), he₁⟩)
        obtain ⟨ha₂, hb₂, hm₂⟩ := hmapEdge_pair (blockOf ⟨s(a₂, b₂), he₂⟩) (hblockOf_mem ⟨s(a₂, b₂), he₂⟩)
        change mapEdge _ s(a₁, b₁) = mapEdge _ s(a₂, b₂) at hval
        rw [hm₁, hm₂, Sym2.eq_iff] at hval
        apply Subtype.ext
        change s(a₁, b₁) = s(a₂, b₂)
        rcases hval with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · rw [(hσ_eq hA).2, (hσ_eq hB).2]
        · rw [(hσ_eq hA).2, (hσ_eq hB).2, Sym2.eq_swap]
  have hψ_surj : Function.Surjective ψFun := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have huv : F'.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
      rcases huv with ⟨E, x, y, rfl, rfl, hxy⟩
      have heF : s(x.1, y.1) ∈ F.edgeFinset := (hπ'.1 E.1 E.2).1 hxy.1
      refine ⟨⟨s(x.1, y.1), heF⟩, ?_⟩
      apply Subtype.ext
      have hbk : blockOf ⟨s(x.1, y.1), heF⟩ = E := hblockOf_uniq ⟨s(x.1, y.1), heF⟩ E hxy.1
      change mapEdge (blockOf ⟨s(x.1, y.1), heF⟩) s(x.1, y.1) = s(ι ⟨E, x⟩, ι ⟨E, y⟩)
      rw [hbk]
      simp [mapEdge, x.2, y.2]
  let ψ : F.edgeFinset ≃ F'.edgeFinset := Equiv.ofBijective ψFun ⟨hψ_inj, hψ_surj⟩
  have hF'_card : F'.edgeFinset.card = n := by
    rw [← Fintype.card_coe, ← Fintype.card_congr ψ, Fintype.card_coe, hFcard]
  have hψ_meet : ∀ e₁ e₂ : F.edgeFinset,
      edgesMeet (ψ e₁).1 (ψ e₂).1 ↔ blockOf e₁ = blockOf e₂ ∧ edgesMeet e₁.1 e₂.1 := by
    intro e₁ e₂
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        obtain ⟨ha₁, hb₁, hm₁⟩ := hmapEdge_pair (blockOf ⟨s(a₁, b₁), he₁⟩) (hblockOf_mem ⟨s(a₁, b₁), he₁⟩)
        obtain ⟨ha₂, hb₂, hm₂⟩ := hmapEdge_pair (blockOf ⟨s(a₂, b₂), he₂⟩) (hblockOf_mem ⟨s(a₂, b₂), he₂⟩)
        change edgesMeet (mapEdge _ s(a₁, b₁)) (mapEdge _ s(a₂, b₂)) ↔ _
        rw [hm₁, hm₂, edgesMeet_iff_exists, edgesMeet_iff_exists]
        simp only [Sym2.mem_iff]
        constructor
        · rintro ⟨z, hz1 | hz1, hz2 | hz2⟩
          · obtain ⟨hE, hx⟩ := hσ_eq (hz1.symm.trans hz2)
            exact ⟨hE, a₁, Or.inl rfl, Or.inl hx⟩
          · obtain ⟨hE, hx⟩ := hσ_eq (hz1.symm.trans hz2)
            exact ⟨hE, a₁, Or.inl rfl, Or.inr hx⟩
          · obtain ⟨hE, hx⟩ := hσ_eq (hz1.symm.trans hz2)
            exact ⟨hE, b₁, Or.inr rfl, Or.inl hx⟩
          · obtain ⟨hE, hx⟩ := hσ_eq (hz1.symm.trans hz2)
            exact ⟨hE, b₁, Or.inr rfl, Or.inr hx⟩
        · rintro ⟨hE, x, rfl | rfl, rfl | rfl⟩
          · exact ⟨ι ⟨blockOf ⟨s(x, b₁), he₁⟩, ⟨x, ha₁⟩⟩, Or.inl rfl, Or.inl (hσ_mk hE ha₁ ha₂)⟩
          · exact ⟨ι ⟨blockOf ⟨s(x, b₁), he₁⟩, ⟨x, ha₁⟩⟩, Or.inl rfl, Or.inr (hσ_mk hE ha₁ hb₂)⟩
          · exact ⟨ι ⟨blockOf ⟨s(a₁, x), he₁⟩, ⟨x, hb₁⟩⟩, Or.inr rfl, Or.inl (hσ_mk hE hb₁ ha₂)⟩
          · exact ⟨ι ⟨blockOf ⟨s(a₁, x), he₁⟩, ⟨x, hb₁⟩⟩, Or.inr rfl, Or.inr (hσ_mk hE hb₁ hb₂)⟩
  let imgBlock : π → Finset (Sym2 (Fin (2 * n))) := fun E =>
    (Finset.univ.filter fun e : F.edgeFinset => e.1 ∈ E.1).image (fun e => (ψ e).1)
  have himgBlock_mem : ∀ (E : π) (e : F.edgeFinset), (ψ e).1 ∈ imgBlock E ↔ e.1 ∈ E.1 := by
    intro E e
    simp only [imgBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e₁, he₁, heq⟩
      have : e₁ = e := ψ.injective (Subtype.ext heq)
      rwa [← this]
    · intro he
      exact ⟨e, he, rfl⟩
  have himgBlock_inj : Function.Injective imgBlock := by
    intro E₁ E₂ h12
    obtain ⟨e₀, he₀⟩ := (hπ'.1 E₁.1 E₁.2).2.1
    have he₀F : e₀ ∈ F.edgeFinset := (hπ'.1 E₁.1 E₁.2).1 he₀
    have hmem : (ψ ⟨e₀, he₀F⟩).1 ∈ imgBlock E₂ := by
      rw [← h12, himgBlock_mem]
      exact he₀
    have he₀E₂ : e₀ ∈ E₂.1 := (himgBlock_mem E₂ ⟨e₀, he₀F⟩).mp hmem
    exact (hblockOf_uniq ⟨e₀, he₀F⟩ E₁ he₀).symm.trans (hblockOf_uniq ⟨e₀, he₀F⟩ E₂ he₀E₂)
  have hcompPart_eq : compPart F' = Finset.univ.image imgBlock := by
    have hvert_ne : ∀ E : π, Nonempty (vertsOf E.1) := by
      intro E
      obtain ⟨e₀, he₀⟩ := (hπ'.1 E.1 E.2).2.1
      induction e₀ using Sym2.ind with
      | _ a b => exact ⟨⟨a, mem_vertsOf.mpr ⟨s(a, b), he₀, Sym2.mem_mk_left a b⟩⟩⟩
    have hcomp_eq : ∀ E : π, ∀ x₀ : vertsOf E.1,
        compEdges F' (F'.connectedComponentMk (ι ⟨E, x₀⟩)) = imgBlock E := by
      intro E x₀
      ext e'
      by_cases he' : e' ∈ F'.edgeFinset
      · let e : F.edgeFinset := ψ.symm ⟨e', he'⟩
        have he'_eq : e' = (ψ e).1 := by simp [e]
        rw [he'_eq, himgBlock_mem]
        rcases e with ⟨e, heF⟩
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha, hb, hm⟩ := hmapEdge_pair (blockOf ⟨s(a, b), heF⟩) (hblockOf_mem ⟨s(a, b), heF⟩)
          have hψab : (ψ ⟨s(a, b), heF⟩).1 = s(ι ⟨blockOf ⟨s(a, b), heF⟩, ⟨a, ha⟩⟩,
              ι ⟨blockOf ⟨s(a, b), heF⟩, ⟨b, hb⟩⟩) := hm
          rw [hψab, mem_compEdges_iff (by rw [← hψab]; exact (ψ ⟨s(a, b), heF⟩).2)]
          constructor
          · intro hall
            have haC := hall _ (Sym2.mem_mk_left _ _)
            obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp haC.symm
            obtain ⟨xb, hxb, _, _⟩ := hlift E w x₀ rfl
            have hE : E = blockOf ⟨s(a, b), heF⟩ := congr_arg Sigma.fst (ι.injective hxb)
            rw [hE]
            exact hblockOf_mem ⟨s(a, b), heF⟩
          · intro habE z hz
            have hbk : blockOf ⟨s(a, b), heF⟩ = E := hblockOf_uniq ⟨s(a, b), heF⟩ E habE
            simp only [Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · have hconn := (hπ'.1 E.1 E.2).2.2
              obtain ⟨w⟩ := hconn ⟨a, hbk ▸ ha⟩ x₀
              have hreach : F'.Reachable (ι ⟨blockOf ⟨s(a, b), heF⟩, ⟨a, ha⟩⟩) (ι ⟨E, x₀⟩) := by
                rw [hσ_mk hbk ha (hbk ▸ ha)]
                exact ⟨w.map (fE E)⟩
              exact SimpleGraph.ConnectedComponent.eq.mpr hreach
            · have hconn := (hπ'.1 E.1 E.2).2.2
              obtain ⟨w⟩ := hconn ⟨b, hbk ▸ hb⟩ x₀
              have hreach : F'.Reachable (ι ⟨blockOf ⟨s(a, b), heF⟩, ⟨b, hb⟩⟩) (ι ⟨E, x₀⟩) := by
                rw [hσ_mk hbk hb (hbk ▸ hb)]
                exact ⟨w.map (fE E)⟩
              exact SimpleGraph.ConnectedComponent.eq.mpr hreach
      · simp only [compEdges, Finset.mem_filter, he', false_and, false_iff]
        intro himg
        rcases Finset.mem_image.mp himg with ⟨e, -, rfl⟩
        exact he' (ψ e).2
    ext K
    simp only [compPart, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨C, rfl⟩, ⟨e', he'⟩⟩
      have he'F : e' ∈ F'.edgeFinset := (Finset.mem_filter.mp he').1
      let e := ψ.symm ⟨e', he'F⟩
      let E := blockOf e
      have hx₀ : Nonempty (vertsOf E.1) := hvert_ne E
      let x₀ := hx₀.some
      have he'_in : e' ∈ compEdges F' (F'.connectedComponentMk (ι ⟨E, x₀⟩)) := by
        rw [hcomp_eq E x₀]
        have he'_eq : e' = (ψ e).1 := by simp [e]
        rw [he'_eq, himgBlock_mem]
        exact hblockOf_mem e
      have hCeq : C = F'.connectedComponentMk (ι ⟨E, x₀⟩) := by
        induction e' using Sym2.ind with
        | _ u v =>
          have h1 := (mem_compEdges_iff he'F).mp he' u (Sym2.mem_mk_left u v)
          have h2 := (mem_compEdges_iff he'F).mp he'_in u (Sym2.mem_mk_left u v)
          exact h1.symm.trans h2
      refine ⟨E, ?_⟩
      rw [hCeq, hcomp_eq E x₀]
    · rintro ⟨E, rfl⟩
      let x₀ := (hvert_ne E).some
      refine ⟨⟨F'.connectedComponentMk (ι ⟨E, x₀⟩), hcomp_eq E x₀⟩, ?_⟩
      obtain ⟨e₀, he₀⟩ := (hπ'.1 E.1 E.2).2.1
      have he₀F : e₀ ∈ F.edgeFinset := (hπ'.1 E.1 E.2).1 he₀
      exact ⟨(ψ ⟨e₀, he₀F⟩).1, (himgBlock_mem E ⟨e₀, he₀F⟩).mpr he₀⟩
  have hcompPart_card : (compPart F').card = π.card := by
    rw [hcompPart_eq, Finset.card_image_of_injective _ himgBlock_inj, Finset.card_univ, Fintype.card_coe]
  have hverts_card : (vertsOf F'.edgeFinset).card = n + π.card := by
    rw [vertsOf_edgeFinset_card hF'_acyc hF'_card, hcompPart_card]
  refine ⟨F', hF'_acyc, hF'_card, hverts_card, ?_⟩
  intro G'
  unfold wPart
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ G'.edgeFinset := Finset.mem_powerset.mp hS
  congr 1
  norm_cast
  let ebij : (Fin n ≃ F.edgeFinset) ≃ (Fin n ≃ F'.edgeFinset) :=
    Equiv.equivCongr (Equiv.refl (Fin n)) ψ
  have hebij_apply : ∀ (φ : Fin n ≃ F.edgeFinset) (w : Fin n), ebij φ w = ψ (φ w) :=
    fun _ _ => rfl
  refine Finset.card_bij (fun φ _ => ebij φ) ?_ ?_ ?_
  · intro φ hφ
    rcases (Finset.mem_filter.mp hφ).2 with ⟨hSadm, hpart⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro u v huv
      have hadj : (subGraph G' S).Adj u v := (subGraph_adj_iff hS' u v).mpr huv
      have hCeq : (subGraph G' S).connectedComponentMk u = (subGraph G' S).connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      let C := (subGraph G' S).connectedComponentMk u
      let blk : Finset (Sym2 (Fin (2 * n))) :=
        (Finset.univ.filter fun w : Fin n => (subGraph G' S).connectedComponentMk w = C).image
          (fun w => (φ w).1)
      have hblk_mem : blk ∈ π := by
        rw [← hpart]
        exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
      have hu_mem : (φ u).1 ∈ blk :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hv_mem : (φ v).1 ∈ blk :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCeq.symm⟩, rfl⟩
      have hbk_eq : blockOf (φ u) = blockOf (φ v) :=
        (hblockOf_uniq (φ u) ⟨blk, hblk_mem⟩ hu_mem).trans
          (hblockOf_uniq (φ v) ⟨blk, hblk_mem⟩ hv_mem).symm
      exact (hψ_meet (φ u) (φ v)).mpr ⟨hbk_eq, hSadm u v huv⟩
    · rw [hcompPart_eq]
      ext K
      simp only [partOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, rfl⟩
        let blkF : Finset (Sym2 (Fin (2 * n))) :=
          (Finset.univ.filter fun w : Fin n => (subGraph G' S).connectedComponentMk w = C).image
            (fun w => (φ w).1)
        have hblk_mem : blkF ∈ π := by
          rw [← hpart]
          exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
        refine ⟨⟨blkF, hblk_mem⟩, ?_⟩
        ext e'
        by_cases he' : e' ∈ F'.edgeFinset
        · let e := ψ.symm ⟨e', he'⟩
          have he'_eq : e' = (ψ e).1 := by simp [e]
          rw [he'_eq, himgBlock_mem]
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, blkF,
            hebij_apply]
          constructor
          · rintro ⟨w, hwC, hwe⟩
            have hwe' : φ w = e := Subtype.ext hwe
            exact ⟨w, hwC, by rw [hwe']⟩
          · rintro ⟨w, hwC, hwe⟩
            have : φ w = e := ψ.injective (Subtype.ext hwe)
            exact ⟨w, hwC, by rw [this]⟩
        · constructor
          · intro h
            rcases Finset.mem_image.mp h with ⟨e, -, rfl⟩
            exact absurd (ψ e).2 he'
          · intro h
            rcases Finset.mem_image.mp h with ⟨w, -, rfl⟩
            exact absurd (ψ (φ w)).2 he'
      · rintro ⟨E, rfl⟩
        have hE_in : E.1 ∈ partOf G' F S φ := hpart.symm ▸ E.2
        rcases Finset.mem_image.mp hE_in with ⟨C, -, hCE⟩
        refine ⟨C, ?_⟩
        ext e'
        by_cases he' : e' ∈ F'.edgeFinset
        · let e := ψ.symm ⟨e', he'⟩
          have he'_eq : e' = (ψ e).1 := by simp [e]
          rw [he'_eq, himgBlock_mem, ← hCE]
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hebij_apply]
          constructor
          · rintro ⟨w, hwC, hwe⟩
            have : φ w = e := ψ.injective (Subtype.ext hwe)
            exact ⟨w, hwC, by rw [this]⟩
          · rintro ⟨w, hwC, hwe⟩
            have hwe' : φ w = e := Subtype.ext hwe
            exact ⟨w, hwC, by rw [hwe']⟩
        · constructor
          · intro h
            rcases Finset.mem_image.mp h with ⟨w, -, rfl⟩
            exact absurd (ψ (φ w)).2 he'
          · intro h
            rcases Finset.mem_image.mp h with ⟨e, -, rfl⟩
            exact absurd (ψ e).2 he'
  · intro φ₁ _ φ₂ _ h
    exact ebij.injective h
  · intro φ' hφ'
    rcases (Finset.mem_filter.mp hφ').2 with ⟨hSadm', hpart'⟩
    let φ : Fin n ≃ F.edgeFinset := ebij.symm φ'
    have hφ_eq : ebij φ = φ' := ebij.apply_symm_apply φ'
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hφ_eq⟩
    · intro u v huv
      have hmeet := hSadm' u v huv
      rw [← hφ_eq] at hmeet
      exact ((hψ_meet (φ u) (φ v)).mp hmeet).2
    · rw [hcompPart_eq] at hpart'
      ext E
      constructor
      · intro hE
        rcases Finset.mem_image.mp hE with ⟨C, -, rfl⟩
        let blkF' : Finset (Sym2 (Fin (2 * n))) :=
          (Finset.univ.filter fun w : Fin n => (subGraph G' S).connectedComponentMk w = C).image
            (fun w => (φ' w).1)
        have hblk'_mem : blkF' ∈ Finset.univ.image imgBlock := by
          rw [← hpart']
          exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp hblk'_mem with ⟨E₀, -, hE₀⟩
        have heq_blk : (Finset.univ.filter fun w : Fin n =>
            (subGraph G' S).connectedComponentMk w = C).image (fun w => (φ w).1) = E₀.1 := by
          ext e
          by_cases he : e ∈ F.edgeFinset
          · have hiff : (ψ ⟨e, he⟩).1 ∈ blkF' ↔ (ψ ⟨e, he⟩).1 ∈ imgBlock E₀ := by rw [hE₀]
            rw [himgBlock_mem] at hiff
            rw [← hiff]
            simp only [blkF', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, hwC, hwe⟩
              refine ⟨w, hwC, ?_⟩
              have hpw : φ' w = ψ (φ w) := by rw [← hφ_eq]; rfl
              have hwe' : φ w = ⟨e, he⟩ := Subtype.ext hwe
              rw [hpw, hwe']
            · rintro ⟨w, hwC, hwe⟩
              refine ⟨w, hwC, ?_⟩
              have hpw : φ' w = ψ (φ w) := by rw [← hφ_eq]; rfl
              rw [hpw] at hwe
              exact congr_arg Subtype.val (ψ.injective (Subtype.ext hwe))
          · constructor
            · intro h
              rcases Finset.mem_image.mp h with ⟨w, -, rfl⟩
              exact absurd (φ w).2 he
            · intro h
              exact absurd ((hπ'.1 E₀.1 E₀.2).1 h) he
        rw [heq_blk]
        exact E₀.2
      · intro hE
        have himg_in : imgBlock ⟨E, hE⟩ ∈ partOf G' F' S φ' := by
          rw [hpart']
          exact Finset.mem_image.mpr ⟨⟨E, hE⟩, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp himg_in with ⟨C, -, hCE⟩
        refine Finset.mem_image.mpr ⟨C, Finset.mem_univ _, ?_⟩
        ext e
        by_cases he : e ∈ F.edgeFinset
        · have hiff : (ψ ⟨e, he⟩).1 ∈ imgBlock ⟨E, hE⟩ ↔
              (ψ ⟨e, he⟩).1 ∈ (Finset.univ.filter fun w : Fin n =>
                (subGraph G' S).connectedComponentMk w = C).image (fun w => (φ' w).1) := by
            rw [hCE]
          rw [himgBlock_mem] at hiff
          dsimp only at hiff
          rw [hiff]
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, hwC, hwe⟩
            refine ⟨w, hwC, ?_⟩
            have hpw : φ' w = ψ (φ w) := by rw [← hφ_eq]; rfl
            have hwe' : φ w = ⟨e, he⟩ := Subtype.ext hwe
            rw [hpw, hwe']
          · rintro ⟨w, hwC, hwe⟩
            refine ⟨w, hwC, ?_⟩
            have hpw : φ' w = ψ (φ w) := by rw [← hφ_eq]; rfl
            rw [hpw] at hwe
            exact congr_arg Subtype.val (ψ.injective (Subtype.ext hwe))
        · constructor
          · intro h
            rcases Finset.mem_image.mp h with ⟨w, -, rfl⟩
            exact absurd (φ w).2 he
          · intro h
            exact absurd ((hπ'.1 E hE).1 h) he

private lemma wTop_eq_of_kneserChromatic_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hkh : kneserChromatic G = kneserChromatic H) :
    ∀ (F : SimpleGraph (Fin (2 * n))), F.IsAcyclic → F.edgeFinset.card = n →
      wPart G F (compPart F) = wPart H F (compPart F) := by
  have hstrong : ∀ k : ℕ, ∀ (F : SimpleGraph (Fin (2 * n))),
      F.IsAcyclic → F.edgeFinset.card = n →
      2 * n - (vertsOf F.edgeFinset).card = k →
      wPart G F (compPart F) = wPart H F (compPart F) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro F hF hFcard hk
      have hsumG := kneserChromatic_eForest_eq_sum_wPart G F hFcard
      have hsumH := kneserChromatic_eForest_eq_sum_wPart H F hFcard
      have heq_sum : ∑ π ∈ ecPartFinset F, wPart G F π = ∑ π ∈ ecPartFinset F, wPart H F π := by
        rw [← hsumG, ← hsumH, hkh]
      have hcp_mem : compPart F ∈ ecPartFinset F := compPart_mem_ecPart F
      rw [← Finset.add_sum_erase _ _ hcp_mem, ← Finset.add_sum_erase _ _ hcp_mem] at heq_sum
      have herase_eq : ∑ π ∈ (ecPartFinset F).erase (compPart F), wPart G F π =
          ∑ π ∈ (ecPartFinset F).erase (compPart F), wPart H F π := by
        refine Finset.sum_congr rfl fun π hπ_er => ?_
        have hπ_mem : π ∈ ecPartFinset F := Finset.mem_of_mem_erase hπ_er
        have hπ_ne : π ≠ compPart F := Finset.ne_of_mem_erase hπ_er
        obtain ⟨hle, hiff⟩ := ecPart_card_ge_compPart hπ_mem
        have hlt_card : (compPart F).card < π.card :=
          lt_of_le_of_ne hle (fun heq => hπ_ne (hiff.mp heq))
        obtain ⟨F', hF', hF'card, hF'verts, hF'w⟩ := exists_splitForest F hF hFcard π hπ_mem
        have hFverts := vertsOf_edgeFinset_card hF hFcard
        have hle_2n := (ecPart_sum_vertsOf_le hF hFcard hπ_mem).2
        have hlt_k : 2 * n - (vertsOf F'.edgeFinset).card < k := by omega
        rw [hF'w G, hF'w H]
        exact ih _ hlt_k F' hF' hF'card rfl
      linarith
  intro F hF hFcard
  exact hstrong _ F hF hFcard rfl

private def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin (n + 1))) : Prop :=
  ∃ φ : Fin n ≃ T.edgeFinset, ∀ u v : Fin n, G.Adj u v → edgesMeet (φ u).1 (φ v).1

private def embedGraph {m N : ℕ} (j : Fin m ↪ Fin N) (T : SimpleGraph (Fin m)) :
    SimpleGraph (Fin N) where
  Adj a b := ∃ x y : Fin m, j x = a ∧ j y = b ∧ T.Adj x y
  symm := ⟨by
    rintro a b ⟨x, y, rfl, rfl, hxy⟩
    exact ⟨y, x, rfl, rfl, hxy.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨x, y, hx, hy, hxy⟩
    exact hxy.ne (j.injective (hx.trans hy.symm))⟩

private lemma admissible_iff_of_kneserChromatic_eq {n : ℕ} (hn : 2 ≤ n)
    {G H : SimpleGraph (Fin n)} (hG : G.IsTree) (hH : H.IsTree)
    (hkh : kneserChromatic G = kneserChromatic H)
    (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    Admissible G T ↔ Admissible H T := by
  have hle : n + 1 ≤ 2 * n := by omega
  let j : Fin (n + 1) ↪ Fin (2 * n) := Fin.castLEEmb hle
  let F : SimpleGraph (Fin (2 * n)) := embedGraph j T
  have hF_adj : ∀ x y : Fin (n + 1), F.Adj (j x) (j y) ↔ T.Adj x y := by
    intro x y
    constructor
    · rintro ⟨x', y', hx, hy, hxy⟩
      rw [← j.injective hx, ← j.injective hy]
      exact hxy
    · intro hxy
      exact ⟨x, y, rfl, rfl, hxy⟩
  let gFun : Fin (2 * n) → Fin (n + 1) := fun a =>
    if h : a.val < n + 1 then ⟨a.val, h⟩ else ⟨0, by omega⟩
  have hg_left : ∀ x : Fin (n + 1), gFun (j x) = x := by
    intro x
    ext
    have hval : (j x).val = x.val := rfl
    simp only [gFun, hval, dif_pos x.isLt]
  let gHom : F →g T :=
    ⟨gFun, by
      rintro a b ⟨x, y, rfl, rfl, hxy⟩
      rwa [hg_left x, hg_left y]⟩
  have hF_acyc : F.IsAcyclic := by
    intro v c hc
    have hmem_range : ∀ a ∈ c.support, ∃ x : Fin (n + 1), j x = a := by
      have hwalk_range : ∀ {u w : Fin (2 * n)} (p : F.Walk u w), ¬ p.Nil →
          ∀ a ∈ p.support, ∃ x : Fin (n + 1), j x = a := by
        intro u w p
        induction p with
        | nil => intro hne; exact absurd SimpleGraph.Walk.Nil.nil hne
        | @cons u d w hud p ih =>
          intro _ a ha
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
          rcases ha with rfl | ha'
          · rcases hud with ⟨x, _, rfl, _, _⟩
            exact ⟨x, rfl⟩
          · cases p with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha'
              subst ha'
              rcases hud with ⟨_, y, _, rfl, _⟩
              exact ⟨y, rfl⟩
            | cons hdp p' =>
              exact ih (fun h => by cases h) a ha'
      exact hwalk_range c (fun h => hc.ne_nil (SimpleGraph.Walk.eq_nil_iff_nil.mpr h))
    have hginj : Set.InjOn gFun {a | a ∈ c.support} := by
      intro a ha b hb hab
      rcases hmem_range a ha with ⟨x, rfl⟩
      rcases hmem_range b hb with ⟨y, rfl⟩
      rw [hg_left x, hg_left y] at hab
      rw [hab]
    have hcycT : (c.map gHom).IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        refine hc.edges_nodup.map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have ha₁ : a₁ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₁
            have hb₁ : b₁ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₁
            have ha₂ : a₂ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₂
            have hb₂ : b₂ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₂
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [hginj ha₁ ha₂ hA, hginj hb₁ hb₂ hB]
            · rw [hginj ha₁ hb₂ hA, hginj hb₁ ha₂ hB, Sym2.eq_swap]
      · intro hnil
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hnil
      · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
        refine hc.support_nodup.map_on ?_
        intro a ha b hb hab
        exact hginj (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) hab
    exact hT.isAcyclic (c.map gHom) hcycT
  let ψFun : T.edgeFinset → F.edgeFinset := fun e =>
    ⟨e.1.map j, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset] at he ⊢
        exact (hF_adj x y).mpr he⟩
  have hψ_inj : Function.Injective ψFun := fun e₁ e₂ h =>
    Subtype.ext (Sym2.map.injective j.injective (congr_arg Subtype.val h))
  have hψ_surj : Function.Surjective ψFun := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ a b =>
      rcases SimpleGraph.mem_edgeFinset.mp he' with ⟨x, y, rfl, rfl, hxy⟩
      exact ⟨⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy⟩, rfl⟩
  let ψ : T.edgeFinset ≃ F.edgeFinset := Equiv.ofBijective ψFun ⟨hψ_inj, hψ_surj⟩
  have hT_card : T.edgeFinset.card = n := by
    have h1 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h1
    omega
  have hF_card : F.edgeFinset.card = n := by
    rw [← Fintype.card_coe, ← Fintype.card_congr ψ, Fintype.card_coe, hT_card]
  have hψ_meet : ∀ e₁ e₂ : T.edgeFinset, edgesMeet (ψ e₁).1 (ψ e₂).1 ↔ edgesMeet e₁.1 e₂.1 := by
    intro e₁ e₂
    rw [edgesMeet_iff_exists, edgesMeet_iff_exists]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      rcases Sym2.mem_map.mp hz1 with ⟨x, hx1, rfl⟩
      rcases Sym2.mem_map.mp hz2 with ⟨y, hy2, hxy⟩
      have : x = y := j.injective hxy.symm
      subst this
      exact ⟨x, hx1, hy2⟩
    · rintro ⟨x, hx1, hx2⟩
      exact ⟨j x, Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩
  have hcomp_single : compPart F = {F.edgeFinset} := by
    let jHom : T →g F := ⟨j, fun {x y} hxy => (hF_adj x y).mpr hxy⟩
    let C₀ := F.connectedComponentMk (j ⟨0, by omega⟩)
    have hC₀_eq : compEdges F C₀ = F.edgeFinset := by
      ext e
      by_cases he : e ∈ F.edgeFinset
      · rw [mem_compEdges_iff he]
        simp only [he, iff_true]
        induction e using Sym2.ind with
        | _ a b =>
          rcases SimpleGraph.mem_edgeFinset.mp he with ⟨x, y, rfl, rfl, hxy⟩
          intro z hz
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · obtain ⟨w⟩ := hT.connected x ⟨0, by omega⟩
            exact SimpleGraph.ConnectedComponent.eq.mpr ⟨w.map jHom⟩
          · obtain ⟨w⟩ := hT.connected y ⟨0, by omega⟩
            exact SimpleGraph.ConnectedComponent.eq.mpr ⟨w.map jHom⟩
      · simp [compEdges, he]
    ext K
    simp only [compPart, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨C, rfl⟩, ⟨e, he⟩⟩
      have heF : e ∈ F.edgeFinset := (Finset.mem_filter.mp he).1
      have heC₀ : e ∈ compEdges F C₀ := hC₀_eq.symm ▸ heF
      induction e using Sym2.ind with
      | _ a b =>
        have h1 := (mem_compEdges_iff heF).mp he a (Sym2.mem_mk_left a b)
        have h2 := (mem_compEdges_iff heF).mp heC₀ a (Sym2.mem_mk_left a b)
        rw [h1.symm.trans h2, hC₀_eq]
    · rintro rfl
      refine ⟨⟨C₀, hC₀_eq⟩, ?_⟩
      rw [← Finset.card_pos, hF_card]
      omega
  have hw_tree : ∀ (K : SimpleGraph (Fin n)), K.IsTree →
      wPart K F (compPart F) = (-1 : ℤ) ^ (n - 1) *
        ((Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm K.edgeFinset φ).card : ℤ) := by
    intro K hK
    rw [hcomp_single]
    unfold wPart
    have hK_card : K.edgeFinset.card = n - 1 := by
      have h1 := hK.card_edgeFinset
      rw [Fintype.card_fin] at h1
      omega
    have hpart_iff : ∀ S ∈ K.edgeFinset.powerset, ∀ φ : Fin n ≃ F.edgeFinset,
        partOf K F S φ = {F.edgeFinset} ↔ S = K.edgeFinset := by
      intro S hS φ
      have hS' : S ⊆ K.edgeFinset := Finset.mem_powerset.mp hS
      constructor
      · intro hpart
        have hconn : (subGraph K S).Connected := by
          have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          refine ⟨fun u v => ?_⟩
          have hblk : (Finset.univ.filter fun w : Fin n =>
              (subGraph K S).connectedComponentMk w = (subGraph K S).connectedComponentMk v).image
              (fun w => (φ w).1) ∈ ({F.edgeFinset} : Finset _) := by
            rw [← hpart]
            exact Finset.mem_image.mpr ⟨(subGraph K S).connectedComponentMk v, Finset.mem_univ _, rfl⟩
          rw [Finset.mem_singleton] at hblk
          have hu_in : (φ u).1 ∈ (Finset.univ.filter fun w : Fin n =>
              (subGraph K S).connectedComponentMk w = (subGraph K S).connectedComponentMk v).image
              (fun w => (φ w).1) := hblk.symm ▸ (φ u).2
          rcases Finset.mem_image.mp hu_in with ⟨w, hw, hwu⟩
          have hwu' : w = u := φ.injective (Subtype.ext hwu)
          subst hwu'
          exact SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hw).2
        have hsub_eq : subGraph K S = K := tree_spanning_connected_eq hK (subGraph_le K S) hconn
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [← subGraph_adj_iff hS' u v, hsub_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      · rintro rfl
        have hsub_eq : subGraph K K.edgeFinset = K := by
          ext u v
          rw [subGraph_adj_iff (Finset.Subset.refl _) u v, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet]
        have hpart_eq : partOf K F K.edgeFinset φ =
            (Finset.univ : Finset K.ConnectedComponent).image fun C =>
              (Finset.univ.filter fun v : Fin n => K.connectedComponentMk v = C).image
                (fun v => (φ v).1) := by
          unfold partOf
          rw [hsub_eq]
        rw [hpart_eq]
        ext E
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨C, rfl⟩
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, -, rfl⟩
            exact (φ w).2
          · intro he
            let w := φ.symm ⟨e, he⟩
            obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
            have hv₀' : K.connectedComponentMk v₀ = C := by simpa using hv₀
            have hwC : K.connectedComponentMk w = C := by
              rw [← hv₀']
              exact SimpleGraph.ConnectedComponent.eq.mpr (hK.connected w v₀)
            exact ⟨w, hwC, by simp [w]⟩
        · rintro rfl
          let C₀ := K.connectedComponentMk ⟨0, by omega⟩
          refine ⟨C₀, ?_⟩
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, -, rfl⟩
            exact (φ w).2
          · intro he
            let w := φ.symm ⟨e, he⟩
            exact ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (hK.connected w ⟨0, by omega⟩), by simp [w]⟩
    rw [Finset.sum_eq_single K.edgeFinset]
    · rw [hK_card]
      congr 1
      norm_cast
      congr 1
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpart_iff K.edgeFinset (Finset.mem_powerset.mpr (Finset.Subset.refl _)) φ]
      simp
    · intro S hS hne
      have hempty : (Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset =>
          SAdm S φ ∧ partOf K F S φ = {F.edgeFinset}) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro φ _ h
        exact hne ((hpart_iff S hS φ).mp h.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hnot
  have hw_eq := wTop_eq_of_kneserChromatic_eq hkh F hF_acyc hF_card
  rw [hw_tree G hG, hw_tree H hH] at hw_eq
  have hsign_ne : ((-1 : ℤ) ^ (n - 1)) ≠ 0 := by
    apply pow_ne_zero
    norm_num
  have hcard_eq_int := mul_left_cancel₀ hsign_ne hw_eq
  have hcard_eq : (Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm G.edgeFinset φ).card =
      (Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm H.edgeFinset φ).card := by
    exact_mod_cast hcard_eq_int
  have hadm_iff_pos : ∀ K : SimpleGraph (Fin n),
      Admissible K T ↔
        0 < (Finset.univ.filter fun φ : Fin n ≃ F.edgeFinset => SAdm K.edgeFinset φ).card := by
    intro K
    rw [Finset.card_pos]
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨φ.trans ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩⟩
      exact (hψ_meet (φ u) (φ v)).mpr (hφ u v (SimpleGraph.mem_edgeFinset.mp huv))
    · rintro ⟨φ', hφ'⟩
      have hS := (Finset.mem_filter.mp hφ').2
      refine ⟨φ'.trans ψ.symm, fun u v huv => ?_⟩
      have hmeet : edgesMeet (ψ (ψ.symm (φ' u))).1 (ψ (ψ.symm (φ' v))).1 := by
        simpa using hS u v (SimpleGraph.mem_edgeFinset.mpr huv)
      exact (hψ_meet (ψ.symm (φ' u)) (ψ.symm (φ' v))).mp hmeet
  rw [hadm_iff_pos G, hadm_iff_pos H, hcard_eq]

/-! ### Section 3: Part 2 — Tree reconstruction from minimal admissible trees -/

private def IsRVS {N : ℕ} [NeZero N] (T : SimpleGraph (Fin N)) (a : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j : Fin N, i ≤ j → T.dist (a 0) (a i) ≤ T.dist (a 0) (a j)

private noncomputable def deg {N : ℕ} (T : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (T.Adj v)).card

private lemma deg_eq_degree {N : ℕ} (T : SimpleGraph (Fin N)) (v : Fin N) :
    deg T v = T.degree v := by
  rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private noncomputable def degSeq {N : ℕ} (T : SimpleGraph (Fin N)) (a : Equiv.Perm (Fin N)) :
    Lex (Fin N → ℕ) :=
  toLex (fun i => deg T (a i))

private lemma lex_le_at {N : ℕ} {x y : Lex (Fin N → ℕ)} (h : x ≤ y) (m : Fin N)
    (heq : ∀ i : Fin N, i < m → ofLex x i = ofLex y i) :
    ofLex x m ≤ ofLex y m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rcases hlt with ⟨k, hk_eq, hk_lt⟩
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · exact absurd (heq k hkm) (ne_of_lt hk_lt)
    · exact le_of_lt hk_lt
    · exact le_of_eq (hk_eq m hmk)

private lemma exists_rvs_of_root {N : ℕ} [NeZero N] {T : SimpleGraph (Fin N)}
    (hT : T.Connected) (r : Fin N) :
    ∃ a : Equiv.Perm (Fin N), IsRVS T a ∧ a 0 = r := by
  let f : Fin N → ℕ := fun v => T.dist r v
  let a : Equiv.Perm (Fin N) := Tuple.sort f
  have hmono : Monotone (f ∘ a) := Tuple.monotone_sort f
  have ha0 : a 0 = r := by
    have hle : f (a 0) ≤ f (a (a.symm r)) := hmono (Fin.zero_le _)
    simp only [f, Equiv.apply_symm_apply, SimpleGraph.dist_self] at hle
    have h0 : T.dist r (a 0) = 0 := Nat.eq_zero_of_le_zero hle
    exact ((hT r (a 0)).dist_eq_zero_iff.mp h0).symm
  refine ⟨a, fun i j hij => ?_, ha0⟩
  rw [ha0]
  exact hmono hij

private noncomputable def rvsDegSet {N : ℕ} [NeZero N] (T : SimpleGraph (Fin N)) :
    Finset (Lex (Fin N → ℕ)) :=
  (Finset.univ.filter (IsRVS T)).image (degSeq T)

private lemma rvsDegSet_nonempty {N : ℕ} [NeZero N] {T : SimpleGraph (Fin N)} (hT : T.IsTree) :
    (rvsDegSet T).Nonempty := by
  obtain ⟨a, ha, _⟩ := exists_rvs_of_root hT.connected 0
  exact ⟨degSeq T a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩

private noncomputable def minDegSeq {N : ℕ} [NeZero N] (T : SimpleGraph (Fin N)) (hT : T.IsTree) :
    Lex (Fin N → ℕ) :=
  (rvsDegSet T).min' (rvsDegSet_nonempty hT)

private lemma minDegSeq_le {N : ℕ} [NeZero N] {T : SimpleGraph (Fin N)} (hT : T.IsTree)
    {a : Equiv.Perm (Fin N)} (ha : IsRVS T a) :
    minDegSeq T hT ≤ degSeq T a :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))

private lemma exists_minDegSeq_rvs {N : ℕ} [NeZero N] {T : SimpleGraph (Fin N)} (hT : T.IsTree) :
    ∃ a : Equiv.Perm (Fin N), IsRVS T a ∧ degSeq T a = minDegSeq T hT := by
  have hmem : minDegSeq T hT ∈ rvsDegSet T := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨a, ha, hdeg⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2, hdeg⟩

private lemma minDegSeq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {T : SimpleGraph (Fin N)} (hT : T.IsTree) :
    ofLex (minDegSeq T hT) 0 = 1 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, ha, ha0⟩ := exists_rvs_of_root hT.connected r
  have hle : minDegSeq T hT ≤ degSeq T a := minDegSeq_le hT ha
  have hle0 : ofLex (minDegSeq T hT) 0 ≤ 1 := by
    have h1 := lex_le_at hle 0 (fun i hi => absurd hi (Fin.not_lt_zero i))
    simp only [degSeq, ofLex_toLex] at h1
    rw [ha0, deg_eq_degree] at h1
    omega
  obtain ⟨b, -, hb⟩ := exists_minDegSeq_rvs hT
  have hpos : 0 < ofLex (minDegSeq T hT) 0 := by
    rw [← hb, degSeq, ofLex_toLex, deg_eq_degree]
    exact connected_degree_pos hT.connected (b 0)
  omega

private def extSeq {n : ℕ} [NeZero n] (x : Lex (Fin n → ℕ)) : Lex (Fin (n + 1) → ℕ) :=
  toLex (Fin.cases 1 (fun j : Fin n => if j = 0 then 2 else ofLex x j))

private lemma le_of_extSeq_le {n : ℕ} [NeZero n] {y x : Lex (Fin n → ℕ)}
    (hy0 : ofLex y 0 = 1) (hx0 : ofLex x 0 = 1) (h : extSeq y ≤ extSeq x) : y ≤ x := by
  rcases eq_or_lt_of_le h with heq | hlt
  · apply le_of_eq
    apply ofLex.injective
    funext j
    by_cases hj : j = 0
    · subst hj; exact hy0.trans hx0.symm
    · have hsucc := congr_fun (congr_arg ofLex heq) j.succ
      simpa [extSeq, hj] using hsucc
  · apply le_of_lt
    rcases hlt with ⟨k, hk_eq, hk_lt⟩
    cases k using Fin.cases with
    | zero =>
      simp [extSeq] at hk_lt
    | succ j =>
      by_cases hj : j = 0
      · subst hj
        change (Fin.cases 1 (fun j : Fin n => if j = 0 then 2 else ofLex y j) : Fin (n + 1) → ℕ)
            (Fin.succ 0) <
          (Fin.cases 1 (fun j : Fin n => if j = 0 then 2 else ofLex x j) : Fin (n + 1) → ℕ)
            (Fin.succ 0) at hk_lt
        simp only [Fin.cases_succ, ite_true] at hk_lt
        exact absurd hk_lt (lt_irrefl _)
      · refine ⟨j, ?_, ?_⟩
        · intro i hij
          by_cases hi : i = 0
          · subst hi; exact hy0.trans hx0.symm
          · have h1 := hk_eq i.succ (Fin.succ_lt_succ_iff.mpr hij)
            simpa [extSeq, hi] using h1
        · change (Fin.cases 1 (fun j : Fin n => if j = 0 then 2 else ofLex y j) : Fin (n + 1) → ℕ)
              j.succ <
            (Fin.cases 1 (fun j : Fin n => if j = 0 then 2 else ofLex x j) : Fin (n + 1) → ℕ)
              j.succ at hk_lt
          simp only [Fin.cases_succ, if_neg hj] at hk_lt
          exact hk_lt

private def attachLeafGraph {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (a : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj x y :=
    (x = 0 ∧ y = (0 : Fin n).succ) ∨
    (x = (0 : Fin n).succ ∧ y = 0) ∨
    ∃ i j : Fin n, x = i.succ ∧ y = j.succ ∧ G.Adj (a i) (a j)
  symm := ⟨by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨j, i, rfl, rfl, hij.symm⟩)⟩
  loopless := ⟨by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, j, h1, h2, hij⟩)
    · exact Fin.succ_ne_zero 0 (h2.symm.trans h1)
    · exact Fin.succ_ne_zero 0 (h1.symm.trans h2)
    · have : i = j := Fin.succ_injective _ (h1.symm.trans h2)
      subst this
      exact G.loopless.irrefl _ hij⟩

private lemma exists_admissible_tree_le {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    letI : NeZero n := ⟨by omega⟩
    ∃ T' : SimpleGraph (Fin (n + 1)),
      T'.IsTree ∧ IsRVS T' 1 ∧ Admissible G T' ∧ degSeq T' 1 = extSeq (minDegSeq G hG) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha_rvs, ha_deg⟩ := exists_minDegSeq_rvs hG
  have ha0_deg : G.degree (a 0) = 1 := by
    have h0 := minDegSeq_zero hn hG
    rw [← ha_deg, degSeq, ofLex_toLex, deg_eq_degree] at h0
    exact h0
  let T' : SimpleGraph (Fin (n + 1)) := attachLeafGraph G a
  have hT'_zero_adj : ∀ z : Fin (n + 1), T'.Adj 0 z ↔ z = (0 : Fin n).succ := by
    intro z
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨i, _, h0, _, _⟩)
      · rfl
      · exact absurd h0.symm (Fin.succ_ne_zero 0)
      · exact absurd h0.symm (Fin.succ_ne_zero i)
    · rintro rfl
      exact Or.inl ⟨rfl, rfl⟩
  have hT'_succ_adj : ∀ i j : Fin n, T'.Adj i.succ j.succ ↔ G.Adj (a i) (a j) := by
    intro i j
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, h0⟩ | ⟨i', j', hi, hj, hij⟩)
      · exact absurd h0 (Fin.succ_ne_zero i)
      · exact absurd h0 (Fin.succ_ne_zero j)
      · have hi' : i = i' := Fin.succ_injective _ hi
        have hj' : j = j' := Fin.succ_injective _ hj
        subst hi'; subst hj'
        exact hij
    · intro hij
      exact Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩)
  let embG : G →g T' :=
    ⟨fun v => (a.symm v).succ, fun {u v} huv => by
      rw [hT'_succ_adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact huv⟩
  have hembG_inj : Function.Injective embG := fun u v huv =>
    a.symm.injective (Fin.succ_injective _ huv)
  have hT'_conn : T'.Connected := by
    refine ⟨fun x y => ?_⟩
    have hreach0 : ∀ z : Fin (n + 1), T'.Reachable 0 z := by
      intro z
      cases z using Fin.cases with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ i =>
        have h01a : T'.Adj 0 (0 : Fin n).succ := Or.inl ⟨rfl, rfl⟩
        have h01 : T'.Reachable 0 (0 : Fin n).succ := h01a.reachable
        obtain ⟨w⟩ := hG.connected (a 0) (a i)
        have h1i : T'.Reachable (0 : Fin n).succ i.succ := by
          have hw := w.map embG
          simpa [embG] using hw.reachable
        exact h01.trans h1i
    exact (hreach0 x).symm.trans (hreach0 y)
  have hT'_acyc : T'.IsAcyclic := by
    intro v c hc
    have hno0 : (0 : Fin (n + 1)) ∉ c.support := by
      intro h0mem
      let c0 := c.rotate 0 h0mem
      have hc0 : c0.IsCycle := hc.rotate h0mem
      cases hceq : c0 with
      | nil => exact hc0.ne_nil hceq
      | @cons _ u _ h0u w =>
        have hu : u = (0 : Fin n).succ := (hT'_zero_adj u).mp h0u
        subst hu
        cases hw : w.reverse with
        | @cons _ u' _ h0u' w' =>
          have hu' : u' = (0 : Fin n).succ := (hT'_zero_adj u').mp h0u'
          subst hu'
          have hnodup := hc0.edges_nodup
          rw [hceq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          have hmem_rev : s((0 : Fin (n + 1)), (0 : Fin n).succ) ∈ w.reverse.edges := by
            rw [hw, SimpleGraph.Walk.edges_cons]
            exact List.mem_cons_self
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
          exact hnodup.1 hmem_rev
    have hlift : ∀ {x y : Fin (n + 1)} (p : T'.Walk x y), (0 : Fin (n + 1)) ∉ p.support →
        ∀ (i j : Fin n) (hx : embG (a i) = x) (hy : embG (a j) = y),
          ∃ q : G.Walk (a i) (a j), (q.map embG).copy hx hy = p := by
      intro x y p
      induction p with
      | nil =>
        intro _ i j hx hy
        have hij : i = j := a.injective (hembG_inj (hx.trans hy.symm))
        subst hij; subst hx
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x z y hxz p ih =>
        intro hp i j hx hy
        have hp' : (0 : Fin (n + 1)) ∉ p.support := fun h => hp (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x h)
        have hz0 : z ≠ 0 := fun h => hp' (h ▸ SimpleGraph.Walk.start_mem_support p)
        cases z using Fin.cases with
        | zero => exact absurd rfl hz0
        | succ k =>
          have hzk : embG (a k) = k.succ := by simp [embG]
          have hxi : x = i.succ := by rw [← hx]; simp [embG]
          have hik : G.Adj (a i) (a k) := (hT'_succ_adj i k).mp (hxi ▸ hxz)
          obtain ⟨q, hq⟩ := ih hp' k j hzk hy
          refine ⟨SimpleGraph.Walk.cons hik q, ?_⟩
          subst hx; subst hy
          have hcons_copy : ∀ {u₁ u₂ v : Fin (n + 1)} (hu : u₁ = u₂)
              (h₁ : T'.Adj (embG (a i)) u₁) (h₂ : T'.Adj (embG (a i)) u₂) (p' : T'.Walk u₁ v),
              (SimpleGraph.Walk.cons h₁ p').copy rfl rfl = SimpleGraph.Walk.cons h₂ (p'.copy hu rfl) := by
            rintro _ _ _ rfl _ _ _; rfl
          rw [SimpleGraph.Walk.map_cons, hcons_copy hzk _ hxz (q.map embG), hq]
    cases v using Fin.cases with
    | zero => exact absurd (SimpleGraph.Walk.start_mem_support c) hno0
    | succ i =>
      have hi : embG (a i) = i.succ := by simp [embG]
      obtain ⟨q, hq⟩ := hlift c hno0 i i hi hi
      have hqmap : (q.map embG).IsCycle := by
        have : ∀ {u₁ u₂ : Fin (n + 1)} (p : T'.Walk u₁ u₁) (hu : u₁ = u₂),
            (p.copy hu hu).IsCycle → p.IsCycle := by
          rintro _ _ p rfl h; exact h
        exact this (q.map embG) hi (hq.symm ▸ hc)
      have hq_cyc : q.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hnd := hqmap.edges_nodup
          rw [SimpleGraph.Walk.edges_map] at hnd
          exact List.Nodup.of_map _ hnd
        · intro hnil
          subst hnil
          exact hqmap.ne_nil rfl
        · have hnd := hqmap.support_nodup
          rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnd
          exact List.Nodup.of_map _ hnd
      exact hG.isAcyclic q hq_cyc
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  have hT'_dist : ∀ i : Fin n, T'.dist 0 i.succ = G.dist (a 0) (a i) + 1 := by
    intro i
    obtain ⟨w, hw, _⟩ := hG.existsUnique_path (a 0) (a i)
    have hwlen : w.length = G.dist (a 0) (a i) := tree_unique_path_length hG w hw
    have hw_map_path : (w.map embG).IsPath := hw.map hembG_inj
    have h0_not : (0 : Fin (n + 1)) ∉ (w.map embG).support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨v, -, hv⟩
      exact Fin.succ_ne_zero _ hv
    have h1 : embG (a 0) = (0 : Fin n).succ := by simp [embG]
    have h2 : embG (a i) = i.succ := by simp [embG]
    let hw_copy : T'.Walk (0 : Fin n).succ i.succ := (w.map embG).copy h1 h2
    have hw_copy_path : hw_copy.IsPath := by
      have hcp : ∀ {u₁ u₂ v₁ v₂ : Fin (n + 1)} (p : T'.Walk u₁ v₁) (hp : p.IsPath)
          (hu : u₁ = u₂) (hv : v₁ = v₂), (p.copy hu hv).IsPath := by
        rintro _ _ _ _ p hp rfl rfl; exact hp
      exact hcp (w.map embG) hw_map_path h1 h2
    have h0_not' : (0 : Fin (n + 1)) ∉ hw_copy.support := by
      have hsup : hw_copy.support = (w.map embG).support := SimpleGraph.Walk.support_copy _ h1 h2
      rw [hsup]
      exact h0_not
    have h01a : T'.Adj 0 (0 : Fin n).succ := Or.inl ⟨rfl, rfl⟩
    have hcons_path : (SimpleGraph.Walk.cons h01a hw_copy).IsPath := hw_copy_path.cons h0_not'
    have hlen := tree_unique_path_length hT'_tree _ hcons_path
    have hlen1 : (SimpleGraph.Walk.cons h01a hw_copy).length = hw_copy.length + 1 := rfl
    have hlen2 : hw_copy.length = w.length := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    omega
  have hT'_rvs : IsRVS T' 1 := by
    intro x y hxy
    simp only [Equiv.Perm.coe_one, id_eq]
    cases x using Fin.cases with
    | zero => simp
    | succ i =>
      cases y using Fin.cases with
      | zero => exact absurd hxy (not_le_of_gt (Fin.succ_pos i))
      | succ j =>
        rw [hT'_dist i, hT'_dist j]
        have hij : i ≤ j := Fin.succ_le_succ_iff.mp hxy
        exact Nat.add_le_add_right (ha_rvs i j hij) 1
  have hT'_deg : degSeq T' 1 = extSeq (minDegSeq G hG) := by
    apply ofLex.injective
    funext x
    simp only [degSeq, extSeq, ofLex_toLex, Equiv.Perm.coe_one, id_eq, deg_eq_degree]
    cases x using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      have hnb : T'.neighborFinset 0 = {(0 : Fin n).succ} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact hT'_zero_adj z
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    | succ i =>
      simp only [Fin.cases_succ]
      by_cases hi : i = 0
      · subst hi
        simp only [ite_true]
        have hnb : T'.neighborFinset (0 : Fin n).succ =
            insert 0 ((G.neighborFinset (a 0)).image embG) := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          cases z using Fin.cases with
          | zero =>
            simp only [true_or, iff_true]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | succ j =>
            simp only [Fin.succ_ne_zero, false_or, hT'_succ_adj]
            constructor
            · intro h
              exact ⟨a j, h, by simp [embG]⟩
            · rintro ⟨v, hv, hveq⟩
              have : a j = v := by
                have := Fin.succ_injective _ hveq
                exact (a.symm.injective (by simpa [embG] using this)).symm
              rwa [this]
        have h0not : (0 : Fin (n + 1)) ∉ (G.neighborFinset (a 0)).image embG := by
          rw [Finset.mem_image]
          rintro ⟨v, -, hv⟩
          exact Fin.succ_ne_zero _ hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem h0not,
          Finset.card_image_of_injective _ hembG_inj, SimpleGraph.card_neighborFinset_eq_degree,
          ha0_deg]
      · simp only [if_neg hi]
        have hnb : T'.neighborFinset i.succ = (G.neighborFinset (a i)).image embG := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          cases z using Fin.cases with
          | zero =>
            constructor
            · intro h
              have := (hT'_zero_adj i.succ).mp h.symm
              exact absurd (Fin.succ_injective _ this) hi
            · rintro ⟨v, -, hv⟩
              exact absurd hv (Fin.succ_ne_zero _)
          | succ j =>
            rw [hT'_succ_adj]
            constructor
            · intro h
              exact ⟨a j, h, by simp [embG]⟩
            · rintro ⟨v, hv, hveq⟩
              have : a j = v := by
                have := Fin.succ_injective _ hveq
                exact (a.symm.injective (by simpa [embG] using this)).symm
              rwa [this]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
          Finset.card_image_of_injective _ hembG_inj, SimpleGraph.card_neighborFinset_eq_degree]
        have := congr_fun (congr_arg ofLex ha_deg) i
        simpa [degSeq, deg_eq_degree] using this
  have hT'_adm : Admissible G T' := by
    let parG : ∀ v : Fin n, v ≠ a 0 → Fin n := fun v hv =>
      (tree_existsUnique_parent hG (a 0) v hv).choose
    have hparG_spec : ∀ v (hv : v ≠ a 0),
        G.Adj (parG v hv) v ∧ G.dist (a 0) (parG v hv) + 1 = G.dist (a 0) v :=
      fun v hv => (tree_existsUnique_parent hG (a 0) v hv).choose_spec.1
    have hparG_uniq : ∀ v (hv : v ≠ a 0) p,
        G.Adj p v ∧ G.dist (a 0) p + 1 = G.dist (a 0) v → p = parG v hv :=
      fun v hv p hp => (tree_existsUnique_parent hG (a 0) v hv).choose_spec.2 p hp
    let φFun : Fin n → T'.edgeFinset := fun v =>
      if hv : v = a 0 then
        ⟨s(0, (0 : Fin n).succ), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      else
        ⟨s(embG (parG v hv), embG v),
          SimpleGraph.mem_edgeFinset.mpr (embG.map_rel (hparG_spec v hv).1)⟩
    have hφ_mem : ∀ v : Fin n, embG v ∈ (φFun v).1 := by
      intro v
      by_cases hv : v = a 0
      · subst hv
        have hemb0 : embG (a 0) = (0 : Fin n).succ := by simp [embG]
        simp only [φFun, dif_pos rfl, hemb0]
        exact Sym2.mem_mk_right _ _
      · simp only [φFun, dif_neg hv]
        exact Sym2.mem_mk_right _ _
    have hφ_inj : Function.Injective φFun := by
      intro u v huv
      have hval : (φFun u).1 = (φFun v).1 := congr_arg Subtype.val huv
      by_cases hu : u = a 0
      · by_cases hv : v = a 0
        · exact hu.trans hv.symm
        · simp only [φFun, dif_pos hu, dif_neg hv] at hval
          have h0in : (0 : Fin (n + 1)) ∈ s(embG (parG v hv), embG v) := by
            rw [← hval]
            exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at h0in
          rcases h0in with h | h
          · exact absurd h.symm (Fin.succ_ne_zero _)
          · exact absurd h.symm (Fin.succ_ne_zero _)
      · by_cases hv : v = a 0
        · simp only [φFun, dif_neg hu, dif_pos hv] at hval
          have h0in : (0 : Fin (n + 1)) ∈ s(embG (parG u hu), embG u) := by
            rw [hval]
            exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at h0in
          rcases h0in with h | h
          · exact absurd h.symm (Fin.succ_ne_zero _)
          · exact absurd h.symm (Fin.succ_ne_zero _)
        · simp only [φFun, dif_neg hu, dif_neg hv, Sym2.eq_iff] at hval
          rcases hval with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact hembG_inj h2
          · have hp1 : parG u hu = v := hembG_inj h1
            have hp2 : u = parG v hv := hembG_inj h2
            have hd1 := (hparG_spec u hu).2
            have hd2 := (hparG_spec v hv).2
            rw [hp1] at hd1
            rw [← hp2] at hd2
            omega
    have hcard : Fintype.card (Fin n) = Fintype.card T'.edgeFinset := by
      have h1 := hT'_tree.card_edgeFinset
      rw [Fintype.card_fin] at h1
      rw [Fintype.card_fin, Fintype.card_coe]
      omega
    let φ : Fin n ≃ T'.edgeFinset :=
      Equiv.ofBijective φFun ((Fintype.bijective_iff_injective_and_card φFun).mpr ⟨hφ_inj, hcard⟩)
    refine ⟨φ, fun u v huv => ?_⟩
    rcases tree_adj_dist_diff hG (a 0) u v huv with hdv | hdu
    · have hv0 : v ≠ a 0 := by
        intro h; subst h; simp at hdv
      have hpar : u = parG v hv0 := hparG_uniq v hv0 u ⟨huv, hdv.symm⟩
      rw [edgesMeet_iff_exists]
      refine ⟨embG u, hφ_mem u, ?_⟩
      change embG u ∈ (φFun v).1
      simp only [φFun, dif_neg hv0, ← hpar]
      exact Sym2.mem_mk_left _ _
    · have hu0 : u ≠ a 0 := by
        intro h; subst h; simp at hdu
      have hpar : v = parG u hu0 := hparG_uniq u hu0 v ⟨huv.symm, hdu.symm⟩
      rw [edgesMeet_iff_exists]
      refine ⟨embG v, ?_, hφ_mem v⟩
      change embG v ∈ (φFun u).1
      simp only [φFun, dif_neg hu0, ← hpar]
      exact Sym2.mem_mk_left _ _
  exact ⟨T', hT'_tree, hT'_rvs, hT'_adm, hT'_deg⟩

private lemma iso_of_min_admissible_tree {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hRVS : IsRVS T 1) (hAdm : Admissible G T)
    (hDeg : letI : NeZero n := ⟨by omega⟩; degSeq T 1 ≤ extSeq (minDegSeq G hG)) :
    Nonempty (G ≃g T.comap Fin.succ) := by
  have : NeZero n := ⟨by omega⟩
  let x₀ : Lex (Fin n → ℕ) := minDegSeq G hG
  have hx₀ : ofLex x₀ 0 = 1 := minDegSeq_zero hn hG
  have hDeg' : degSeq T 1 ≤ extSeq x₀ := hDeg
  -- Unique parent of every nonzero vertex in T satisfies p < y
  let parT : Fin n → Fin (n + 1) := fun i =>
    (tree_existsUnique_parent hT 0 i.succ (Fin.succ_ne_zero i)).choose
  have hparT_spec : ∀ i : Fin n, T.Adj (parT i) i.succ ∧ T.dist 0 (parT i) + 1 = T.dist 0 i.succ :=
    fun i => (tree_existsUnique_parent hT 0 i.succ (Fin.succ_ne_zero i)).choose_spec.1
  have hparT_uniq : ∀ (i : Fin n) (p : Fin (n + 1)),
      T.Adj p i.succ ∧ T.dist 0 p + 1 = T.dist 0 i.succ → p = parT i :=
    fun i p hp => (tree_existsUnique_parent hT 0 i.succ (Fin.succ_ne_zero i)).choose_spec.2 p hp
  have hparT_lt : ∀ i : Fin n, parT i < i.succ := by
    intro i
    by_contra hnot
    have hle : i.succ ≤ parT i := le_of_not_gt hnot
    have hd := hRVS i.succ (parT i) hle
    simp only [Equiv.Perm.coe_one, id_eq] at hd
    have hsp := (hparT_spec i).2
    omega
  have hadj_lt_eq_parT : ∀ (a : Fin (n + 1)) (i : Fin n),
      T.Adj a i.succ → a < i.succ → a = parT i := by
    intro a i hai halt
    refine hparT_uniq i a ⟨hai, ?_⟩
    rcases tree_adj_dist_diff hT 0 a i.succ hai with h1 | h2
    · exact h1.symm
    · have hle := hRVS a i.succ (le_of_lt halt)
      simp only [Equiv.Perm.coe_one, id_eq] at hle
      omega
  -- Degree of 0 is 1, parT 0 = 0, and 0 is adjacent only to 0.succ
  have hdeg0 : T.degree 0 = 1 := by
    have hle : T.degree 0 ≤ 1 := by
      have h1 := lex_le_at hDeg' 0 (fun i hi => absurd hi (Fin.not_lt_zero i))
      simp only [degSeq, extSeq, ofLex_toLex, Equiv.Perm.coe_one, id_eq, Fin.cases_zero,
        deg_eq_degree] at h1
      exact h1
    have hpos : 0 < T.degree 0 := connected_degree_pos hT.connected 0
    omega
  have hparT0 : parT 0 = 0 := by
    have hlt : (parT 0).val < (0 : Fin n).succ.val := hparT_lt 0
    simp only [Fin.val_succ, Fin.val_zero] at hlt
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  have hT_adj0 : ∀ z : Fin (n + 1), T.Adj 0 z ↔ z = (0 : Fin n).succ := by
    have h01 : T.Adj 0 (0 : Fin n).succ := hparT0 ▸ (hparT_spec 0).1
    have hnb : T.neighborFinset 0 = {(0 : Fin n).succ} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · rw [Finset.singleton_subset_iff, SimpleGraph.mem_neighborFinset]
        exact h01
      · rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdeg0]
    intro z
    rw [← SimpleGraph.mem_neighborFinset, hnb, Finset.mem_singleton]
  have hparT_ne0 : ∀ i : Fin n, i ≠ 0 → parT i ≠ 0 := by
    intro i hi h0
    have hadj : T.Adj 0 i.succ := h0 ▸ (hparT_spec i).1
    have heq := (hT_adj0 i.succ).mp hadj
    exact hi (Fin.succ_injective _ heq)
  -- Degree of 0.succ is 2, and its neighbors are 0 and (1 : Fin n).succ
  let oneF : Fin n := ⟨1, by omega⟩
  have hparT_one : parT oneF = (0 : Fin n).succ := by
    have hlt : (parT oneF).val < oneF.succ.val := hparT_lt oneF
    rw [Fin.val_succ] at hlt
    have hone_val : oneF.val = 1 := rfl
    rw [hone_val] at hlt
    have hne : parT oneF ≠ 0 := hparT_ne0 oneF (by intro h; have := congr_arg Fin.val h; simp [oneF] at this)
    have hpos : 0 < (parT oneF).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    exact Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]; omega)
  have hdeg1 : T.degree (0 : Fin n).succ = 2 := by
    have hle : T.degree (0 : Fin n).succ ≤ 2 := by
      have h1 := lex_le_at hDeg' (0 : Fin n).succ (fun i hi => by
        have hi0 : i = 0 := Fin.ext (by
          have hlt : i.val < (0 : Fin n).succ.val := hi
          simp only [Fin.val_succ, Fin.val_zero] at hlt
          simp only [Fin.val_zero]
          omega)
        subst hi0
        simp only [degSeq, extSeq, ofLex_toLex, Equiv.Perm.coe_one, id_eq, Fin.cases_zero,
          deg_eq_degree]
        exact hdeg0)
      rw [degSeq, extSeq, ofLex_toLex, ofLex_toLex, Fin.cases_succ] at h1
      simp only [Equiv.Perm.coe_one, id_eq, ite_true, deg_eq_degree] at h1
      exact h1
    have hsub : ({0, oneF.succ} : Finset (Fin (n + 1))) ⊆ T.neighborFinset (0 : Fin n).succ := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ((hT_adj0 _).mpr rfl).symm
      · exact hparT_one ▸ (hparT_spec oneF).1
    have hcard2 : 2 ≤ T.degree (0 : Fin n).succ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne01 : (0 : Fin (n + 1)) ≠ oneF.succ := (Fin.succ_ne_zero oneF).symm
      calc 2 = ({0, oneF.succ} : Finset (Fin (n + 1))).card := (Finset.card_pair hne01).symm
        _ ≤ (T.neighborFinset (0 : Fin n).succ).card := Finset.card_le_card hsub
    omega
  have hT_adj1 : ∀ z : Fin (n + 1), T.Adj (0 : Fin n).succ z ↔ z = 0 ∨ z = oneF.succ := by
    have hsub : ({0, oneF.succ} : Finset (Fin (n + 1))) ⊆ T.neighborFinset (0 : Fin n).succ := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ((hT_adj0 _).mpr rfl).symm
      · exact hparT_one ▸ (hparT_spec oneF).1
    have heq : T.neighborFinset (0 : Fin n).succ = {0, oneF.succ} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_pair (Fin.succ_ne_zero oneF).symm, SimpleGraph.card_neighborFinset_eq_degree, hdeg1]
    intro z
    rw [← SimpleGraph.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  -- Properties of T₀ := T.comap Fin.succ
  let T₀ : SimpleGraph (Fin n) := T.comap Fin.succ
  have hno0_path : ∀ {i j : Fin n} (p : T.Walk i.succ j.succ), p.IsPath → (0 : Fin (n + 1)) ∉ p.support := by
    intro i j p hp h0
    let htake := p.takeUntil 0 h0
    let hdrop := p.dropUntil 0 h0
    have hspec := SimpleGraph.Walk.take_spec p h0
    have hsupp : p.support = htake.support ++ hdrop.support.tail := by
      conv_lhs => rw [← hspec]
      exact SimpleGraph.Walk.support_append htake hdrop
    have hnodup := hp.support_nodup
    rw [hsupp, List.nodup_append] at hnodup
    have h1_in_take : (0 : Fin n).succ ∈ htake.support := by
      cases htr : htake.reverse with
      | @cons _ u _ h0u _ =>
        have hu : u = (0 : Fin n).succ := (hT_adj0 u).mp h0u
        subst hu
        have hmem_rev : (0 : Fin n).succ ∈ htake.reverse.support := by
          rw [htr, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
    have h1_in_drop : (0 : Fin n).succ ∈ hdrop.support.tail := by
      cases hdrop with
      | @cons _ u _ h0u w =>
        have hu : u = (0 : Fin n).succ := (hT_adj0 u).mp h0u
        subst hu
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact SimpleGraph.Walk.start_mem_support w
    exact hnodup.2.2 _ h1_in_take _ h1_in_drop rfl
  have hlift_walk : ∀ {i j : Fin n} (p : T.Walk i.succ j.succ), (0 : Fin (n + 1)) ∉ p.support →
      ∃ q : T₀.Walk i j, q.map ⟨Fin.succ, fun h => h⟩ = p := by
    have hrec : ∀ {a b : Fin (n + 1)} (p : T.Walk a b), (0 : Fin (n + 1)) ∉ p.support →
        ∀ (i j : Fin n) (ha : i.succ = a) (hb : j.succ = b),
          ∃ q : T₀.Walk i j, (q.map ⟨Fin.succ, fun h => h⟩).copy ha hb = p := by
      intro a b p
      induction p with
      | nil =>
        intro _ i j ha hb
        have hij : i = j := Fin.succ_injective _ (ha.trans hb.symm)
        subst hij; subst ha
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons a d b had p ih =>
        intro hp i j ha hb
        have hp' : (0 : Fin (n + 1)) ∉ p.support := fun h =>
          hp (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a h)
        have hd0 : d ≠ 0 := fun h => hp' (h ▸ SimpleGraph.Walk.start_mem_support p)
        cases d using Fin.cases with
        | zero => exact absurd rfl hd0
        | succ k =>
          obtain ⟨q, hq⟩ := ih hp' k j rfl hb
          have hik : T₀.Adj i k := by
            change T.Adj i.succ k.succ
            rwa [ha]
          refine ⟨SimpleGraph.Walk.cons hik q, ?_⟩
          subst ha; subst hb
          rw [SimpleGraph.Walk.copy_rfl_rfl] at hq ⊢
          exact congr_arg (SimpleGraph.Walk.cons had) hq
    intro i j p hp
    obtain ⟨q, hq⟩ := hrec p hp i j rfl rfl
    exact ⟨q, by simpa [SimpleGraph.Walk.copy_rfl_rfl] using hq⟩
  have hT₀_conn : T₀.Connected := by
    refine ⟨fun i j => ?_⟩
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path i.succ j.succ
    obtain ⟨q, _⟩ := hlift_walk p (hno0_path p hp)
    exact ⟨q⟩
  have hT₀_acyc : T₀.IsAcyclic :=
    isAcyclic_of_inj_hom hT.isAcyclic ⟨Fin.succ, fun h => h⟩ (Fin.succ_injective _)
  have hT₀_tree : T₀.IsTree := ⟨hT₀_conn, hT₀_acyc⟩
  have hT₀_dist : ∀ i : Fin n, T.dist 0 i.succ = T₀.dist 0 i + 1 := by
    intro i
    obtain ⟨q, hq, _⟩ := hT₀_tree.existsUnique_path 0 i
    have hqlen : q.length = T₀.dist 0 i := tree_unique_path_length hT₀_tree q hq
    let fS : T₀ →g T := ⟨Fin.succ, fun h => h⟩
    have hqmap : (q.map fS).IsPath := hq.map (Fin.succ_injective _)
    have h0not : (0 : Fin (n + 1)) ∉ (q.map fS).support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨k, -, hk⟩
      exact Fin.succ_ne_zero k hk
    have hcons : (SimpleGraph.Walk.cons ((hT_adj0 _).mpr rfl) (q.map fS)).IsPath := hqmap.cons h0not
    have hlen := tree_unique_path_length hT _ hcons
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map, hqlen] at hlen
    exact hlen.symm
  have hT₀_rvs : IsRVS T₀ 1 := by
    intro i j hij
    simp only [Equiv.Perm.coe_one, id_eq]
    have h := hRVS i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    simp only [Equiv.Perm.coe_one, id_eq, hT₀_dist] at h
    omega
  have hT₀_deg0 : T₀.degree 0 = 1 := by
    have hnb : T₀.neighborFinset 0 = {oneF} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      change T.Adj (0 : Fin n).succ j.succ ↔ j = oneF
      rw [hT_adj1 j.succ]
      simp [Fin.succ_ne_zero, Fin.succ_inj]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hT₀_deg_ne0 : ∀ i : Fin n, i ≠ 0 → T₀.degree i = T.degree i.succ := by
    intro i hi
    have hnb : T.neighborFinset i.succ = (T₀.neighborFinset i).image Fin.succ := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      cases z using Fin.cases with
      | zero =>
        constructor
        · intro h
          exact absurd (Fin.succ_injective _ ((hT_adj0 i.succ).mp h.symm)) hi
        · rintro ⟨k, -, hk⟩
          exact absurd hk (Fin.succ_ne_zero k)
      | succ j =>
        constructor
        · intro h; exact ⟨j, h, rfl⟩
        · rintro ⟨k, hk, hkj⟩
          rwa [← Fin.succ_injective _ hkj]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_image_of_injective _ (Fin.succ_injective _)]
  -- y₀ := degree sequence of T₀ satisfies y₀ ≤ x₀
  let y₀ : Lex (Fin n → ℕ) := toLex (fun i : Fin n => T₀.degree i)
  have hy₀_zero : ofLex y₀ 0 = 1 := hT₀_deg0
  have hext_y₀ : extSeq y₀ = degSeq T 1 := by
    apply ofLex.injective
    funext z
    cases z using Fin.cases with
    | zero =>
      simp only [extSeq, degSeq, ofLex_toLex, Fin.cases_zero, Equiv.Perm.coe_one, id_eq,
        deg_eq_degree]
      exact hdeg0.symm
    | succ i =>
      rw [extSeq, degSeq, ofLex_toLex, ofLex_toLex, Fin.cases_succ]
      simp only [Equiv.Perm.coe_one, id_eq, deg_eq_degree]
      by_cases hi : i = 0
      · subst hi
        simp only [ite_true]
        exact hdeg1.symm
      · simp only [if_neg hi, ofLex_toLex]
        exact hT₀_deg_ne0 i hi
  have hy₀_le : y₀ ≤ x₀ := le_of_extSeq_le hy₀_zero hx₀ (hext_y₀.symm ▸ hDeg')
  -- Maximum-endpoint bijection edgeEquiv : Fin n ≃ T.edgeFinset and v := edgeEquiv.trans φ.symm
  let edgeOf : Fin n → T.edgeFinset := fun i =>
    ⟨s(parT i, i.succ), SimpleGraph.mem_edgeFinset.mpr (hparT_spec i).1⟩
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro i j hij
    have hval : s(parT i, i.succ) = s(parT j, j.succ) := congr_arg Subtype.val hij
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Fin.succ_injective _ h2
    · have hlt1 := hparT_lt i
      have hlt2 := hparT_lt j
      rw [h1] at hlt1
      rw [← h2] at hlt2
      exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
  have hedgeOf_surj : Function.Surjective edgeOf := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · cases b using Fin.cases with
        | zero => exact absurd hlt (Fin.not_lt_zero a)
        | succ j =>
          refine ⟨j, Subtype.ext ?_⟩
          have hp : a = parT j := hadj_lt_eq_parT a j hab hlt
          change s(parT j, j.succ) = s(a, j.succ)
          rw [← hp]
      · cases a using Fin.cases with
        | zero => exact absurd hgt (Fin.not_lt_zero b)
        | succ i =>
          refine ⟨i, Subtype.ext ?_⟩
          have hp : b = parT i := hadj_lt_eq_parT b i hab.symm hgt
          change s(parT i, i.succ) = s(i.succ, b)
          rw [← hp, Sym2.eq_swap]
  let edgeEquiv : Fin n ≃ T.edgeFinset := Equiv.ofBijective edgeOf ⟨hedgeOf_inj, hedgeOf_surj⟩
  rcases hAdm with ⟨φ, hφ⟩
  let v : Equiv.Perm (Fin n) := edgeEquiv.trans φ.symm
  have hφv : ∀ i : Fin n, (φ (v i)).1 = s(parT i, i.succ) := by
    intro i
    have h1 : φ (v i) = edgeEquiv i := φ.apply_symm_apply (edgeEquiv i)
    rw [h1]
    rfl
  -- Helper: for i ≠ 0, parT i = q.succ for some q < i with T₀.Adj q i
  have hparT_succ : ∀ i : Fin n, i ≠ 0 → ∃ q : Fin n, q < i ∧ parT i = q.succ ∧ T₀.Adj q i := by
    intro i hi
    have hne := hparT_ne0 i hi
    cases hpi : parT i using Fin.cases with
    | zero => exact absurd hpi hne
    | succ q =>
      refine ⟨q, ?_, rfl, ?_⟩
      · have hlt := hparT_lt i
        rw [hpi] at hlt
        exact Fin.succ_lt_succ_iff.mp hlt
      · change T.Adj q.succ i.succ
        rw [← hpi]
        exact (hparT_spec i).1
  -- Strong induction on m.val: ∀ j, T₀.Adj m j ↔ G.Adj (v m) (v j)
  have hmain : ∀ k : ℕ, ∀ m : Fin n, m.val = k → ∀ j : Fin n, T₀.Adj m j ↔ G.Adj (v m) (v j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro m hm
      have ih : ∀ i : Fin n, i < m → ∀ j : Fin n, T₀.Adj i j ↔ G.Adj (v i) (v j) :=
        fun i hi => ihk i.val (hm ▸ hi) i rfl
      by_cases hm0 : m = 0
      · subst hm0
        have hsub : (G.neighborFinset (v 0)).image v.symm ⊆ T₀.neighborFinset 0 := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨w, hw, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          have hgw : G.Adj (v 0) (v (v.symm w)) := by simpa using hw
          have hne0 : v.symm w ≠ 0 := by
            intro h; rw [h] at hgw; exact G.loopless.irrefl _ hgw
          have hmeet := hφ (v 0) (v (v.symm w)) hgw
          rw [hφv 0, hφv (v.symm w), hparT0, edgesMeet_iff_exists] at hmeet
          rcases hmeet with ⟨z, hz1, hz2⟩
          simp only [Sym2.mem_iff] at hz1 hz2
          rcases hz1 with rfl | rfl
          · rcases hz2 with h | h
            · exact absurd h.symm (hparT_ne0 _ hne0)
            · exact absurd h.symm (Fin.succ_ne_zero _)
          · rcases hz2 with h | h
            · change T.Adj (0 : Fin n).succ (v.symm w).succ
              rw [h]
              exact (hparT_spec (v.symm w)).1
            · exact absurd (Fin.succ_injective _ h.symm) hne0
        have hpos : 1 ≤ G.degree (v 0) := by
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
          exact connected_degree_pos hG.connected (v 0)
        have heq_nb : (G.neighborFinset (v 0)).image v.symm = T₀.neighborFinset 0 := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_image_of_injective _ v.symm.injective,
            SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
            hT₀_deg0]
          exact hpos
        intro j
        have := Finset.ext_iff.mp heq_nb j
        rw [SimpleGraph.mem_neighborFinset] at this
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at this
        rw [← this]
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa using hw
        · intro h
          exact ⟨v j, h, by simp⟩
      · -- Case m ≠ 0
        obtain ⟨q, hqm, hpm, hT₀qm⟩ := hparT_succ m hm0
        have hGqm : G.Adj (v q) (v m) := (ih q hqm m).mp hT₀qm
        -- Step 1: G.Adj (v m) (v j) → T₀.Adj m j
        have hG_to_T₀ : ∀ j : Fin n, G.Adj (v m) (v j) → T₀.Adj m j := by
          intro j hmj
          have hne : j ≠ m := fun h => G.loopless.irrefl _ (h ▸ hmj)
          by_cases hj0 : j = 0
          · subst hj0
            exact ((ih 0 (Fin.pos_iff_ne_zero.mpr hm0) m).mpr hmj.symm).symm
          · have hmeet := hφ (v m) (v j) hmj
            rw [hφv m, hφv j, hpm, edgesMeet_iff_exists] at hmeet
            rcases hmeet with ⟨z, hz1, hz2⟩
            simp only [Sym2.mem_iff] at hz1 hz2
            rcases hz1 with rfl | rfl
            · rcases hz2 with h | h
              · have hT₀qj : T₀.Adj q j := by
                  change T.Adj q.succ j.succ
                  rw [h]
                  exact (hparT_spec j).1
                have hGqj : G.Adj (v q) (v j) := (ih q hqm j).mp hT₀qj
                exact False.elim (tree_no_triangle hG hGqm hmj hGqj)
              · have hqj : q = j := Fin.succ_injective _ h
                subst hqj
                exact hT₀qm.symm
            · rcases hz2 with h | h
              · change T.Adj m.succ j.succ
                rw [h]
                exact (hparT_spec j).1
              · exact absurd (Fin.succ_injective _ h.symm) hne
        have hsub : (G.neighborFinset (v m)).image v.symm ⊆ T₀.neighborFinset m := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨w, hw, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hG_to_T₀ (v.symm w) (by simpa using hw)
        -- Step 2: Distance preservation up to T₀.dist 0 m
        have hdist_eq : ∀ d : ℕ, d ≤ T₀.dist 0 m →
            ∀ j : Fin n, T₀.dist 0 j = d ↔ G.dist (v 0) (v j) = d := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ihd =>
            intro hd j
            cases d with
            | zero =>
              rw [(hT₀_tree.connected 0 j).dist_eq_zero_iff,
                (hG.connected (v 0) (v j)).dist_eq_zero_iff]
              exact ⟨fun h => by rw [h], fun h => v.injective h⟩
            | succ d' =>
              have hlt_u : ∀ u : Fin n, T₀.dist 0 u = d' → u < m := by
                intro u hu
                by_contra hnot
                have hle := hT₀_rvs m u (le_of_not_gt hnot)
                simp only [Equiv.Perm.coe_one, id_eq] at hle
                omega
              constructor
              · intro hTj
                have hj0 : j ≠ 0 := by intro h; subst h; simp at hTj
                obtain ⟨u, ⟨huj, hdu⟩, _⟩ := tree_existsUnique_parent hT₀_tree 0 j hj0
                have hdu' : T₀.dist 0 u = d' := by omega
                have hum : u < m := hlt_u u hdu'
                have hGuj : G.Adj (v u) (v j) := (ih u hum j).mp huj
                have hGu : G.dist (v 0) (v u) = d' := (ihd d' (Nat.lt_succ_self d') (by omega) u).mp hdu'
                rcases tree_adj_dist_diff hG (v 0) (v u) (v j) hGuj with h1 | h2
                · omega
                · have hlt_j : G.dist (v 0) (v j) < d' + 1 := by omega
                  have hTj' := (ihd (G.dist (v 0) (v j)) hlt_j (by omega) j).mpr rfl
                  omega
              · intro hGj
                have hvj0 : v j ≠ v 0 := by intro h; rw [h] at hGj; simp at hGj
                obtain ⟨w, ⟨hwj, hdw⟩, _⟩ := tree_existsUnique_parent hG (v 0) (v j) hvj0
                let u := v.symm w
                have hdw' : G.dist (v 0) (v u) = d' := by simp [u]; omega
                have hTu : T₀.dist 0 u = d' := (ihd d' (Nat.lt_succ_self d') (by omega) u).mpr hdw'
                have hum : u < m := hlt_u u hTu
                have hGuj : G.Adj (v u) (v j) := by simpa [u] using hwj
                have hTuj : T₀.Adj u j := (ih u hum j).mpr hGuj
                rcases tree_adj_dist_diff hT₀_tree 0 u j hTuj with h1 | h2
                · omega
                · have hlt_j : T₀.dist 0 j < d' + 1 := by omega
                  have hGj' := (ihd (T₀.dist 0 j) hlt_j (by omega) j).mp rfl
                  omega
        have hdist_le_m : ∀ i : Fin n, i ≤ m → G.dist (v 0) (v i) = T₀.dist 0 i := by
          intro i him
          have hle := hT₀_rvs i m him
          simp only [Equiv.Perm.coe_one, id_eq] at hle
          exact (hdist_eq (T₀.dist 0 i) hle i).mp rfl
        have hdist_gt_m : ∀ j : Fin n, m < j → T₀.dist 0 m ≤ G.dist (v 0) (v j) := by
          intro j hmj
          by_contra hlt
          push Not at hlt
          have hTj := (hdist_eq (G.dist (v 0) (v j)) (le_of_lt hlt) j).mpr rfl
          have hle := hT₀_rvs m j (le_of_lt hmj)
          simp only [Equiv.Perm.coe_one, id_eq] at hle
          omega
        -- Step 3: Extend (v 0, ..., v m) to a full RVS b of G via Tuple.sort
        let key : Fin n → ℕ := fun i => n * G.dist (v 0) (v i) + i.val
        have hkey_inj : Function.Injective key := by
          intro i j hij
          dsimp only [key] at hij
          have hi := i.isLt
          have hj := j.isLt
          have hdi : G.dist (v 0) (v i) = G.dist (v 0) (v j) := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hmul : n * (G.dist (v 0) (v i) + 1) ≤ n * G.dist (v 0) (v j) := Nat.mul_le_mul_left n h
              rw [Nat.mul_add, Nat.mul_one] at hmul
              omega
            · have hmul : n * (G.dist (v 0) (v j) + 1) ≤ n * G.dist (v 0) (v i) := Nat.mul_le_mul_left n h
              rw [Nat.mul_add, Nat.mul_one] at hmul
              omega
          rw [hdi] at hij
          exact Fin.ext (by omega)
        have hkey_lt : ∀ i j : Fin n, i ≤ m → i < j → key i < key j := by
          intro i j him hij
          have hdi : G.dist (v 0) (v i) ≤ G.dist (v 0) (v j) := by
            rw [hdist_le_m i him]
            by_cases hjm : j ≤ m
            · rw [hdist_le_m j hjm]
              have := hT₀_rvs i j (le_of_lt hij)
              simpa using this
            · have hmj : m < j := lt_of_not_ge hjm
              have h1 : T₀.dist 0 i ≤ T₀.dist 0 m := by
                have := hT₀_rvs i m him
                simpa using this
              exact le_trans h1 (hdist_gt_m j hmj)
          have hmul : n * G.dist (v 0) (v i) ≤ n * G.dist (v 0) (v j) := Nat.mul_le_mul_left n hdi
          have hij_val : i.val < j.val := hij
          dsimp only [key]
          omega
        let σ : Equiv.Perm (Fin n) := Tuple.sort key
        have hσ_strict : StrictMono (key ∘ σ) :=
          (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp σ.injective)
        have hσ_fix : ∀ r : ℕ, ∀ i : Fin n, i.val = r → i ≤ m → σ i = i := by
          intro r
          induction r using Nat.strong_induction_on with
          | _ r ihr =>
            intro i hi him
            rcases lt_trichotomy (σ i) i with hlt | heq | hgt
            · have hfix_si : σ (σ i) = σ i := ihr (σ i).val (hi ▸ hlt) (σ i) rfl (le_trans (le_of_lt hlt) him)
              exact absurd (σ.injective hfix_si) (ne_of_lt hlt)
            · exact heq
            · let j := σ.symm i
              have hσj : σ j = i := σ.apply_symm_apply i
              have hji : i < j := by
                rcases lt_trichotomy j i with hlt | heq | hgt'
                · have hfix_j : σ j = j := ihr j.val (hi ▸ hlt) j rfl (le_trans (le_of_lt hlt) him)
                  rw [hσj] at hfix_j
                  exact absurd hfix_j.symm (ne_of_lt hlt)
                · rw [heq] at hσj
                  rw [hσj] at hgt
                  exact absurd hgt (lt_irrefl _)
                · exact hgt'
              have h1 : key (σ i) < key i := by
                have h' : key (σ i) < key (σ j) := hσ_strict hji
                rwa [hσj] at h'
              have h2 : key i < key (σ i) := hkey_lt i (σ i) him hgt
              exact absurd (lt_trans h1 h2) (lt_irrefl _)
        let b : Equiv.Perm (Fin n) := σ.trans v
        have hb_eq : ∀ i : Fin n, i ≤ m → b i = v i := by
          intro i him
          change v (σ i) = v i
          rw [hσ_fix i.val i rfl him]
        have hb_rvs : IsRVS G b := by
          intro i j hij
          rw [hb_eq 0 (Fin.zero_le m)]
          have hmono : key (σ i) ≤ key (σ j) := Tuple.monotone_sort key hij
          dsimp only [key] at hmono
          by_contra hlt
          push Not at hlt
          have hmul : n * (G.dist (v 0) (b j) + 1) ≤ n * G.dist (v 0) (b i) :=
            Nat.mul_le_mul_left n hlt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          have hltj := (σ j).isLt
          change n * G.dist (v 0) (b i) + (σ i).val ≤ n * G.dist (v 0) (b j) + (σ j).val at hmono
          omega
        -- Step 4: Lexicographic squeeze gives T₀.degree m ≤ G.degree (v m)
        have hy_le_b : y₀ ≤ degSeq G b := le_trans hy₀_le (minDegSeq_le hG hb_rvs)
        have hdeg_ge : T₀.degree m ≤ G.degree (v m) := by
          have h1 := lex_le_at hy_le_b m (fun i hi => by
            simp only [y₀, degSeq, ofLex_toLex]
            rw [hb_eq i (le_of_lt hi), deg_eq_degree]
            have hnb_eq : T₀.neighborFinset i = (G.neighborFinset (v i)).image v.symm := by
              ext j
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
              rw [ih i hi j]
              constructor
              · intro h; exact ⟨v j, h, by simp⟩
              · rintro ⟨w, hw, rfl⟩; simpa using hw
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
              Finset.card_image_of_injective _ v.symm.injective])
          simp only [y₀, degSeq, ofLex_toLex] at h1
          rw [hb_eq m le_rfl, deg_eq_degree] at h1
          exact h1
        -- Step 5: Equality of neighborhood finsets at m
        have heq_nb : (G.neighborFinset (v m)).image v.symm = T₀.neighborFinset m := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_image_of_injective _ v.symm.injective,
            SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg_ge
        intro j
        have := Finset.ext_iff.mp heq_nb j
        rw [SimpleGraph.mem_neighborFinset] at this
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at this
        rw [← this]
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro h; exact ⟨v j, h, by simp⟩
  refine ⟨⟨v.symm, ?_⟩⟩
  intro a b
  have := hmain (v.symm a).val (v.symm a) rfl (v.symm b)
  simpa [T₀] using this

/-! ### Section 4: Assembly of main theorem -/

private theorem main_proof :
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      G.IsTree → H.IsTree →
        (kneserChromatic G = kneserChromatic H ↔ Nonempty (G ≃g H)) := by
  intro n m G H hG hH
  constructor
  · intro hkh
    have hnm : n = m := card_eq_of_kneserChromatic_eq hkh
    subst hnm
    by_cases hn0 : n = 0
    · subst hn0
      exact absurd hG.connected.nonempty (not_nonempty_iff.mpr inferInstance)
    · by_cases hn1 : n = 1
      · subst hn1
        refine ⟨⟨Equiv.refl (Fin 1), ?_⟩⟩
        intro a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha; subst hb
        simp
      · have hn2 : 2 ≤ n := by omega
        have : NeZero n := ⟨hn0⟩
        let cand : Finset (SimpleGraph (Fin (n + 1))) :=
          Finset.univ.filter fun T => T.IsTree ∧ IsRVS T 1 ∧ Admissible G T
        obtain ⟨T₁, hT₁_tree, hT₁_rvs, hT₁_adm, hT₁_deg⟩ := exists_admissible_tree_le hn2 hG
        have hcand_ne : cand.Nonempty :=
          ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₁_tree, hT₁_rvs, hT₁_adm⟩⟩
        let degs : Finset (Lex (Fin (n + 1) → ℕ)) := cand.image (fun T => degSeq T 1)
        have hdegs_ne : degs.Nonempty := hcand_ne.image _
        let dmin := degs.min' hdegs_ne
        have hdmin_mem : dmin ∈ degs := Finset.min'_mem degs hdegs_ne
        rcases Finset.mem_image.mp hdmin_mem with ⟨T, hT_cand, hT_deg⟩
        rcases (Finset.mem_filter.mp hT_cand).2 with ⟨hT_tree, hT_rvs, hT_admG⟩
        have hT_admH : Admissible H T :=
          (admissible_iff_of_kneserChromatic_eq hn2 hG hH hkh T hT_tree).mp hT_admG
        have hT_leG : degSeq T 1 ≤ extSeq (minDegSeq G hG) := by
          rw [hT_deg, ← hT₁_deg]
          exact Finset.min'_le degs _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₁_tree, hT₁_rvs, hT₁_adm⟩))
        obtain ⟨T₂, hT₂_tree, hT₂_rvs, hT₂_admH, hT₂_deg⟩ := exists_admissible_tree_le hn2 hH
        have hT₂_admG : Admissible G T₂ :=
          (admissible_iff_of_kneserChromatic_eq hn2 hG hH hkh T₂ hT₂_tree).mpr hT₂_admH
        have hT_leH : degSeq T 1 ≤ extSeq (minDegSeq H hH) := by
          rw [hT_deg, ← hT₂_deg]
          exact Finset.min'_le degs _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₂_tree, hT₂_rvs, hT₂_admG⟩))
        obtain ⟨eG⟩ := iso_of_min_admissible_tree hn2 hG hT_tree hT_rvs hT_admG hT_leG
        obtain ⟨eH⟩ := iso_of_min_admissible_tree hn2 hH hT_tree hT_rvs hT_admH hT_leH
        exact ⟨eG.trans eH.symm⟩
  · rintro ⟨e⟩
    exact kneserChromatic_eq_of_iso e

end OMA.Arxiv240920478

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_20478.main :=
  OMA.Arxiv240920478.main_proof
