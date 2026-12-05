import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1
import Mathlib

/-! The strict lower threshold for polynomial bounds on graph extremal numbers.

An edge-minimal subgraph of maximum 2-density is strictly 2-balanced. After
sampling a host graph at its deletion scale and removing dense overlaps, the
hypergraph of its copies is linear and Berge-triangle-free. Weighted independent
sets in this hypergraph give an unbounded factor over the deletion bound.
-/

namespace Erdos59Density

open Finset SimpleGraph
open scoped Topology

open scoped Classical

private def vertices {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

private lemma mem_vertices {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    v ∈ vertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [vertices, Sym2.mem_toFinset]

private lemma vertices_mono {V : Type*} [DecidableEq V] {F F' : Finset (Sym2 V)}
    (h : F ⊆ F') : vertices F ⊆ vertices F' := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_vertices.mp hv
  exact mem_vertices.mpr ⟨e, h he, hv⟩

private lemma vertices_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (F : Finset (Sym2 V)) (f : V ↪ W) :
    vertices (F.map f.sym2Map) = (vertices F).map f := by
  ext w
  constructor
  · intro hw
    obtain ⟨_, he', hw'⟩ := mem_vertices.mp hw
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp (show w ∈ Sym2.map f e from hw')
    exact Finset.mem_map.mpr ⟨v, mem_vertices.mpr ⟨e, he, hv⟩, rfl⟩
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨e, he, hv⟩ := mem_vertices.mp hv
    exact mem_vertices.mpr ⟨_, Finset.mem_map.mpr ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

private lemma three_le_vertices {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : 2 ≤ F.card) : 3 ≤ (vertices F).card := by
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp h
  have he' : e.toFinset ⊆ vertices F :=
    fun _ hv => mem_vertices.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
  have hf' : f.toFinset ⊆ vertices F :=
    fun _ hv => mem_vertices.mpr ⟨f, hf, Sym2.mem_toFinset.mp hv⟩
  have ec := Sym2.card_toFinset_of_not_isDiag e (hF e he)
  have fc := Sym2.card_toFinset_of_not_isDiag f (hF f hf)
  by_contra! hsmall
  have h₁ := Finset.eq_of_subset_of_card_le he' (by omega)
  have h₂ := Finset.eq_of_subset_of_card_le hf' (by omega)
  apply hef
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hF _ he
    have ha : a ∈ f.toFinset := by rw [h₂, ← h₁]; simp [Sym2.toFinset_mk_eq]
    have hb : b ∈ f.toFinset := by rw [h₂, ← h₁]; simp [Sym2.toFinset_mk_eq]
    exact ((Sym2.mem_and_mem_iff hab).mp
      ⟨Sym2.mem_toFinset.mp ha, Sym2.mem_toFinset.mp hb⟩).symm

private lemma cycle_edges {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (h : ¬ H.IsAcyclic) : ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ H.edgeSet ∧
      3 ≤ F.card ∧ (vertices F).card = F.card := by
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, p, hp⟩ := h
  have hp0 := hp.three_le_length
  have hn : ¬ p.Nil := hp.not_nil
  have hc : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup, Walk.length_edges]
  refine ⟨p.edges.toFinset, fun e he => p.edges_subset_edgeSet (List.mem_toFinset.mp he),
    by omega, ?_⟩
  have hset : vertices p.edges.toFinset = p.support.tail.toFinset := by
    ext x
    rw [mem_vertices, List.mem_toFinset]
    have htail : x ∈ p.support.tail ↔ x ∈ p.support := by
      constructor
      · exact List.mem_of_mem_tail
      · intro hx
        rw [← p.cons_tail_support] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact p.end_mem_tail_support hn
        · exact hx
    rw [htail, Walk.mem_support_iff_exists_mem_edges_of_not_nil hn]
    simp
  rw [hset, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hc]
  omega

private noncomputable def ratio {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) : ℝ :=
  ((vertices F).card - 2 : ℝ) / ((F.card : ℝ) - 1)

private lemma ratio_pos {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : 2 ≤ F.card) : 0 < ratio F := by
  have hv : (3 : ℝ) ≤ (vertices F).card := by exact_mod_cast three_le_vertices hF h
  have he : (2 : ℝ) ≤ F.card := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

private lemma card_eq_vertices_of_two {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : F.card = 2) : 1 ≤ ratio F := by
  have hv : (3 : ℝ) ≤ (vertices F).card := by exact_mod_cast three_le_vertices hF h.ge
  simp only [ratio, h, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  linarith

private lemma choose_balanced {k : ℕ} (H : SimpleGraph (Fin k)) (hH : ¬ H.IsAcyclic) :
    ∃ F : Finset (Sym2 (Fin k)), (F : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧
      3 ≤ F.card ∧ 0 < ratio F ∧ ratio F < 1 ∧
      (∀ J : Finset (Sym2 (Fin k)), (J : Set (Sym2 (Fin k))) ⊆ H.edgeSet →
        2 ≤ J.card → ratio F ≤ ratio J) ∧
      (∀ J ⊂ F, 2 ≤ J.card → ratio F < ratio J) := by
  classical
  let S := H.edgeFinset.powerset.filter fun J => 2 ≤ J.card
  have hs (J : Finset (Sym2 (Fin k))) :
      J ∈ S ↔ (J : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧ 2 ≤ J.card := by
    simp [S, Finset.subset_iff, Set.subset_def]
  obtain ⟨C, hCH, hC, hCv⟩ := cycle_edges hH
  have hCS : C ∈ S := (hs C).mpr ⟨hCH, by omega⟩
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image S ratio ⟨C, hCS⟩
  let T := S.filter fun J => ratio J = ratio G
  obtain ⟨F, hF, hfmin⟩ := Finset.exists_min_image T Finset.card ⟨G, by simp [T, hG]⟩
  obtain ⟨hFS, hFG⟩ := Finset.mem_filter.mp hF
  obtain ⟨hFH, h₂⟩ := (hs F).mp hFS
  have hnoloop (e : Sym2 (Fin k)) (he : e ∈ F) : ¬ e.IsDiag :=
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (hFH he)
  have hmin' (J : Finset (Sym2 (Fin k))) (hJ : J ∈ S) : ratio F ≤ ratio J :=
    hFG.le.trans (hmin J hJ)
  have hc1 : ratio C < 1 := by
    have he : (3 : ℝ) ≤ C.card := by exact_mod_cast hC
    rw [ratio, hCv, div_lt_one (by linarith)]
    linarith
  have hf1 := (hmin' _ hCS).trans_lt hc1
  have hf3 : 3 ≤ F.card := by
    by_contra! hn
    exact (not_lt_of_ge (card_eq_vertices_of_two hnoloop (by omega))) hf1
  refine ⟨F, hFH, hf3, ratio_pos hnoloop h₂, hf1, fun J hJ hJ₂ =>
    hmin' J ((hs J).mpr ⟨hJ, hJ₂⟩), ?_⟩
  intro J hJF hJ
  have hJS := (hs J).mpr ⟨fun _ he => hFH (hJF.le he), hJ⟩
  refine (hmin' J hJS).lt_of_ne ?_
  intro hEq
  have hJT : J ∈ T := Finset.mem_filter.mpr ⟨hJS, hEq.symm.trans hFG⟩
  exact (not_le_of_gt (Finset.card_lt_card hJF)) (hfmin J hJT)

private lemma subgraph_on_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ H.edgeSet) :
    ∃ (J : SimpleGraph (vertices F)), J ⊑ H ∧
      J.edgeFinset.map (Function.Embedding.subtype _).sym2Map = F := by
  classical
  let J := (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).comap (Subtype.val : vertices F → V)
  have hAdj {a b : vertices F} (h : J.Adj a b) : H.Adj (a : V) (b : V) :=
    hF ((SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mp h).1
  refine ⟨J, ⟨⟨⟨Subtype.val, hAdj⟩, Subtype.val_injective⟩⟩, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    induction d using Sym2.ind with
    | h x y =>
      have hxy : J.Adj x y := by simpa using hd
      exact ((SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mp hxy).1
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      let x : vertices F := ⟨a, mem_vertices.mpr ⟨s(a,b), he, by simp⟩⟩
      let y : vertices F := ⟨b, mem_vertices.mpr ⟨s(a,b), he, by simp⟩⟩
      have hxy : J.Adj x y := (SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mpr
        ⟨he, (hF he).ne⟩
      refine Finset.mem_map.mpr ⟨s(x,y), ?_, rfl⟩
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy

section Sampling

variable {X Y : Type*} [DecidableEq X]

private def incidence (C : Finset (Finset X)) (x : X) := C.filter (x ∈ ·)

private def linear (C : Finset (Finset X)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1

private def triangleFree (C : Finset (Finset X)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, ∀ g ∈ C, e ≠ f → f ≠ g → g ≠ e →
    ∀ x ∈ e ∩ f, ∀ y ∈ f ∩ g, ∀ z ∈ g ∩ e, x ≠ y → y ≠ z → z ≠ x → False

/-- Under independent Bernoulli sampling, a specified set survives with probability
the sampling probability raised to its cardinality. The powerset calculation follows
the sampling argument in Erdős 507, `variants.lower_kps82.R1.H2`. -/
private lemma weight_supersets {Q T : Finset X} (hT : T ⊆ Q) (p : ℝ) :
    (∑ S ∈ Q.powerset, if T ⊆ S then p ^ S.card * (1 - p) ^ (Q \ S).card else 0)
      = p ^ T.card := by
  let g := fun v => if v ∈ T then (0 : ℝ) else 1 - p
  have hprod := Finset.prod_add (fun _ : X => p) g Q
  have hleft : (∏ v ∈ Q, (p + g v)) = p ^ T.card := by
    rw [← prod_sdiff hT]
    have hs : (∏ v ∈ Q \ T, (p + g v)) = 1 := by
      apply prod_eq_one
      intro v hv
      simp [g, (mem_sdiff.1 hv).2]
    have ht : (∏ v ∈ T, (p + g v)) = p ^ T.card := by
      rw [← prod_const]
      exact prod_congr rfl fun v hv => by simp [g, hv]
    rw [hs, ht, one_mul]
  rw [hleft] at hprod
  rw [hprod]
  apply sum_congr rfl
  intro S hS
  by_cases hsub : T ⊆ S
  · rw [if_pos hsub, prod_const]
    congr 1
    rw [← prod_const]
    apply prod_congr rfl
    intro v hv
    have hnv : v ∉ T := fun hm => (mem_sdiff.1 hv).2 (hsub hm)
    simp [g, hnv]
  · rw [if_neg hsub]
    obtain ⟨v, hvT, hvS⟩ := not_subset.1 hsub
    have hv : v ∈ Q \ S := mem_sdiff.2 ⟨hT hvT, hvS⟩
    rw [Finset.prod_eq_zero hv (show g v = 0 from if_pos hvT), mul_zero]

private lemma expectation (Q : Finset X) (A : Finset Y) (t : Y → Finset X)
    (h : ∀ i ∈ A, t i ⊆ Q) (p : ℝ) :
    (∑ S ∈ Q.powerset, (p ^ S.card * (1 - p) ^ (Q \ S).card) *
      ((A.filter fun i => t i ⊆ S).card : ℝ)) = ∑ i ∈ A, p ^ (t i).card := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp_rw [mul_ite, mul_one, mul_zero]
  exact weight_supersets (h i hi) p

private lemma sum_incidence {Q : Finset X} {C : Finset (Finset X)} {l : ℕ}
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = l) :
    ∑ v ∈ Q, ((incidence C v).card : ℝ) = l * (C.card : ℝ) := by
  simp only [incidence, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ C, (l : ℝ) := by
      apply sum_congr rfl
      intro e he
      have heq : Q.filter (· ∈ e) = e := by
        ext v
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨(hC e he).1 h,h⟩⟩
      simp only [← Nat.cast_one (R := ℝ), ← Nat.cast_zero (R := ℝ), ← Nat.cast_ite,
        ← Nat.cast_sum, ← card_filter, heq, (hC e he).2]
    _ = _ := by simp [mul_comm]

/-- Delete one sampled element per bad configuration and every element above the
degree cutoff. Their expected costs can be subtracted from the expected sample size. -/
private lemma sample_delete {Q : Finset X} {C B : Finset (Finset X)} {l : ℕ}
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = l)
    (hB : ∀ e ∈ B, e ⊆ Q ∧ e.Nonempty)
    {p D : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D)
    (hcost : (l : ℝ) / D * ((C.card : ℝ) * p ^ l) +
      (∑ e ∈ B, p ^ e.card) ≤ (Q.card : ℝ) * p / 2) :
    ∃ S ⊆ Q, (Q.card : ℝ) * p / 2 ≤ S.card ∧
      (∀ e ∈ B, ¬ e ⊆ S) ∧
      ∀ v ∈ S, ((incidence (C.filter (· ⊆ S)) v).card : ℝ) ≤ D := by
  let w (S : Finset X) : ℝ := p ^ S.card * (1-p) ^ (Q \ S).card
  let t (S : Finset X) : ℝ := S.card - ((l : ℝ) / D) *
    ((C.filter (· ⊆ S)).card : ℝ) - ((B.filter (· ⊆ S)).card : ℝ)
  have hw (S : Finset X) : 0 ≤ w S :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hMass : ∑ S ∈ Q.powerset, w S = 1 := by
    simpa only [empty_subset, if_true, card_empty, pow_zero] using
      weight_supersets (Q := Q) (T := ∅) (empty_subset Q) p
  have hEdge : (∑ S ∈ Q.powerset, w S * ((C.filter (· ⊆ S)).card : ℝ)) =
      (C.card : ℝ) * p ^ l := by
    calc
      _ = ∑ e ∈ C, p ^ e.card := expectation Q C id (fun e he => (hC e he).1) p
      _ = _ := (sum_congr rfl (fun e he => by rw [(hC e he).2])).trans
        (by rw [sum_const, nsmul_eq_mul])
  have hBad : (∑ S ∈ Q.powerset, w S * ((B.filter (· ⊆ S)).card : ℝ)) =
      ∑ e ∈ B, p ^ e.card := expectation Q B id (fun e he => (hB e he).1) p
  have hSize : (∑ S ∈ Q.powerset, w S * (S.card : ℝ)) = (Q.card : ℝ) * p := by
    have h := expectation Q Q (fun a : X => {a}) (fun a ha => by simpa using ha) p
    simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul] at h
    rw [← h]
    apply sum_congr rfl
    intro S hS
    have hf : (Q.filter fun a => ({a} : Finset X) ⊆ S) = S := by
      ext a
      simp only [mem_filter, singleton_subset_iff]
      exact ⟨And.right, fun ha => ⟨mem_powerset.mp hS ha, ha⟩⟩
    rw [hf]
  obtain ⟨T, hT, hmax⟩ := exists_max_image Q.powerset t ⟨∅, by simp⟩
  have ht : (Q.card : ℝ) * p / 2 ≤ t T := by
    calc
      _ ≤ ∑ S ∈ Q.powerset, w S * t S := by
        have hScore : (∑ S ∈ Q.powerset, w S * t S) = (Q.card : ℝ) * p -
            (l : ℝ) / D * ((C.card : ℝ) * p ^ l) - (∑ e ∈ B, p ^ e.card) := by
          rw [← hSize, ← hEdge, ← hBad, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
          apply sum_congr rfl
          intro S hS
          dsimp only [t]
          ring
        rw [hScore]
        linarith
      _ ≤ ∑ S ∈ Q.powerset, w S * t T :=
        sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hmax S hS) (hw S))
      _ = t T := by rw [← sum_mul, hMass, one_mul]
  let B' := B.filter (· ⊆ T)
  let C' := C.filter (· ⊆ T)
  let R := T.filter fun v => D < ((incidence C' v).card : ℝ)
  have hchoose (e : B') : ∃ v, v ∈ e.val := (hB _ (mem_filter.mp e.property).1).2
  choose pick hpick using hchoose
  let Z := (univ : Finset B').image pick
  have hZ : (Z.card : ℝ) ≤ B'.card := by
    exact_mod_cast (show Z.card ≤ B'.card from card_image_le.trans_eq (by simp))
  have hR : (R.card : ℝ) ≤ (l : ℝ) / D * (C'.card : ℝ) := by
    have hs : ∑ v ∈ T, ((incidence C' v).card : ℝ) = l * (C'.card : ℝ) := by
      exact sum_incidence (fun e he => ⟨(mem_filter.mp he).2, (hC e (mem_filter.mp he).1).2⟩)
    have hle : (R.card : ℝ) * D ≤ (l : ℝ) * C'.card := by
      calc
        _ = ∑ _v ∈ R, D := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ v ∈ R, ((incidence C' v).card : ℝ) :=
          sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
        _ ≤ _ := hs ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    exact hle
  let S := T \ (R ∪ Z)
  have hST : S ⊆ T := sdiff_subset
  have hs : (T.card : ℝ) ≤ S.card + ((R.card : ℝ) + Z.card) := by
    have h : T.card ≤ S.card + (R ∪ Z).card := card_le_card_sdiff_add_card
    exact_mod_cast h.trans (Nat.add_le_add_left (card_union_le (s := R) (t := Z)) _)
  refine ⟨S, hST.trans (mem_powerset.mp hT), ?_, ?_, ?_⟩
  · change (Q.card : ℝ) * p / 2 ≤ T.card - (l : ℝ) / D * C'.card - B'.card at ht
    linarith
  · intro e he hsub
    let a : B' := ⟨e, mem_filter.mpr ⟨he,hsub.trans hST⟩⟩
    have hpz : pick a ∈ Z := mem_image.mpr ⟨a, mem_univ _, rfl⟩
    exact (mem_sdiff.mp (hsub (hpick a))).2 (mem_union_right _ hpz)
  · intro v hv
    have hdeg : ((incidence C' v).card : ℝ) ≤ D := by
      by_contra! h
      exact (mem_sdiff.mp hv).2 (mem_union_left _
        (mem_filter.mpr ⟨hST hv,h⟩))
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hdeg
    intro e he
    obtain ⟨⟨heC,heS⟩,hev⟩ := (mem_filter.mp he).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨heC,heS.trans hST⟩,hev⟩

end Sampling

private lemma vertices_union {V : Type*} [DecidableEq V] (F G : Finset (Sym2 V)) :
    vertices (F ∪ G) = vertices F ∪ vertices G := by
  ext x
  simp only [mem_vertices, mem_union]
  aesop

private noncomputable def defect {V : Type*} [DecidableEq V] (b : ℝ) (F : Finset (Sym2 V)) :
    ℝ := ((vertices F).card : ℝ) - b * F.card

private lemma defect_union {V : Type*} [DecidableEq V] (b : ℝ) (F G : Finset (Sym2 V)) :
    defect b (F ∪ G) ≤ defect b F + defect b G - defect b (F ∩ G) := by
  have hsub : vertices (F ∩ G) ⊆ vertices F ∩ vertices G :=
    subset_inter (vertices_mono inter_subset_left) (vertices_mono inter_subset_right)
  have hc : ((vertices (F ∩ G)).card : ℝ) ≤ (vertices F ∩ vertices G).card := by
    exact_mod_cast card_le_card hsub
  have h₁ : ((F ∪ G).card : ℝ) + (F ∩ G).card = F.card + G.card := by
    exact_mod_cast card_union_add_card_inter F G
  have h₂ : ((vertices (F ∪ G)).card : ℝ) + (vertices F ∩ vertices G).card =
      (vertices F).card + (vertices G).card := by
    rw [vertices_union]
    exact_mod_cast card_union_add_card_inter (vertices F) (vertices G)
  unfold defect
  nlinarith only [hc, h₁, h₂, congrArg (b * ·) h₁]

private lemma defect_singleton {V : Type*} [DecidableEq V] (b : ℝ)
    (e : Sym2 V) (he : ¬ e.IsDiag) : defect b {e} = 2 - b := by
  simp [defect, vertices, Sym2.card_toFinset_of_not_isDiag _ he]

private lemma defect_map {V W : Type*} [DecidableEq V] [DecidableEq W] (b : ℝ)
    (F : Finset (Sym2 V)) (f : V ↪ W) : defect b (F.map f.sym2Map) = defect b F := by
  simp [defect, vertices_map]

private lemma exists_preimage_edges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : Finset (Sym2 V)} {G : Finset (Sym2 W)} (f : V ↪ W)
    (h : G ⊆ F.map f.sym2Map) :
    ∃ T ⊆ F, T.map f.sym2Map = G := by
  refine ⟨F.filter (fun e => f.sym2Map e ∈ G), filter_subset _ _, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (h he)
    exact Finset.mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, he⟩, rfl⟩

private lemma card_edge_sets {n j : ℕ} (B : Finset (Finset (Sym2 (Fin n))))
    (h : ∀ F ∈ B, (vertices F).card = j) :
    (B.card : ℝ) ≤ (n : ℝ)^j * (2 : ℝ)^Fintype.card (Sym2 (Fin j)) := by
  classical
  let g (F : B) : Fin j → Fin n :=
    fun i => ((Finset.equivFinOfCardEq (h F.val F.property)).symm i).val
  let pre (F : B) : Finset (Sym2 (Fin j)) := univ.filter (fun e => Sym2.map (g F) e ∈ F.val)
  let code (F : B) := (g F, pre F)
  have hrec (F : B) : (pre F).image (Sym2.map (g F)) = F.val := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        let ab : vertices F.val := ⟨a, mem_vertices.mpr ⟨s(a,b),he,by simp⟩⟩
        let bb : vertices F.val := ⟨b, mem_vertices.mpr ⟨s(a,b),he,by simp⟩⟩
        let u := Finset.equivFinOfCardEq (h F.val F.property)
        have ha : g F (u ab) = a := by simp [g, u, ab]
        have hb : g F (u bb) = b := by simp [g, u, bb]
        exact mem_image.mpr ⟨s(u ab, u bb), mem_filter.mpr
          ⟨mem_univ _, by simpa [ha,hb] using he⟩, by simp [ha,hb]⟩
  have hinj : Function.Injective code := by
    intro F G heq
    apply Subtype.ext
    have hr := congrArg (fun (t : (Fin j → Fin n) × Finset (Sym2 (Fin j))) =>
      t.2.image (Sym2.map t.1)) heq
    exact (hrec F).symm.trans (hr.trans (hrec G))
  have hc := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_finset] at hc
  exact_mod_cast hc

open Filter in
private lemma eventually_bad_cost (x b ε : ℝ) (hx : 0 < x) (hε : 0 < ε)
    (v l : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let p := x * (n : ℝ)^(-b)
      ∀ B : Finset (Finset (Sym2 (Fin n))),
        (∀ W ∈ B, (vertices W).card ≤ v ∧ W.card ≤ l ∧ defect b W ≤ (2 - b) - ε) →
        (∑ W ∈ B, p ^ W.card) ≤ x * (n : ℝ)^(2-b) / 16 := by
  let L := (range (v + 1)) ×ˢ (range (l + 1))
  let K := ∑ a ∈ L, (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x
  have ht := ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul K
  have ht' : ∀ᶠ n : ℕ in atTop, K * (n : ℝ)^(-ε) ≤ 1 / 16 :=
    (tendsto_order.1 (show Tendsto (fun n : ℕ => K * (n : ℝ)^(-ε)) atTop (𝓝 0) by
      simpa using ht)).2 _ (by norm_num) |>.mono (fun _ hn => hn.le)
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht'] with n hn hsmall
  dsimp only
  intro B hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let tag (W : Finset (Sym2 (Fin n))) := ((vertices W).card, W.card)
  let p := x * (n : ℝ)^(-b)
  let M := x * (n : ℝ)^(2-b)
  have hM : 0 < M := by positivity
  have htag (W) (hW : W ∈ B) : tag W ∈ L := by
    obtain ⟨h₁,h₂,_⟩ := hB W hW
    simp [tag,L,Finset.mem_product,Finset.mem_range,h₁,h₂]
  change ∑ W ∈ B, p ^ W.card ≤ M / 16
  rw [← sum_fiberwise_of_maps_to htag (fun W => p ^ W.card)]
  have heach (a : ℕ × ℕ) :
      ∑ W ∈ B.filter (fun W => tag W = a), p ^ W.card ≤
        (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x * (n : ℝ)^(-ε) * M := by
    let Ba := B.filter (fun W => tag W = a)
    change ∑ W ∈ Ba, p ^ W.card ≤ _
    by_cases hBa : Ba.Nonempty
    · obtain ⟨W,hW⟩ := hBa
      have htag' (U) (hU : U ∈ Ba) : tag U = a := (mem_filter.mp hU).2
      have hF : (a.1 : ℝ) - b * a.2 ≤ 2 - b - ε := by
        obtain ⟨hWB,hWtag⟩ := mem_filter.mp hW
        simpa [← hWtag,tag,defect] using (hB W hWB).2.2
      have hCard := card_edge_sets Ba (fun U hU => congrArg Prod.fst (htag' U hU))
      calc
        _ = (Ba.card : ℝ) * p ^ a.2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun U hU => by rw [show U.card = a.2 from
            congrArg Prod.snd (htag' U hU)])
        _ ≤ ((n : ℝ)^a.1 * (2 : ℝ)^Fintype.card (Sym2 (Fin a.1))) * p ^ a.2 :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 *
            (n : ℝ)^((a.1 : ℝ) - b * a.2) := by
          dsimp [p]
          rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast,
            sub_eq_add_neg, neg_mul, Real.rpow_add hn0]
          ring
        _ ≤ (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 * (n : ℝ)^(2-b-ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hF) (by positivity)
        _ = _ := by
          rw [sub_eq_add_neg, Real.rpow_add hn0]
          dsimp [M]
          field_simp
    · rw [not_nonempty_iff_eq_empty.mp hBa, sum_empty]
      positivity
  calc
    _ ≤ ∑ a ∈ L, (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x * (n : ℝ)^(-ε) * M :=
      sum_le_sum (fun a _ => heach a)
    _ = K * (n : ℝ)^(-ε) * M := by rw [← sum_mul, ← sum_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall hM.le]

section Weighted

variable {X : Type*} [DecidableEq X]

private def independent (C : Finset (Finset X)) (I : Finset X) :=
  ∀ e ∈ C, ¬ e ⊆ I

private noncomputable def edgeEnergy (r : ℕ) (δ : ℝ) (s : ℕ) : ℝ :=
  if 2 ≤ s then δ^(r+1-s) else 0

private noncomputable def linkScore (r : ℕ) (δ : ℝ) (s : ℕ) : ℝ :=
  if 0 < s then δ^(r-s) else 0

private noncomputable def energy (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :=
  ∑ e ∈ C, edgeEnergy r δ (e ∩ I).card

private noncomputable def weight (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :=
  if independent C I then Real.exp (-energy C r δ I) else 0

private noncomputable def score (C : Finset (Finset X)) (r : ℕ) (δ d : ℝ)
    (v : X) (I : Finset X) : ℝ :=
  if v ∈ I then d else ∑ e ∈ incidence C v, linkScore r δ (e ∩ I).card

private lemma linkScore_nonneg {r s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ linkScore r δ s := by
  unfold linkScore
  split <;> positivity

private lemma sum_inter_degree {Q : Finset X} {C : Finset (Finset X)} {I : Finset X}
    (hIQ : I ⊆ Q) {D : ℝ} (hD : ∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ D) :
    (∑ e ∈ C, ((e∩I).card : ℝ)) ≤ D * I.card := by
  have hc (e : Finset X) : e∩I = I.filter (· ∈ e) := by ext v; simp [and_comm]
  simp_rw [hc, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ v ∈ I, ((incidence C v).card : ℝ) := by
      simp only [incidence, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ ≤ ∑ _v ∈ I, D := sum_le_sum (fun v hv => hD v (hIQ hv))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private lemma score_upper {Q : Finset X} {C : Finset (Finset X)} {I : Finset X} (hIQ : I ⊆ Q)
    {r : ℕ} {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = r+1)
    (hD : ∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) :
    (∑ v ∈ Q, score C r δ d v I) ≤
      (d + (r+1 : ℝ)*δ^(r-1)*d^r) * I.card + ((r+1 : ℝ)/δ) * energy C r δ I := by
  have hScore (e : Finset X) :
      linkScore r δ (e∩I).card ≤ δ^(r-1)*(e∩I).card + edgeEnergy r δ (e∩I).card/δ := by
    let s := (e ∩ I).card
    change linkScore r δ s ≤ δ^(r-1)*s + edgeEnergy r δ s/δ
    rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with h | h | h
    · simp [h,linkScore,edgeEnergy]
    · simp [h,linkScore,edgeEnergy]
    · simp only [linkScore,edgeEnergy,if_pos (show 0 < s by omega),if_pos h]
      by_cases hs : s ≤ r
      · have hh : r+1-s = (r-s)+1 := by omega
        rw [hh,pow_succ,mul_div_assoc,div_self hδ.ne',mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · have h₁ : r-s = 0 := by omega
        have h₂ : r+1-s = 0 := by omega
        simp only [h₁,h₂,pow_zero]
        have hh : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
        exact hh.trans (le_add_of_nonneg_left (by positivity))
  have hsum : (∑ v ∈ Q, score C r δ d v I) ≤ d*I.card +
      (r+1 : ℝ) * ∑ e ∈ C, linkScore r δ (e∩I).card := by
    unfold score
    have hpt (v : X) : (if v ∈ I then d else ∑ e ∈ incidence C v, linkScore r δ (e∩I).card) ≤
        (if v ∈ I then d else 0) +
          ∑ e ∈ C, if v ∈ e then linkScore r δ (e∩I).card else 0 := by
      rw [← sum_filter]
      by_cases hv : v ∈ I
      · simp only [hv, if_true]
        exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => linkScore_nonneg hδ.le))
      · simp [hv, incidence]
    refine (sum_le_sum (fun v _ => hpt v)).trans ?_
    rw [sum_add_distrib, sum_comm (s := Q) (t := C), ← sum_filter]
    have hfil : Q.filter (· ∈ I) = I := by ext v; simp only [mem_filter]; exact
      ⟨And.right, fun hv => ⟨hIQ hv,hv⟩⟩
    rw [hfil,sum_const,nsmul_eq_mul,mul_comm (I.card : ℝ),mul_sum]
    refine add_le_add le_rfl ?_
    apply sum_le_sum
    intro e he
    rw [← sum_filter]
    have hf : Q.filter (· ∈ e) = e := by
      ext v
      exact mem_filter.trans ⟨And.right, fun hv => ⟨(hC e he).1 hv,hv⟩⟩
    rw [hf,sum_const,nsmul_eq_mul,(hC e he).2,Nat.cast_add,Nat.cast_one]
  refine hsum.trans ?_
  have hsum' := sum_le_sum (s := C) (fun e _ => hScore e)
  rw [sum_add_distrib, ← mul_sum, ← sum_div] at hsum'
  have hdeg := sum_inter_degree hIQ hD
  have hp : 0 ≤ δ^(r-1) := by positivity
  have he := hsum'.trans (add_le_add (mul_le_mul_of_nonneg_left hdeg hp) le_rfl)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (r+1 : ℝ) by positivity)
  calc
    _ ≤ d * I.card + (r+1 : ℝ) *
        (δ^(r-1) * (d^r * I.card) + (∑ e ∈ C, edgeEnergy r δ (e∩I).card) / δ) :=
      add_le_add le_rfl he'
    _ = _ := by unfold energy; ring

/-- A finite weighted independent set argument in the form of Verstraete and Wilson,
`Independent sets in hypergraphs`. The finite entropy calculation follows the proof
of Erdős 507, `variants.lower_kps82.R1.H2`. -/
private theorem energy_bound {I : Type*} (F : Finset I) (z : I → ℝ)
    (hz : ∃ i ∈ F, z i = 0) :
    (∑ i ∈ F, Real.exp (-z i) * z i) ≤
      (∑ i ∈ F, Real.exp (-z i)) * Real.log F.card := by
  let w i := Real.exp (-z i)
  let Z := ∑ i ∈ F, w i
  obtain ⟨j,hj,hj0⟩ := hz
  have hcount : (0 : ℝ) < F.card := by
    exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨j,hj⟩)
  have hw (i : I) : 0 < w i := Real.exp_pos _
  have hZ : 1 ≤ Z := by
    have h1 : w j ≤ Z := single_le_sum (fun i _ => (hw i).le) hj
    simpa [w,hj0] using h1
  have hZ0 : 0 < Z := by linarith
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hpoint (i : I) :
      w i * (Real.log Z + z i - Real.log F.card) ≤ Z / F.card - w i := by
    have hpos : 0 < Z / (w i * (F.card : ℝ)) :=
      div_pos hZ0 (mul_pos (hw i) hcount)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (hw i).le
    have he : Real.log (Z / (w i * (F.card : ℝ))) =
        Real.log Z + z i - Real.log F.card := by
      rw [Real.log_div hZ0.ne' (mul_ne_zero (hw i).ne' hcount.ne'),
        Real.log_mul (hw i).ne' hcount.ne']
      dsimp only [w]
      rw [Real.log_exp]
      ring
    have hmul : w i * (Z / (w i * (F.card : ℝ)) - 1) = Z / F.card - w i := by
      field_simp [(hw i).ne',hcount.ne']
    rwa [he,hmul] at h
  have hsum := sum_le_sum (fun i (_ : i ∈ F) => hpoint i)
  have hright : (∑ i ∈ F, (Z / (F.card : ℝ) - w i)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (F.card : ℝ)*(Z/F.card)-Z=0
    field_simp [hcount.ne']; ring
  have hleft : (∑ i ∈ F, w i * (Real.log Z + z i - Real.log F.card)) =
      Z * Real.log Z + (∑ i ∈ F,w i*z i) - Z*Real.log F.card := by
    rw [show Z * Real.log Z + (∑ i ∈ F,w i*z i) - Z*Real.log F.card =
      (∑ i ∈ F,w i)*Real.log Z + (∑ i ∈ F,w i*z i) - (∑ i ∈ F,w i)*Real.log F.card by rfl]
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hleft,hright] at hsum
  change (∑ i ∈ F,w i*z i) ≤ Z*Real.log F.card
  linarith only [hsum, mul_nonneg hZ0.le hlogZ]

private lemma edgeEnergy_mono {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Monotone (edgeEnergy r δ) := by
  intro i j hij
  by_cases hi : 2 ≤ i
  · simp only [edgeEnergy, if_pos hi, if_pos (hi.trans hij)]
    exact pow_le_pow_of_le_one hδ hδ1 (by omega)
  · simp only [edgeEnergy, if_neg hi]
    split <;> positivity

private lemma energy_step {r s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    edgeEnergy r δ (s+1) - edgeEnergy r δ s ≤ linkScore r δ s := by
  cases s with
  | zero => simp [edgeEnergy,linkScore]
  | succ s =>
    unfold edgeEnergy linkScore
    rw [if_pos (by omega : 2 ≤ s+1+1), if_pos (by omega : 0 < s+1)]
    rw [show r+1-(s+1+1) = r-(s+1) by omega]
    split <;> linarith [pow_nonneg hδ (r+1-(s+1))]

private noncomputable def edgeWeight (r : ℕ) (δ : ℝ) (e I : Finset X) : ℝ :=
  if e ⊆ I then 0 else Real.exp (-edgeEnergy r δ (e∩I).card)

private lemma edgeWeight_nonneg (r : ℕ) (δ : ℝ) (e I : Finset X) :
    0 ≤ edgeWeight r δ e I := by
  unfold edgeWeight
  split <;> positivity

private lemma edgeWeight_antitone {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset X) :
    Antitone (edgeWeight r δ e) := by
  intro I J hIJ
  by_cases h : e ⊆ J
  · rw [edgeWeight, if_pos h]
    exact edgeWeight_nonneg _ _ _ _
  · rw [edgeWeight,edgeWeight,if_neg h,if_neg (fun hi => h (hi.trans hIJ))]
    exact Real.exp_le_exp.mpr (neg_le_neg (edgeEnergy_mono hδ hδ1
      (card_le_card (show e∩I ⊆ e∩J from fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1,hIJ (mem_inter.mp hx).2⟩))))

private lemma weight_prod (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :
    weight C r δ I = ∏ e ∈ C, edgeWeight r δ e I := by
  unfold weight
  by_cases h : independent C I
  · rw [if_pos h,energy,← sum_neg_distrib,Real.exp_sum]
    exact prod_congr rfl fun e he => (if_neg (h e he)).symm
  · rw [if_neg h]
    classical
    unfold independent at h
    push Not at h
    obtain ⟨e,he,hs⟩ := h
    exact (prod_eq_zero (f := fun e => edgeWeight r δ e I) he (if_pos hs)).symm

/-- Within a petal, deleting one of its vertices provides a second state of at
least the mass of the full petal. -/
private lemma petal_estimate {P : Finset X} {r : ℕ} (hP : P.card = r) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : P.powerset → ℝ) (hm : ∀ S, 0 ≤ m S) (hm0 : 0 < m ⟨∅,by simp⟩)
    (hmono : ∀ S T, S.val ⊆ T.val → m T ≤ m S) :
    let a (S : P.powerset) := m S * Real.exp (-edgeEnergy r δ S.val.card)
    let b (S : P.powerset) := if S.val.card = r then 0 else
      m S * Real.exp (-edgeEnergy r δ (S.val.card+1))
    let A := ∑ S, a S
    let B := ∑ S, b S
    0 < B ∧ B ≤ A ∧ A ≤ (2*Real.exp 1)*B ∧
      A-B ≤ ∑ S, a S * linkScore r δ S.val.card := by
  classical
  dsimp only
  let a (S : P.powerset) := m S * Real.exp (-edgeEnergy r δ S.val.card)
  let b (S : P.powerset) := if S.val.card = r then 0 else
    m S * Real.exp (-edgeEnergy r δ (S.val.card+1))
  let A := ∑ S, a S
  let B := ∑ S, b S
  change 0 < B ∧ B ≤ A ∧ A ≤ (2*Real.exp 1)*B ∧
      A-B ≤ ∑ S, a S * linkScore r δ S.val.card
  have ha (S) : 0 ≤ a S := by dsimp [a]; positivity [hm S]
  have hb (S) : 0 ≤ b S := by dsimp [b]; split <;> positivity [hm S]
  have hB : 0 < B := by
    have hh := single_le_sum (s := (univ : Finset P.powerset))
      (f := b) (fun S _ => hb S) (mem_univ ⟨∅,by simp⟩)
    have hne : (0 : ℕ) ≠ r := by omega
    exact (by simpa [b,hne,edgeEnergy] using hm0 : 0 < b ⟨∅,mem_powerset.mpr (empty_subset _)⟩).trans_le hh
  have hl (S) : b S ≤ a S := by
    by_cases h : S.val.card = r
    · simpa [b,h] using ha S
    · rw [show b S = _ from if_neg h]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (edgeEnergy_mono hδ hδ1 (by omega)))) (hm S)
  let topP : P.powerset := ⟨P,mem_powerset.mpr subset_rfl⟩
  let U := (univ : Finset P.powerset).erase topP
  have hne (S) (hS : S ∈ U) : S.val.card ≠ r := by
    intro he
    have hsub := mem_powerset.mp S.property
    apply (mem_erase.mp hS).1
    exact Subtype.ext (eq_of_subset_of_card_le hsub (hP.trans he.symm).le)
  have hc (S : P.powerset) : linkScore r δ S.val.card ≤ 1 := by
    unfold linkScore
    split
    · exact pow_le_one₀ hδ hδ1
    · norm_num
  have haB (S) (hS : S ∈ U) : a S ≤ Real.exp 1 * b S := by
    have he := (energy_step (r := r) (s := S.val.card) hδ).trans (hc S)
    rw [show b S = _ from if_neg (hne S hS)]
    dsimp [a]
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hm S)
  obtain ⟨p,hp⟩ := card_pos.mp (hP ▸ hr)
  let drop : P.powerset := ⟨P.erase p,mem_powerset.mpr (erase_subset _ _)⟩
  have hdrop : drop ∈ U := by
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    have hh : p ∈ drop.val := by rw [h]; exact hp
    simp [drop] at hh
  have htop : a topP ≤ a drop := by
    refine mul_le_mul (hmono _ _ (erase_subset _ _)) (Real.exp_le_exp.mpr
      (neg_le_neg (edgeEnergy_mono hδ hδ1 (card_le_card (erase_subset _ _)))))
      (Real.exp_pos _).le (hm drop)
  have hbound : A ≤ 2*Real.exp 1*B := by
    have hsa : A = (∑ S ∈ U, a S) + a topP := by
      exact (sum_erase_add _ _ (mem_univ topP)).symm
    have hsb : B = ∑ S ∈ U, b S := by
      have hh := sum_erase_add (univ : Finset P.powerset) b (mem_univ topP)
      rw [show b topP = 0 from if_pos hP,add_zero] at hh
      exact hh.symm
    have hi := htop.trans (single_le_sum (s := U) (fun S _ => ha S) hdrop)
    have hh := sum_le_sum (s := U) haB
    rw [← mul_sum, ← hsb] at hh
    linarith only [hsa,hi,hh]
  refine ⟨hB, sum_le_sum (fun S _ => hl S), hbound, ?_⟩
  rw [show A-B = ∑ S, (a S - b S) by rw [sum_sub_distrib]]
  apply sum_le_sum
  intro S _
  by_cases hh : S.val.card = r
  · simp [b,hh,linkScore,hr]
  have hs := energy_step (r := r) (s := S.val.card) hδ
  let y := edgeEnergy r δ (S.val.card+1) - edgeEnergy r δ S.val.card
  have hb' : b S = a S * Real.exp (-y) := by
    dsimp [a,b,y]
    rw [if_neg hh,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hh' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (ha S)
  rw [hb']
  dsimp [y] at hh'
  nlinarith only [hh', mul_le_mul_of_nonneg_left hs (ha S)]

private lemma product_score {L : Type*} [Fintype L] (a b u : L → ℝ) (d : ℝ) (hd : 1 ≤ d)
    (hb : ∀ i, 0 < b i) (hba : ∀ i, b i ≤ a i)
    (hu : ∀ i, 0 ≤ u i)
    (h₁ : ∀ i, a i ≤ (2*Real.exp 1)*b i)
    (h₂ : ∀ i, a i-b i ≤ a i*u i) :
    Real.log d / (8*Real.exp 1) * ((∏ i,a i)+(∏ i,b i)) ≤
      d*(∏ i,b i)+(∏ i,a i)*∑ i,u i := by
  let A := ∏ i, a i
  let B := ∏ i, b i
  let U := ∑ i, u i
  let K := 2*Real.exp 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Real.one_le_exp zero_le_one]
  have hK' : 0 < K := by linarith
  have ha (i) : 0 < a i := (hb i).trans_le (hba i)
  have hA : 0 < A := prod_pos (fun i _ => ha i)
  have hB : 0 < B := prod_pos (fun i _ => hb i)
  have hAB : B ≤ A := prod_le_prod (fun i _ => (hb i).le) (fun i _ => hba i)
  have hU : 0 ≤ U := sum_nonneg (fun i _ => hu i)
  have hlog : Real.log (A/B) ≤ K*U := by
    dsimp only [A,B,U]
    rw [Real.log_div hA.ne' hB.ne',Real.log_prod (fun i _ => (ha i).ne'),
      Real.log_prod (fun i _ => (hb i).ne'),← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Real.log_div (ha i).ne' (hb i).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (ha i) (hb i))).trans ?_
    have h := mul_le_mul_of_nonneg_right (h₁ i) (hu i)
    have h' : (a i-b i) / b i ≤ K*u i := by
      rw [div_le_iff₀ (hb i)]
      nlinarith only [h₂ i,h]
    rwa [sub_div,div_self (hb i).ne'] at h'
  have hd0 : 0 < d := by linarith
  have hdlog := Real.log_nonneg hd
  rw [show (8 : ℝ) * Real.exp 1 = 4*K by dsimp [K]; ring]
  change Real.log d / (4*K) * (A+B) ≤ d*B+A*U
  by_cases h : Real.log d / (2*K) ≤ U
  · have hAB' : A+B ≤ 2*A := by linarith
    have hh := mul_le_mul_of_nonneg_left hAB'
      (show 0 ≤ Real.log d / (4*K) by positivity)
    have hh' := mul_le_mul_of_nonneg_left h hA.le
    have hE : Real.log d / (4*K) * (2*A) = A*(Real.log d/(2*K)) := by ring
    rw [hE] at hh
    linarith only [hh,hh',mul_nonneg hd0.le hB.le]
  · have hh : K * U ≤ Real.log d / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp (lt_of_not_ge h)
      linarith
    have hratio : A ≤ Real.exp (Real.log d/2)*B := by
      apply (div_le_iff₀ hB).mp
      have hh' := Real.exp_le_exp.mpr (hlog.trans hh)
      rwa [Real.exp_log (div_pos hA hB)] at hh'
    let R := Real.exp (Real.log d/2)
    have hR : 0 < R := Real.exp_pos _
    have hRd : R^2 = d := by
      dsimp [R]
      rw [sq,← Real.exp_add,show Real.log d / 2 + Real.log d / 2 = Real.log d by ring,
        Real.exp_log hd0]
    have hLogR : Real.log d / 2 ≤ R := by linarith [Real.add_one_le_exp (Real.log d / 2)]
    have hLogK : Real.log d / (4*K) ≤ R/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hLogR,mul_le_mul_of_nonneg_left hK hR.le]
    have hAplus : A+B ≤ 2*R*B := by
      change A ≤ R*B at hratio
      linarith
    calc
      _ ≤ (R/2)*(2*R*B) := mul_le_mul hLogK hAplus (by positivity) (by positivity)
      _ = d*B := by rw [← hRd]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma additive_product_sum {L : Type*} [Fintype L] [DecidableEq L]
    {A : L → Type*} [∀ i, Fintype (A i)] (w s : (i : L) → A i → ℝ) (hw : ∀ i, (∑ a,w i a) ≠ 0) :
    (∑ x : (i : L) → A i, (∏ i, w i (x i)) * ∑ i, s i (x i)) =
      (∏ i, ∑ a,w i a) * ∑ i, (∑ a,w i a*s i a)/(∑ a,w i a) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  let r (j : L) (a : A j) := (if j = i then w j a*s j a else w j a)
  have hprod (x : (j : L) → A j) :
      (∏ j,w j (x j)) * s i (x i) = ∏ j,r j (x j) := by
    have hs : (∏ j : L, if j = i then s j (x j) else (1:ℝ)) = s i (x i) := by
      simp
    rw [← hs, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    by_cases hji : j = i <;> simp [r,hji]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [← prod_mul_prod_compl ({i} : Finset L), ← prod_mul_prod_compl ({i} : Finset L)]
  simp only [prod_singleton,r,if_pos]
  have hrest : (∏ j ∈ ({i} : Finset L)ᶜ, ∑ a,r j a) =
      ∏ j ∈ ({i} : Finset L)ᶜ, ∑ a,w j a := by
    apply prod_congr rfl
    intro j hj
    have hj' : j ≠ i := by simpa using hj
    simp [r,hj']
  rw [hrest]
  field_simp [hw i]


set_option maxHeartbeats 3000000 in
private lemma local_average [Fintype X] {Q : Finset X} {C : Finset (Finset X)} {v : X}
    (hv : v ∈ Q) {r : ℕ} (hr : 2 ≤ r) {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 1 ≤ d)
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = r+1) (hl : linear C) (ht : triangleFree C) :
    Real.log d / (8 * Real.exp 1) * (∑ I ∈ Q.powerset, weight C r δ I) ≤
      ∑ I ∈ Q.powerset, weight C r δ I * score C r δ d v I := by
  classical
  let L := incidence C v
  let P (i : L) := i.val.erase v
  let N := (univ : Finset L).biUnion P
  let O := Q \ insert v N
  let W := C.filter (fun e => v ∉ e)
  let A (i : L) := (P i).powerset
  have hL (i : L) : i.val ∈ C ∧ v ∈ i.val := mem_filter.mp i.property
  have hP (i : L) : (P i).card = r := by
    change (i.val.erase v).card = r
    rw [card_erase_of_mem (hL i).2,(hC _ (hL i).1).2]
    omega
  have hPQ (i : L) : P i ⊆ Q := (erase_subset _ _).trans (hC _ (hL i).1).1
  have hPv (i : L) : v ∉ P i := notMem_erase _ _
  have hPO (i : L) {x : X} (hx : x ∈ P i) : x ∉ O := by
    intro ho
    exact (mem_sdiff.mp ho).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  have hOv : v ∉ O := by simp [O]
  have hPair (i j : L) (hx : ∃ x ∈ P i, x ∈ P j) : i = j := by
    obtain ⟨x,hi,hj⟩ := hx
    by_contra hn
    have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
    have h₁ := hl i.val (hL i).1 j.val (hL j).1 hne
    obtain ⟨hxv,hxi⟩ := mem_erase.mp hi
    have h₂ : 1 < (i.val∩j.val).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨hxi,(mem_erase.mp hj).2⟩,
        v,mem_inter.mpr ⟨(hL i).2,(hL j).2⟩,hxv⟩
    omega
  let meet (e : Finset X) (i : L) := (e ∩ P i).Nonempty
  have hMeet (e) (he : e ∈ W) (i j : L) (hi : meet e i) (hj : meet e j) : i = j := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨y,hy⟩ := hj
    obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
    obtain ⟨hye,hyj⟩ := mem_inter.mp hy
    by_contra hij
    have hxy : x ≠ y := by
      intro heq
      exact hij (hPair i j ⟨x,hxi,heq ▸ hyj⟩)
    have hve := (mem_filter.mp he).2
    exact ht e (mem_filter.mp he).1 i.val (hL i).1 j.val (hL j).1
      (fun hh => hve (hh ▸ (hL i).2)) (fun hh => hij (Subtype.ext hh))
      (fun hh => hve (hh ▸ (hL j).2))
      x (mem_inter.mpr ⟨hxe,(mem_erase.mp hxi).2⟩)
      v (mem_inter.mpr ⟨(hL i).2,(hL j).2⟩)
      y (mem_inter.mpr ⟨(mem_erase.mp hyj).2,hye⟩)
      (mem_erase.mp hxi).1 (mem_erase.mp hyj).1.symm hxy.symm
  let own (e : Finset X) : Option L := if h : ∃ i, meet e i then some h.choose else none
  have hOwn (e) (he : e ∈ W) (i : L) (hi : meet e i) : own e = some i := by
    have h : ∃ j, meet e j := ⟨i,hi⟩
    dsimp only [own]
    rw [dif_pos h,hMeet e he h.choose i h.choose_spec hi]
  let mk (T : Finset X) (b : Bool) (σ : (i : L) → A i) :=
    (if b then {v} else ∅) ∪ T ∪ (univ : Finset L).biUnion (fun i => (σ i).val)
  have memMk (T) (b : Bool) (σ : (i : L) → A i) (x : X) :
      x ∈ mk T b σ ↔ (x = v ∧ b = true) ∨ x ∈ T ∨ ∃ i, x ∈ (σ i).val := by
    cases b <;> simp [mk]
  have hσ {σ : (i : L) → A i} (i : L) : (σ i).val ⊆ P i :=
    mem_powerset.mp (σ i).property
  have mkV {T} (hT : T ⊆ O) (b) (σ) : v ∈ mk T b σ ↔ b = true := by
    rw [memMk]
    simp only [true_and]
    exact ⟨fun h => h.elim id (fun h => h.elim (fun h => (hOv (hT h)).elim)
      (fun ⟨i,hi⟩ => (hPv i (hσ i hi)).elim)), Or.inl⟩
  have mkP {T} (hT : T ⊆ O) (b) (σ) (i : L) {x : X} (hx : x ∈ P i) :
      x ∈ mk T b σ ↔ x ∈ (σ i).val := by
    rw [memMk]
    constructor
    · rintro (⟨he,_⟩ | he | ⟨j,hj⟩)
      · exact ((mem_erase.mp hx).1 he).elim
      · exact (hPO i hx (hT he)).elim
      · have : j = i := hPair j i ⟨x,hσ j hj,hx⟩
        subst j
        exact hj
    · exact fun h => Or.inr (Or.inr ⟨i,h⟩)
  have mkO {T} (hT : T ⊆ O) (b) (σ) : mk T b σ ∩ O = T := by
    ext x
    rw [mem_inter,memMk]
    exact ⟨fun ⟨h,hO⟩ => h.elim (fun ⟨h,_⟩ => (hOv (h ▸ hO)).elim)
      (fun h => h.elim id (fun ⟨i,hi⟩ => (hPO i (hσ i hi) hO).elim)),
      fun h => ⟨Or.inr (Or.inl h),hT h⟩⟩
  have mkQ {T} (hT : T ⊆ O) (b) (σ) : mk T b σ ⊆ Q := by
    intro x hx
    rcases (memMk T b σ x).mp hx with ⟨rfl,_⟩ | hh | ⟨i,hi⟩
    · exact hv
    · exact (mem_sdiff.mp (hT hh)).1
    · exact hPQ i (hσ i hi)
  have hstarInter {T} (hT : T ⊆ O) (b : Bool) (σ) (i : L) :
      i.val ∩ mk T b σ = if b then insert v (σ i).val else (σ i).val := by
    ext x
    by_cases hx : x = v
    · subst x
      have hh := mkV hT b σ
      have hi : v ∉ (σ i).val := fun h => hPv i (hσ i h)
      cases b <;> simp [mem_inter,(hL i).2,hh,hi]
    · have hp : x ∈ i.val ↔ x ∈ P i := by simp [P,hx]
      rw [mem_inter,hp]
      have he : x ∈ P i ∧ x ∈ mk T b σ ↔ x ∈ (σ i).val :=
        ⟨fun ⟨hp',hm⟩ => (mkP hT b σ i hp').mp hm,
          fun hm => ⟨hσ i hm,(mkP hT b σ i (hσ i hm)).mpr hm⟩⟩
      cases b <;> simpa [hx] using he
  let m (T : Finset X) (i : L) (S : A i) :=
    ∏ e ∈ W.filter (fun e => own e = some i), edgeWeight r δ e (T ∪ S.val)
  let a (T : Finset X) (i : L) (S : A i) :=
    m T i S * Real.exp (-edgeEnergy r δ S.val.card)
  let f (T : Finset X) (i : L) (S : A i) :=
    if S.val.card = r then 0 else m T i S * Real.exp (-edgeEnergy r δ (S.val.card+1))
  let k (T : Finset X) := ∏ e ∈ W.filter (fun e => own e = none), edgeWeight r δ e T
  have hWeight {T} (hT : T ⊆ O) (b : Bool) (σ : (i : L) → A i) :
      weight C r δ (mk T b σ) = k T * ∏ i, (if b then f T i (σ i) else a T i (σ i)) := by
    have hcong (e I J : Finset X) (h : ∀ x ∈ e, x ∈ I ↔ x ∈ J) :
        edgeWeight r δ e I = edgeWeight r δ e J := by
      have h₁ : e ⊆ I ↔ e ⊆ J := ⟨fun hi x hx => (h x hx).mp (hi hx),
        fun hj x hx => (h x hx).mpr (hj hx)⟩
      have h₂ : e ∩ I = e ∩ J := by
        ext x
        rw [mem_inter,mem_inter]
        exact and_congr_right (h x)
      simp [edgeWeight,h₁,h₂]
    have hAway (e) (he : e ∈ W) (x) (hx : x ∈ e) :
        x ∈ mk T b σ ↔ x ∈ T ∨ ∃ i, own e = some i ∧ x ∈ (σ i).val := by
      rw [memMk]
      constructor
      · rintro (⟨rfl,_⟩ | ht | ⟨i,hi⟩)
        · exact ((mem_filter.mp he).2 hx).elim
        · exact Or.inl ht
        · exact Or.inr ⟨i,hOwn e he i ⟨x,mem_inter.mpr ⟨hx,hσ i hi⟩⟩,hi⟩
      · rintro (ht | ⟨i,_,hi⟩)
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨i,hi⟩)
    have ha' : (∏ e ∈ W, edgeWeight r δ e (mk T b σ)) = k T * ∏ i, m T i (σ i) := by
      rw [← Finset.prod_fiberwise W own,Fintype.prod_option]
      congr 1
      · apply prod_congr rfl
        intro e he
        obtain ⟨he,hh⟩ := mem_filter.mp he
        apply hcong
        intro x hx
        rw [hAway e he x hx]
        simp [hh]
      · apply prod_congr rfl
        intro i _
        apply prod_congr rfl
        intro e he
        obtain ⟨he,hh⟩ := mem_filter.mp he
        apply hcong
        intro x hx
        rw [hAway e he x hx]
        simp [hh]
    have hs (i : L) : edgeWeight r δ i.val (mk T b σ) =
        if b then (if (σ i).val.card = r then 0 else
          Real.exp (-edgeEnergy r δ ((σ i).val.card+1))) else
          Real.exp (-edgeEnergy r δ (σ i).val.card) := by
      cases b with
      | false =>
        have hno : ¬ i.val ⊆ mk T false σ :=
          fun hs => by simpa [mkV hT false σ] using hs (hL i).2
        simp [edgeWeight,hno,hstarInter hT]
      | true =>
        have hcard : (i.val∩mk T true σ).card = (σ i).val.card+1 := by
          rw [hstarInter hT]
          simp [card_insert_of_notMem (fun h => hPv i (hσ i h))]
        have hiff : i.val ⊆ mk T true σ ↔ (σ i).val.card = r := by
          constructor
          · intro h
            have hh := inter_eq_left.mpr h
            rw [hh,(hC _ (hL i).1).2] at hcard
            omega
          · intro h
            have hsub : i.val ∩ mk T true σ ⊆ i.val := inter_subset_left
            have heq := eq_of_subset_of_card_le hsub
              (by rw [hcard,h,(hC _ (hL i).1).2])
            exact heq ▸ inter_subset_right
        simp [edgeWeight,hiff,hcard]
    rw [weight_prod, ← prod_filter_not_mul_prod_filter C (fun e => v ∈ e)]
    change (∏ e ∈ W, _) * (∏ e ∈ L, _) = _
    rw [ha', ← prod_coe_sort L (fun e => edgeWeight r δ e (mk T b σ)),
      mul_assoc, ← prod_mul_distrib]
    apply congrArg (k T * ·)
    apply prod_congr rfl
    intro i _
    rw [hs i]
    cases b <;> simp [a,f,mul_ite]
  have hScore {T} (hT : T ⊆ O) (b : Bool) (σ : (i : L) → A i) :
      score C r δ d v (mk T b σ) =
        if b then d else ∑ i, linkScore r δ (σ i).val.card := by
    unfold score
    cases b
    · have hnot : v ∉ mk T false σ := by simp [mkV hT]
      simp only [hnot,Bool.false_eq_true,if_false]
      rw [show incidence C v = L from rfl, ← sum_coe_sort]
      exact sum_congr rfl (fun i _ => by rw [hstarInter hT]; rfl)
    · have hmem : v ∈ mk T true σ := (mkV hT true σ).mpr rfl
      simp [hmem]
  have htag (I) (_ : I ∈ Q.powerset) : I ∩ O ∈ O.powerset :=
    mem_powerset.mpr inter_subset_right
  rw [← sum_fiberwise_of_maps_to htag (fun I => weight C r δ I),
    ← sum_fiberwise_of_maps_to htag (fun I => weight C r δ I * score C r δ d v I),mul_sum]
  apply sum_le_sum
  intro T hT
  let S := Q.powerset.filter (fun I => I ∩ O = T)
  have hTsub := mem_powerset.mp hT
  by_cases hTind : independent C T
  swap
  · have hz (I) (hi : I ∈ S) : weight C r δ I = 0 := by
      have hTI : T ⊆ I := (mem_filter.mp hi).2 ▸ inter_subset_left
      rw [weight,if_neg (fun h => hTind (fun e he hs => h e he (hs.trans hTI)))]
    change _ * (∑ I ∈ S, _) ≤ ∑ I ∈ S, _
    rw [sum_eq_zero hz, sum_eq_zero (fun I hi => by rw [hz I hi,zero_mul]),
      mul_zero]
  let join (w : Bool × ((i : L) → A i)) : S :=
    ⟨mk T w.1 w.2,mem_filter.mpr ⟨mem_powerset.mpr (mkQ hTsub _ _),mkO hTsub _ _⟩⟩
  let read (I : S) : Bool × ((i : L) → A i) :=
    (decide (v ∈ I.val), fun i => ⟨I.val∩P i,mem_powerset.mpr inter_subset_right⟩)
  have hRead : Function.LeftInverse read join := by
    rintro ⟨b,σ⟩
    apply Prod.ext
    · change decide (v ∈ mk T b σ) = b
      cases b <;> simp [mkV hTsub]
    · funext i
      apply Subtype.ext
      ext x
      change x ∈ mk T b σ ∩ P i ↔ x ∈ (σ i).val
      exact ⟨fun hi => (mkP hTsub b σ i (mem_inter.mp hi).2).mp (mem_inter.mp hi).1,
        fun hi => mem_inter.mpr ⟨(mkP hTsub b σ i (hσ i hi)).mpr hi,hσ i hi⟩⟩
  have hJoin : Function.RightInverse read join := by
    intro I
    apply Subtype.ext
    ext x
    change x ∈ mk T (decide (v ∈ I.val))
      (fun i => ⟨I.val∩P i,mem_powerset.mpr inter_subset_right⟩) ↔ x ∈ I.val
    rw [memMk,decide_eq_true_eq]
    have hI := mem_filter.mp I.property
    constructor
    · rintro (⟨rfl,h⟩ | hx | ⟨i,hi⟩)
      · exact h
      · rw [← hI.2] at hx
        exact (mem_inter.mp hx).1
      · exact (mem_inter.mp hi).1
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl ⟨hxv,hxv ▸ hx⟩
      by_cases hxN : x ∈ N
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxN
        exact Or.inr (Or.inr ⟨i,mem_inter.mpr ⟨hx,hi⟩⟩)
      · apply Or.inr ∘ Or.inl
        rw [← hI.2]
        exact mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_powerset.mp hI.1 hx,
          by simp [hxv,hxN]⟩⟩
  let E : (Bool × ((i : L) → A i)) ≃ S := ⟨join,read,hRead,hJoin⟩
  have reindex (g : Finset X → ℝ) :
      (∑ I ∈ S,g I) = ∑ z : Bool × ((i : L) → A i), g (mk T z.1 z.2) := by
    rw [← sum_coe_sort]
    exact (Fintype.sum_equiv E (fun z => g (mk T z.1 z.2)) (fun I => g I.val)
      (fun _ => rfl)).symm
  change _ * (∑ I ∈ S, _) ≤ ∑ I ∈ S, _
  rw [reindex,reindex]
  simp only [Fintype.sum_prod_type,hWeight hTsub,hScore hTsub]
  rw [Fintype.univ_bool]
  simp only [sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton,
    Bool.false_eq_true,if_false]
  -- Each product of petal masses is a finite sum over the choices in those petals.
  let aa (i : L) := ∑ S, a T i S
  let bb (i : L) := ∑ S, f T i S
  let g (i : L) (S : A i) := linkScore r δ S.val.card
  let uu (i : L) := (∑ S, a T i S * g i S) / aa i
  have hm (i : L) (S : A i) : 0 ≤ m T i S :=
    prod_nonneg (fun _ _ => edgeWeight_nonneg _ _ _ _)
  have hm₀ (i : L) : 0 < m T i ⟨∅,by simp [A]⟩ := by
    apply prod_pos
    intro e he
    have he' : e ∈ C := (mem_filter.mp (mem_filter.mp he).1).1
    simp [edgeWeight,hTind e he']; positivity
  have hmmono (i : L) (S R : A i) (h : S.val ⊆ R.val) : m T i R ≤ m T i S :=
    prod_le_prod (fun _ _ => edgeWeight_nonneg _ _ _ _)
      (fun e _ => edgeWeight_antitone hδ.le hδ1 e
        (union_subset subset_union_left (h.trans subset_union_right)))
  have hp (i : L) := petal_estimate (hP i) (by omega : 0 < r) hδ.le hδ1 (m T i)
    (hm i) (hm₀ i) (hmmono i)
  have hpa (i : L) : 0 < aa i := (hp i).1.trans_le (hp i).2.1
  have huu (i : L) : 0 ≤ uu i := by
    apply div_nonneg _ (hpa i).le
    exact sum_nonneg (fun j _ => mul_nonneg (by dsimp [a]; positivity [hm i j])
      (linkScore_nonneg hδ.le))
  have hineq (i : L) : aa i-bb i ≤ aa i*uu i := by
    have h := (hp i).2.2.2
    have h' : aa i * uu i = ∑ S, a T i S * g i S := by
      dsimp [uu]
      field_simp [(hpa i).ne']
    exact h'.symm ▸ h
  have hprod := product_score aa bb uu d hd (fun i => (hp i).1)
    (fun i => (hp i).2.1) huu (fun i => (hp i).2.2.1) hineq
  have hadd := additive_product_sum (a T) g (fun i => (hpa i).ne')
  have hk : 0 ≤ k T := prod_nonneg (fun _ _ => edgeWeight_nonneg _ _ _ _)
  have hcalc := mul_le_mul_of_nonneg_left hprod hk
  have haTot : (∑ σ : (i : L) → A i, k T * ∏ i, a T i (σ i)) = k T * ∏ i, aa i := by
    rw [← mul_sum, ← Fintype.prod_sum]
  have hbTot : (∑ σ : (i : L) → A i, k T * ∏ i, f T i (σ i)) = k T * ∏ i, bb i := by
    rw [← mul_sum, ← Fintype.prod_sum]
  have haScore : (∑ σ : (i : L) → A i, (k T * ∏ i, a T i (σ i)) * ∑ i,g i (σ i)) =
      k T * ((∏ i,aa i) * ∑ i, uu i) := by
    simp_rw [mul_assoc]
    rw [← mul_sum,hadd]
  have hbScore : (∑ σ : (i : L) → A i, (k T * ∏ i, f T i (σ i)) * d) =
      k T * (d * ∏ i,bb i) := by
    rw [← sum_mul, hbTot]
    ring
  change _ * ((∑ σ : (i : L) → A i, k T * ∏ i, f T i (σ i)) +
      (∑ σ : (i : L) → A i, k T * ∏ i, a T i (σ i))) ≤
      (∑ σ : (i : L) → A i, (k T * ∏ i, f T i (σ i)) * d) +
      (∑ σ : (i : L) → A i, (k T * ∏ i, a T i (σ i)) * ∑ i,g i (σ i))
  rw [haTot,hbTot,haScore,hbScore]
  calc
    _ = k T * (Real.log d / (8*Real.exp 1) * ((∏ i,aa i)+(∏ i,bb i))) := by ring
    _ ≤ k T * (d*(∏ i,bb i)+(∏ i,aa i)*∑ i,uu i) := hcalc
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private lemma independent_growth (r : ℕ) (hr : 2 ≤ r) (B : ℝ) (hB : 1 ≤ B) :
    ∃ d₀ : ℝ, ∀ {d : ℝ}, d₀ ≤ d → ∀ {X : Type} [Fintype X] [DecidableEq X]
      {Q : Finset X} {C : Finset (Finset X)},
      Q.Nonempty → (∀ e ∈ C, e ⊆ Q ∧ e.card = r + 1) →
      (∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) →
      linear C → triangleFree C →
      ∃ I ⊆ Q, independent C I ∧ B * (Q.card : ℝ) / d < I.card := by
  let c := 8 * Real.exp 1
  let a := 2*c*(r+1 : ℝ)*B
  let K := B + (r+1 : ℝ)*a^(r-1)*B + (r+1 : ℝ)*B/a
  have hc : 0 < c := by positivity
  have hB0 : 0 < B := by linarith
  have ha : 0 < a := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨max (max a B) (Real.exp (2*c*(K+1))), ?_⟩
  intro d hd₀ X _ _ Q C hQ hC hdeg hl ht
  classical
  have hdB : B ≤ d := (le_max_right a B).trans ((le_max_left _ _).trans hd₀)
  have hda : a ≤ d := (le_max_left a B).trans ((le_max_left _ _).trans hd₀)
  have hd : 0 < d := hB0.trans_le hdB
  have hd1 : 1 ≤ d := hB.trans hdB
  have hdlog : 2*c*(K+1) ≤ Real.log d := by
    simpa using Real.log_le_log (Real.exp_pos (2*c*(K+1)))
      ((le_max_right (max a B) _).trans hd₀)
  let δ := a/d
  have hδ : 0 < δ := div_pos ha hd
  have hδ1 : δ ≤ 1 := (div_le_one hd).mpr hda
  let N := (Q.card : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast card_pos.mpr hQ
  let m := B*N/d
  have hm : 0 < m := by positivity
  have hmN : m ≤ N := by
    dsimp [m]
    rw [div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hdB hN.le]
  by_contra! hsmall
  let S := Q.powerset.filter (independent C)
  let z := energy C r δ
  let w := weight C r δ
  let Z := ∑ I ∈ Q.powerset, w I
  have hS (I : Finset X) (hI : I ∈ S) : (I.card : ℝ) ≤ m :=
    hsmall I (mem_powerset.mp (mem_filter.mp hI).1) (mem_filter.mp hI).2
  have hS0 : (∅ : Finset X) ∈ S := by
    apply mem_filter.mpr
    refine ⟨by simp, ?_⟩
    intro e he h
    have he' := (hC e he).2
    have hh := card_le_card h
    rw [card_empty] at hh
    omega
  have hz0 : z ∅ = 0 := by simp [z,energy,edgeEnergy]
  have hw (I : Finset X) : 0 ≤ w I := by
    unfold w weight
    split <;> positivity
  have hSum (g : Finset X → ℝ) :
      (∑ I ∈ Q.powerset, w I * g I) = ∑ I ∈ S, Real.exp (-z I) * g I := by
    rw [sum_filter]
    apply sum_congr rfl
    intro I hI
    by_cases hIc : independent C I <;> simp [w,weight,z,hIc]
  have hZ1 : 1 ≤ Z := by
    have hh := hSum (fun _ => 1)
    simp only [mul_one] at hh
    rw [show Z = _ from hh]
    have h := single_le_sum (s := S) (f := fun I => Real.exp (-z I))
      (fun I _ => (Real.exp_pos _).le) hS0
    simpa [hz0] using h
  have hE : (∑ I ∈ Q.powerset, w I * z I) ≤ Z * Real.log (S.card : ℝ) := by
    rw [hSum]
    have hh := hSum (fun _ => 1)
    simp only [mul_one] at hh
    rw [show Z = _ from hh]
    exact energy_bound S z ⟨∅,hS0,hz0⟩
  have hCount : Real.log (S.card : ℝ) ≤ m * (1 + Real.log d) := by
    have hsc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨∅,hS0⟩)
    have hcard : (S.card : ℝ) ≤ ((Q.powerset.filter fun T => (T.card : ℝ) ≤ m).card : ℝ) := by
      exact_mod_cast card_le_card (show S ⊆ _ from fun I hI =>
        mem_filter.mpr ⟨(mem_filter.mp hI).1,hS I hI⟩)
    have hu := Real.log_le_log hsc (hcard.trans
      (OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.card_small_subsets_le Q m hm hmN))
    change Real.log (S.card : ℝ) ≤ Real.log ((Real.exp 1 * N / m)^m) at hu
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity : Real.exp 1 * N ≠ 0) hm.ne',
      Real.log_mul (Real.exp_pos _).ne' hN.ne', Real.log_exp] at hu
    have hf : N / m ≤ d := by
      rw [div_le_iff₀ hm]
      have h := mul_le_mul_of_nonneg_right hB hN.le
      have hh : d*m = B*N := by dsimp [m]; field_simp
      rw [hh]
      simpa using h
    have hh := Real.log_le_log (div_pos hN hm) hf
    rw [Real.log_div hN.ne' hm.ne'] at hh
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  have hSumLower : (N * (Real.log d/c)) * Z ≤
      ∑ v ∈ Q, ∑ I ∈ Q.powerset, w I * score C r δ d v I := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    exact local_average hv hr hδ hδ1 hd1 hC hl ht
  have hU (I : Finset X) (hI : I ∈ Q.powerset) :
      w I * ∑ v ∈ Q, score C r δ d v I ≤
        w I * ((d + (r+1 : ℝ)*δ^(r-1)*d^r)*m + ((r+1 : ℝ)/δ)*z I) := by
    by_cases h : independent C I
    · apply mul_le_mul_of_nonneg_left _ (hw I)
      refine (score_upper (mem_powerset.mp hI) hδ hδ1 hC hdeg).trans ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hS I (mem_filter.mpr ⟨hI,h⟩)) (by positivity)) le_rfl
    · simp [w,weight,h]
  rw [sum_comm] at hSumLower
  simp_rw [← mul_sum] at hSumLower
  have hSumUpper := sum_le_sum (fun I hI => hU I hI)
  simp_rw [mul_add, ← mul_assoc, mul_comm (w _) ((r+1 : ℝ)/δ),
    mul_assoc ((r+1 : ℝ)/δ)] at hSumUpper
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum] at hSumUpper
  change _ ≤ Z * (d + (r+1 : ℝ)*δ^(r-1)*d^r)*m +
    ((r+1 : ℝ)/δ) * ∑ I ∈ Q.powerset, w I * z I at hSumUpper
  have hCoef : 0 ≤ (r+1 : ℝ)/δ := by positivity
  have hUpper := hSumUpper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hE.trans (mul_le_mul_of_nonneg_left hCount (by linarith : 0 ≤ Z))) hCoef))
  have hMain : N * (Real.log d/c) ≤
      (d + (r+1 : ℝ)*δ^(r-1)*d^r)*m + ((r+1 : ℝ)/δ)*(m*(1+Real.log d)) := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < Z)).mp
    convert hSumLower.trans hUpper using 1 <;> ring
  have hpow : δ^(r-1)*d^r = a^(r-1)*d := by
    have hh : r = (r-1)+1 := by omega
    rw [show d^r = d^(r-1)*d from by conv_lhs => rw [hh]; rw [pow_succ]]
    dsimp [δ]
    rw [div_pow]
    field_simp
  have hconst : (r+1 : ℝ)*B/a = 1/(2*c) := by
    dsimp [a]
    field_simp
  rw [mul_assoc (r+1 : ℝ), hpow] at hMain
  have hRHS : (d + (r+1 : ℝ)*(a^(r-1)*d))*m + ((r+1 : ℝ)/δ)*(m*(1+Real.log d)) =
      N*(K + Real.log d/(2*c)) := by
    dsimp only [m,δ,K]
    rw [show Real.log d / (2*c) = ((r+1 : ℝ)*B/a)*Real.log d by rw [hconst]; ring]
    field_simp
    ring
  rw [hRHS] at hMain
  have hh : Real.log d / c ≤ K + Real.log d / (2*c) :=
    (mul_le_mul_iff_left₀ hN).mp (by simpa only [mul_comm N] using hMain)
  have heq : Real.log d / c = 2 * (Real.log d / (2*c)) := by ring
  have hlast : Real.log d ≤ K*(2*c) := (div_le_iff₀ (by positivity)).mp (by linarith)
  nlinarith only [hlast,hdlog,hc]

end Weighted

/-- At fixed uniformity, locally sparse hypergraphs of maximum degree at most `d^r`
have independent sets of size greater than any prescribed constant times `|Q|/d`
once `d` is large enough. -/
private lemma large_independent (r : ℕ)
    (hr : 2 ≤ r) (B : ℝ) :
    ∃ d₀ : ℝ, ∀ {d : ℝ}, d₀ ≤ d → ∀ {X : Type} [Fintype X] [DecidableEq X]
      {Q : Finset X} {C : Finset (Finset X)},
      Q.Nonempty → (∀ e ∈ C, e ⊆ Q ∧ e.card = r + 1) →
      (∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) →
      linear C → triangleFree C →
      ∃ I ⊆ Q, (∀ e ∈ C, ¬ e ⊆ I) ∧ B * (Q.card : ℝ) / d < I.card := by
  have hm : 1 ≤ max B 1 := le_max_right _ _
  obtain ⟨d₀, h⟩ := independent_growth r hr (max B 1) hm
  refine ⟨max d₀ 1, ?_⟩
  intro d hd X _ _ Q C hQ hC hD hl ht
  obtain ⟨I,hIQ,hI,hlarge⟩ := h ((le_max_left d₀ 1).trans hd) hQ hC hD hl ht
  have hd' : 0 < d := zero_lt_one.trans_le ((le_max_right d₀ 1).trans hd)
  refine ⟨I,hIQ,hI,?_⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left B 1) (Nat.cast_nonneg _)) hd'.le).trans_lt hlarge

private lemma ncard_le_extremal {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {J : SimpleGraph W} (h : J.Free G) :
    G.edgeSet.ncard ≤ extremalNumber (Fintype.card V) J := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_extremalNumber h

set_option maxHeartbeats 2500000 in
/-- At the deletion exponent a strictly balanced graph with at least three edges has an
unbounded ratio of its extremal number to the corresponding power of the vertex count. -/
private lemma strict_extremal_lower {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (b : ℝ) (hb : 0 < b) (he : 3 ≤ J.edgeFinset.card)
    (hv : vertices J.edgeFinset = univ)
    (hscale : b * ((J.edgeFinset.card : ℝ) - 1) = (Fintype.card V : ℝ) - 2)
    (hstrict : ∀ G ⊂ J.edgeFinset, 2 ≤ G.card →
      b * ((G.card : ℝ) - 1) < ((vertices G).card : ℝ) - 2)
    (A : ℝ) (hA : 0 < A) :
    ∃ n : ℕ, 0 < n ∧ A * (n : ℝ) ^ (2 - b) < (extremalNumber n J : ℝ) := by
  classical
  let e := J.edgeFinset.card
  let r := e - 1
  let v := Fintype.card V
  have hre : r + 1 = e := by dsimp [r,e]; omega
  have hr : 2 ≤ r := by omega
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  have heR0 : (0 : ℝ) < e := by linarith
  let gap (T : Finset (Sym2 V)) := defect b T - (2 - b)
  let L := J.edgeFinset.powerset.filter (fun T => T ⊂ J.edgeFinset ∧ 2 ≤ T.card)
  let L' := insert (1 : ℝ) (L.image gap)
  obtain ⟨ε, hεL, hmin⟩ := Finset.exists_min_image L' id ⟨1, by simp [L']⟩
  have hε : 0 < ε := by
    rcases mem_insert.mp hεL with rfl | h
    · norm_num
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hT).2
    have hs := hstrict T hh.1 hh.2
    change 0 < defect b T - (2 - b)
    unfold defect
    linarith
  have hgap (T : Finset (Sym2 V)) (hT : T ⊂ J.edgeFinset) (hc : 2 ≤ T.card) :
      2 - b + ε ≤ defect b T := by
    have ht : T ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hT.le,hT,hc⟩
    have h := hmin (gap T) (mem_insert_of_mem (mem_image_of_mem gap ht))
    change ε ≤ defect b T - (2 - b) at h
    linarith
  have hJdef : defect b J.edgeFinset = 2 - b := by
    rw [defect, hv, card_univ]
    linarith
  let B := 128 * (e : ℝ) * A
  obtain ⟨d₀, hInd⟩ := large_independent r hr B
  -- The degree cutoff grows with the constant multiplier in the host density.
  let x := max 1 d₀
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx : 0 < x := by linarith
  let d := 16 * (e : ℝ) * x
  have hd : 0 < d := by positivity
  have hd₀ : d₀ ≤ d := by
    have h : 1 ≤ 16 * (e : ℝ) := by linarith
    exact (le_max_right 1 d₀).trans (le_mul_of_one_le_left hx.le h)
  let D := d^r
  have hD : 0 < D := by positivity
  have hDX : 16 * (e : ℝ) * x^r ≤ D := by
    dsimp [D,d]
    rw [mul_pow]
    have h : 1 ≤ 16 * (e : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h (by omega)) (by positivity)
  have hpBound : ∀ᶠ n : ℕ in Filter.atTop, x * (n : ℝ)^(-b) ≤ 1 := by
    have h := ((tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop).const_mul x
    have h' : Filter.Tendsto (fun n : ℕ => x * (n : ℝ)^(-b)) Filter.atTop (𝓝 0) := by
      simpa using h
    exact ((tendsto_order.1 h').2 1 zero_lt_one).mono (fun _ hn => hn.le)
  obtain ⟨n, hn, hp1, hBad⟩ := (show ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧
      x * (n : ℝ)^(-b) ≤ 1 ∧ _ from
    (Filter.eventually_ge_atTop (2 : ℕ)).and (hpBound.and
      (eventually_bad_cost x b ε hx hε (3*v) (3*e)))).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let p := x * (n : ℝ)^(-b)
  let M := x * (n : ℝ)^(2-b)
  have hM : 0 < M := by positivity
  let Q := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let C := (univ : Finset (V ↪ Fin n)).image (fun f => J.edgeFinset.map f.sym2Map)
  let Bad := Q.powerset.filter (fun T => 1 ≤ T.card ∧ (vertices T).card ≤ 3*v ∧
    T.card ≤ 3*e ∧ defect b T ≤ 2-b-ε)
  have hBad' (T) (hT : T ∈ Bad) :
      T ⊆ Q ∧ T.Nonempty := by
    exact ⟨mem_powerset.mp (mem_filter.mp hT).1,
      card_pos.mp (mem_filter.mp hT).2.1⟩
  have hBcost : ∑ T ∈ Bad, p^T.card ≤ M/16 :=
    hBad Bad (fun _ hT => (mem_filter.mp hT).2.2)
  have hC (T) (hT : T ∈ C) :
      T ⊆ Q ∧ T.card = e ∧ (vertices T).card = v ∧ defect b T = 2-b := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp hT
    refine ⟨?_, card_map _, ?_, (defect_map _ _ _).trans hJdef⟩
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      have hnd := SimpleGraph.not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.mp hu)
      have hd' : ¬ (f.sym2Map u).IsDiag := by
        simpa [Function.Embedding.sym2Map_apply, Sym2.isDiag_map f.injective] using hnd
      rw [mem_edgeFinset, edgeSet_top]
      exact hd'
    · rw [vertices_map, card_map, hv, card_univ]
  have hCsub (T U) (hT : T ∈ C) (hU : U ⊆ T) (hu : U.Nonempty) :
      2-b ≤ defect b U ∧ (U ⊂ T → 2 ≤ U.card → 2-b+ε ≤ defect b U) := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp hT
    obtain ⟨S, hSJ, hS⟩ := exists_preimage_edges f hU
    subst U
    rw [defect_map]
    have h1 : 1 ≤ S.card := by simpa using card_pos.mpr hu
    by_cases hfull : S = J.edgeFinset
    · subst S
      simp [hJdef]
    have hproper : S ⊂ J.edgeFinset := ssubset_of_subset_of_ne hSJ hfull
    by_cases h2 : 2 ≤ S.card
    · have h := hgap _ hproper h2
      exact ⟨(by linarith), fun _ _ => h⟩
    have hOne : S.card = 1 := by omega
    obtain ⟨a,rfl⟩ := card_eq_one.mp hOne
    rw [defect_singleton _ _ (not_isDiag_of_mem_edgeSet J
      (mem_edgeFinset.mp (hSJ (mem_singleton_self _))))]
    exact ⟨le_rfl, fun _ hc => by simp at hc⟩
  have hQ : (n : ℝ)^2 ≤ 4 * (Q.card : ℝ) := by
    dsimp [Q]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ (n : ℝ)-2 by linarith)]
  have hMscale : (n : ℝ)^2 * p = M := by
    dsimp [p,M]
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_two]
    ring
  have hMp : M/4 ≤ (Q.card : ℝ)*p := by
    have h := mul_le_mul_of_nonneg_right hQ (show 0 ≤ p by positivity)
    rw [hMscale, mul_assoc] at h
    linarith
  have hCard : (C.card : ℝ) ≤ (n : ℝ)^v := by
    have h := card_image_le (f := fun f : V ↪ Fin n => J.edgeFinset.map f.sym2Map)
      (s := (univ : Finset (V ↪ Fin n)))
    have hh := Fintype.card_le_of_injective (fun f : V ↪ Fin n => (f : V → Fin n))
      (fun a c hac => Function.Embedding.ext (congrFun hac))
    rw [Fintype.card_fun, Fintype.card_fin] at hh
    exact_mod_cast h.trans (by simpa [v] using hh)
  have hscale' : (v : ℝ) - b * e = 2 - b := by
    change b * ((e : ℝ) - 1) = (v : ℝ) - 2 at hscale
    linarith
  have hcopies : (n : ℝ)^v * p^e = x^r * M := by
    dsimp [p,M]
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast]
    calc
      _ = x^e * (n : ℝ)^((v : ℝ) + (-b) * e) := by rw [Real.rpow_add hn0]; ring
      _ = _ := by
        rw [show (v : ℝ) + (-b) * (e : ℝ) = 2-b by linarith]
        rw [← hre, pow_succ]
        ring
  have hCcost : (e : ℝ)/D * ((C.card : ℝ)*p^e) ≤ M/16 := by
    have hE := mul_le_mul_of_nonneg_right hCard (show 0 ≤ p^e by positivity)
    rw [hcopies] at hE
    calc
      _ ≤ (e : ℝ)/D * (x^r*M) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ((e : ℝ)*x^r/D)*M := by ring
      _ ≤ (1/16)*M := by
        apply mul_le_mul_of_nonneg_right _ hM.le
        rw [div_le_iff₀ hD]
        linarith only [hDX]
      _ = _ := by ring
  obtain ⟨S, hSQ, hSc, hNoBad, hdeg⟩ := sample_delete
    (fun T hT => ⟨(hC T hT).1,(hC T hT).2.1⟩) hBad'
    (show 0 ≤ p by positivity) hp1 hD (by linarith only [hCcost,hBcost,hMp])
  let C' := C.filter (· ⊆ S)
  have hCs (T) (hT : T ∈ C') : T ⊆ S ∧ T.card = r+1 :=
    ⟨(mem_filter.mp hT).2, ((hC T (mem_filter.mp hT).1).2.1).trans hre.symm⟩
  have hNo (T : Finset (Sym2 (Fin n))) (hTS : T ⊆ S) (hTcard : 1 ≤ T.card)
      (hTcard' : T.card ≤ 3*e) (hTv : (vertices T).card ≤ 3*v) :
      2-b-ε < defect b T := by
    by_contra! h
    exact hNoBad T (mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hSQ),
      hTcard,hTv,hTcard',h⟩) hTS
  have hlin : linear C' := by
    intro F hF G hG hneq
    obtain ⟨hFC,hFS⟩ := mem_filter.mp hF
    obtain ⟨hGC,hGS⟩ := mem_filter.mp hG
    obtain ⟨_,hFe,hFv,hFd⟩ := hC F hFC
    obtain ⟨_,hGe,hGv,hGd⟩ := hC G hGC
    by_contra! h
    have hss : F∩G ⊂ F := by
      refine ssubset_of_subset_of_ne inter_subset_left ?_
      intro heq
      have hf : F ⊆ G := heq ▸ inter_subset_right
      exact hneq (eq_of_subset_of_card_le hf (by omega))
    have hh := (hCsub F (F∩G) hFC inter_subset_left (card_pos.mp (by omega))).2 hss (by omega)
    have hu := defect_union b F G
    have he' : (F ∪ G).card ≤ F.card + G.card := card_union_le _ _
    have hv' : (vertices (F ∪ G)).card ≤ (vertices F).card + (vertices G).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hn' := hNo (F∪G) (union_subset hFS hGS)
      ((show 1 ≤ F.card by omega).trans (card_le_card subset_union_left))
      (by omega) (by omega)
    linarith only [hh,hu,hn',hFd,hGd]
  have htri : triangleFree C' := by
    intro F hF G hG T hT hFG hGT hTF a ha c hc z hz hac hcz hza
    obtain ⟨hFC,hFS⟩ := mem_filter.mp hF
    obtain ⟨hGC,hGS⟩ := mem_filter.mp hG
    obtain ⟨hTC,hTS⟩ := mem_filter.mp hT
    obtain ⟨_,hFe,hFv,hFd⟩ := hC F hFC
    obtain ⟨_,hGe,hGv,hGd⟩ := hC G hGC
    obtain ⟨_,hTe,hTv,hTd⟩ := hC T hTC
    have hI : ((F ∪ G) ∩ T).card = 2 := by
      have hlo : 1 < ((F∪G)∩T).card := one_lt_card.mpr
        ⟨c,mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hc).1,(mem_inter.mp hc).2⟩,
          z,mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hz).2,(mem_inter.mp hz).1⟩,hcz⟩
      have hhi : ((F∪G)∩T).card ≤ (F∩T).card + (G∩T).card := by
        rw [union_inter_distrib_right]; exact card_union_le _ _
      have h₁ := hlin F hF T hT hTF.symm
      have h₂ := hlin G hG T hT hGT
      omega
    have hss : (F∪G)∩T ⊂ T :=
      ssubset_of_subset_of_ne inter_subset_right (fun h => by rw [h] at hI; omega)
    have hup := (hCsub F (F∩G) hFC inter_subset_left ⟨a,ha⟩).1
    have hl := (hCsub T ((F∪G)∩T) hTC inter_subset_right
      (card_pos.mp (by omega))).2 hss hI.ge
    have hu := defect_union b F G
    have hu' := defect_union b (F∪G) T
    have he' : (F∪G∪T).card ≤ (F∪G).card + T.card := card_union_le _ _
    have he'' : (F∪G).card ≤ F.card + G.card := card_union_le _ _
    have hv' : (vertices (F∪G∪T)).card ≤ (vertices (F∪G)).card + (vertices T).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hv'' : (vertices (F∪G)).card ≤ (vertices F).card + (vertices G).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hn' := hNo (F∪G∪T) (union_subset (union_subset hFS hGS) hTS)
      ((show 1 ≤ T.card by omega).trans (card_le_card subset_union_right))
      (by omega) (by omega)
    linarith only [hup,hl,hu,hu',hn',hFd,hGd,hTd]
  have hSlarge : M/8 ≤ (S.card : ℝ) := by linarith only [hSc,hMp]
  have hSn : S.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < S.card := by linarith only [hSlarge,hM]
    exact_mod_cast this)
  obtain ⟨I,hIS,hfree,hI⟩ := hInd hd₀ hSn hCs hdeg hlin htri
  let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin n)))
  have heq : G.edgeFinset = I := by
    ext a
    rw [mem_edgeFinset, edgeSet_fromEdgeSet]
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    have hQ' := hSQ (hIS h)
    rw [mem_edgeFinset, edgeSet_top] at hQ'
    exact hQ'
  have hfree' : J.Free G := by
    rintro ⟨f⟩
    let u : V ↪ Fin n := ⟨f,f.injective⟩
    have hm : J.edgeFinset.map u.sym2Map ∈ C := mem_image.mpr ⟨u,mem_univ _,rfl⟩
    have hs : J.edgeFinset.map u.sym2Map ⊆ I := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      induction e using Sym2.ind with
      | h a c =>
        change s(f a, f c) ∈ I
        rw [← heq, mem_edgeFinset, mem_edgeSet]
        exact f.toHom.map_adj (mem_edgeFinset.mp he)
    exact hfree _ (mem_filter.mpr ⟨hm,hs.trans hIS⟩) hs
  have hEx := ncard_le_extremal hfree'
  rw [Fintype.card_fin] at hEx
  refine ⟨n, by omega, ?_⟩
  have hAlow : A*(n : ℝ)^(2-b) ≤ B*(S.card : ℝ)/d := by
    rw [le_div_iff₀ hd]
    have h := mul_le_mul_of_nonneg_left hSlarge (show 0 ≤ B by positivity)
    dsimp [B,d,M] at h ⊢
    linarith only [h]
  have hIEx : I.card ≤ extremalNumber n J := by
    have hc : G.edgeSet.ncard = I.card := by
      rw [← Set.ncard_coe_finset,← heq,coe_edgeFinset]
    exact hc.ge.trans hEx
  exact hAlow.trans_lt (hI.trans_le (by exact_mod_cast hIEx))

set_option maxHeartbeats 1500000 in
private lemma density_conclusion :
    OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.H2 := by
  classical
  intro k H hH α A hA hex E hE he
  obtain ⟨F, hFH, hf, hb, -, hmin, hstrict⟩ := choose_balanced H hH
  set b := ratio F with hb_def
  have hb_mul : b * ((F.card : ℝ) - 1) = ((vertices F).card : ℝ) - 2 := by
    have : (3 : ℝ) ≤ F.card := by exact_mod_cast hf
    exact (div_mul_cancel₀ _ (by linarith))
  suffices hh : 2 - α < b by
    have hw : (2 : ℝ) ≤ E.card := by exact_mod_cast he
    rw [show ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) = ((vertices E).card : ℝ) by
      congr 1
      have hset : {v : Fin k | ∃ e ∈ E, v ∈ e} = (vertices E : Set (Fin k)) := by
        ext v
        exact mem_vertices.symm
      rw [hset, Set.ncard_coe_finset]]
    exact (lt_div_iff₀ (by linarith : 0 < (E.card : ℝ) - 1)).mp (hh.trans_le (hmin _ hE he))
  by_contra! hc
  obtain ⟨J, hJH, hJF⟩ := subgraph_on_vertices H F hFH
  let f : vertices F ↪ Fin k := Function.Embedding.subtype _
  change J.edgeFinset.map f.sym2Map = F at hJF
  have hjcard : J.edgeFinset.card = F.card :=
    (Finset.card_map f.sym2Map).symm.trans (congrArg Finset.card hJF)
  have hjvert : vertices J.edgeFinset = univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have h := vertices_map J.edgeFinset f
    rw [hJF] at h
    rw [Finset.card_univ, Fintype.card_coe]
    exact ((congrArg Finset.card h).trans (Finset.card_map f)).le
  have hjscale : b * ((J.edgeFinset.card : ℝ) - 1) = (Fintype.card (vertices F) : ℝ) - 2 := by
    simpa [hjcard] using hb_mul
  have hjstrict (G : Finset (Sym2 (vertices F))) (hG : G ⊂ J.edgeFinset) (hg : 2 ≤ G.card) :
      b * ((G.card : ℝ) - 1) < ((vertices G).card : ℝ) - 2 := by
    have hsub : G.map f.sym2Map ⊂ F := by
      exact (show (G.map f.sym2Map ⊂ J.edgeFinset.map f.sym2Map) from
        Finset.map_ssubset_map.mpr hG).trans_le hJF.le
    have h := hstrict _ hsub (by simpa using hg)
    simp only [ratio, Finset.card_map, vertices_map] at h
    have : (2 : ℝ) ≤ G.card := by exact_mod_cast hg
    exact (lt_div_iff₀ (by linarith)).mp h
  obtain ⟨n, hn, hnJ⟩ := strict_extremal_lower J b hb (hjcard ▸ hf) hjvert hjscale
    hjstrict A hA
  have hJle : (extremalNumber n J : ℝ) ≤ extremalNumber n H := by
    exact_mod_cast hJH.extremalNumber_le (n := n)
  have hpow : (n : ℝ) ^ α ≤ (n : ℝ) ^ (2 - b) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (not_lt_of_ge ((hJle.trans (hex n)).trans
    (mul_le_mul_of_nonneg_left hpow hA.le))) hnJ

end Erdos59Density

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.H2 := by
  exact Erdos59Density.density_conclusion
