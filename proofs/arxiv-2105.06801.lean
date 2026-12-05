import OMAStatements.S_arxiv_2105_06801

/-!
Proof of the Bencs-Csikvári conjecture on the number of spanning forests of
`d`-regular graphs (`d ≥ 3`).
-/

namespace OMA.Proof_2105_06801

open SimpleGraph Finset

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgesIn (H : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact H.edgeSet.toFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

noncomputable def graphOf (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

noncomputable def forestsIn (H : SimpleGraph V) (S : Finset V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (edgesIn H S).powerset.filter (fun E => (graphOf E).IsAcyclic)

noncomputable def degIn (H : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical
  exact (S.filter (H.Adj v)).card

noncomputable def comps (E : Finset (Sym2 V)) (S : Finset V) :
    Finset (graphOf E).ConnectedComponent := by
  classical
  exact S.image (graphOf E).connectedComponentMk

noncomputable def compVerts (E : Finset (Sym2 V)) (S : Finset V)
    (C : (graphOf E).ConnectedComponent) : Finset V := by
  classical
  exact S.filter (fun v => (graphOf E).connectedComponentMk v = C)

noncomputable def P (H : SimpleGraph V) (S : Finset V) (x : ℝ) : ℝ :=
  ∑ E ∈ forestsIn H S,
    ∏ C ∈ comps E S, (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))

lemma mem_edgesIn {H : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesIn H S ↔ e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  classical
  simp [edgesIn]

omit [Fintype V] [DecidableEq V] in
lemma graphOf_adj_of_subset {H : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, e ∈ H.edgeSet) {u v : V} :
    (graphOf E).Adj u v ↔ s(u, v) ∈ E := by
  rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro hmem
  exact H.ne_of_adj (by simpa using hE s(u, v) hmem)

lemma mem_forestsIn {H : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)} :
    E ∈ forestsIn H S ↔ E ⊆ edgesIn H S ∧ (graphOf E).IsAcyclic := by
  classical
  simp [forestsIn]

lemma empty_mem_forestsIn (H : SimpleGraph V) (S : Finset V) : ∅ ∈ forestsIn H S := by
  rw [mem_forestsIn]
  refine ⟨Finset.empty_subset _, ?_⟩
  intro v c hc
  rcases c with ⟨⟩ | ⟨h, _⟩
  · exact hc.ne_nil rfl
  · simp [graphOf] at h

omit [Fintype V] [DecidableEq V] in
lemma compVerts_disjoint {E : Finset (Sym2 V)} {S : Finset V}
    {C₁ C₂ : (graphOf E).ConnectedComponent} (h : C₁ ≠ C₂) :
    Disjoint (compVerts E S C₁) (compVerts E S C₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [compVerts, Finset.mem_filter] at hv₁ hv₂
  exact h (hv₁.2.symm.trans hv₂.2)

omit [Fintype V] in
lemma sum_compVerts {E : Finset (Sym2 V)} {S : Finset V} (f : V → ℝ) :
    ∑ C ∈ comps E S, ∑ v ∈ compVerts E S C, f v = ∑ v ∈ S, f v := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext v
    simp only [comps, compVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hvS, _⟩; exact hvS
    · intro hv; exact ⟨_, ⟨v, hv, rfl⟩, hv, rfl⟩
  · intro C₁ _ C₂ _ hne
    exact compVerts_disjoint hne

omit [Fintype V] in
lemma sum_compVerts_nat {E : Finset (Sym2 V)} {S : Finset V} (f : V → ℕ) :
    ∑ C ∈ comps E S, ∑ v ∈ compVerts E S C, f v = ∑ v ∈ S, f v := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext v
    simp only [comps, compVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hvS, _⟩; exact hvS
    · intro hv; exact ⟨_, ⟨v, hv, rfl⟩, hv, rfl⟩
  · intro C₁ _ C₂ _ hne
    exact compVerts_disjoint hne

omit [DecidableEq V] in
lemma degIn_le_degree (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (v : V) :
    degIn H S v ≤ H.degree v := by
  classical
  rw [degIn, ← H.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.2

omit [DecidableEq V] in
lemma degIn_univ (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    degIn H Finset.univ v = H.degree v := by
  classical
  rw [degIn, ← H.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

lemma F_eq_card_forestsIn {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_arxiv_2105_06801.F G = (forestsIn G Finset.univ).card := by
  classical
  unfold OMA.S_arxiv_2105_06801.F
  have hset : {s : Set (Sym2 (Fin n)) | s ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet s).IsAcyclic} =
      ((forestsIn G Finset.univ).image (fun E : Finset (Sym2 (Fin n)) => (E : Set (Sym2 (Fin n)))) :
        Set (Set (Sym2 (Fin n)))) := by
    ext s
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_forestsIn,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs, hacyc⟩
      have hsfin : s.Finite := Set.Finite.subset (G.edgeSet.toFinset.finite_toSet) (by simpa using hs)
      refine ⟨hsfin.toFinset, ⟨?_, ?_⟩, hsfin.coe_toFinset⟩
      · intro e he
        rw [mem_edgesIn]
        refine ⟨hs (hsfin.mem_toFinset.mp he), fun v _ => Finset.mem_univ v⟩
      · simpa [graphOf, hsfin.coe_toFinset] using hacyc
    · rintro ⟨E, ⟨hE, hacyc⟩, rfl⟩
      refine ⟨fun e he => (mem_edgesIn.mp (hE he)).1, hacyc⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective]

lemma P_eq_F_of_regular {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) :
    P G Finset.univ ((d : ℝ) + 1) = (OMA.S_arxiv_2105_06801.F G : ℝ) := by
  rw [F_eq_card_forestsIn, P]
  have hprod : ∀ E ∈ forestsIn G Finset.univ,
      ∏ C ∈ comps E Finset.univ,
        (1 + ∑ v ∈ compVerts E Finset.univ C, ((d : ℝ) + 1 - 1 - (degIn G Finset.univ v : ℝ))) = 1 := by
    intro E _
    apply Finset.prod_eq_one
    intro C _
    have hsum : ∑ v ∈ compVerts E Finset.univ C,
        ((d : ℝ) + 1 - 1 - (degIn G Finset.univ v : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [degIn_univ, hreg v]
      ring
    rw [hsum, add_zero]
  rw [Finset.sum_congr rfl hprod]
  simp

lemma P_ge_one {H : SimpleGraph V} {S : Finset V} {d : ℕ} {x : ℝ}
    (hdeg : ∀ v ∈ S, degIn H S v ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    1 ≤ P H S x := by
  have hterm : ∀ E ∈ forestsIn H S,
      1 ≤ ∏ C ∈ comps E S, (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) := by
    intro E _
    apply Finset.one_le_prod
    intro C _
    have hnn : 0 ≤ ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)) := by
      apply Finset.sum_nonneg
      intro v hv
      simp only [compVerts, Finset.mem_filter] at hv
      have hd : (degIn H S v : ℝ) ≤ d := by exact_mod_cast hdeg v hv.1
      linarith
    linarith
  have h1 : (1 : ℝ) ≤ ∏ C ∈ comps (∅ : Finset (Sym2 V)) S,
      (1 + ∑ v ∈ compVerts ∅ S C, (x - 1 - (degIn H S v : ℝ))) :=
    hterm ∅ (empty_mem_forestsIn H S)
  have hle := Finset.single_le_sum (fun E hE => le_trans zero_le_one (hterm E hE))
    (empty_mem_forestsIn H S)
  exact le_trans h1 hle

lemma P_pos {H : SimpleGraph V} {S : Finset V} {d : ℕ} {x : ℝ}
    (hdeg : ∀ v ∈ S, degIn H S v ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    0 < P H S x :=
  lt_of_lt_of_le zero_lt_one (P_ge_one hdeg hx)

lemma P_isolated {H : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S)
    (hiso : ∀ w ∈ S, ¬ H.Adj u w) (x : ℝ) :
    P H S x = x * P H (S.erase u) x := by
  classical
  have hedges : edgesIn H S = edgesIn H (S.erase u) := by
    ext e
    simp only [mem_edgesIn]
    constructor
    · rintro ⟨he, hmem⟩
      refine ⟨he, fun v hv => Finset.mem_erase.mpr ⟨?_, hmem v hv⟩⟩
      intro hvu
      subst hvu
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hiso b (hmem b (by simp)) (by simpa using he)
      · exact hiso a (hmem a (by simp)) (by simpa [Sym2.eq_swap] using he)
    · rintro ⟨he, hmem⟩
      exact ⟨he, fun v hv => Finset.mem_of_mem_erase (hmem v hv)⟩
  have hfor : forestsIn H S = forestsIn H (S.erase u) := by
    ext E
    simp [mem_forestsIn, hedges]
  have hdeg_u : degIn H S u = 0 := by
    rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    exact hiso w hw
  have hdeg_other : ∀ v ∈ S.erase u, degIn H S v = degIn H (S.erase u) v := by
    intro v hv
    simp only [degIn]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hwS, hadj⟩
      refine ⟨⟨?_, hwS⟩, hadj⟩
      intro hwu
      subst hwu
      exact hiso v (Finset.mem_of_mem_erase hv) hadj.symm
    · rintro ⟨⟨_, hwS⟩, hadj⟩
      exact ⟨hwS, hadj⟩
  rw [P, hfor, P, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  have hEsub : E ⊆ edgesIn H (S.erase u) := (mem_forestsIn.mp hE).1
  have hisoE : ∀ w, ¬ (graphOf E).Adj u w := by
    intro w hadj
    rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj
    have hmem := (mem_edgesIn.mp (hEsub hadj.1)).2 u (by simp)
    exact (Finset.mem_erase.mp hmem).1 rfl
  let Cu : (graphOf E).ConnectedComponent := (graphOf E).connectedComponentMk u
  have hcomps : comps E S = insert Cu (comps E (S.erase u)) := by
    rw [comps, comps, ← Finset.insert_erase hu, Finset.image_insert]
    simp [Cu]
  have hCu_not_mem : Cu ∉ comps E (S.erase u) := by
    simp only [comps, Finset.mem_image, Finset.mem_erase]
    rintro ⟨v, ⟨hne, _⟩, hv⟩
    have hreach : (graphOf E).Reachable u v :=
      (SimpleGraph.ConnectedComponent.eq.mp hv).symm
    rcases hreach with ⟨w⟩
    rcases w with ⟨⟩ | ⟨hadj, _⟩
    · exact hne rfl
    · exact hisoE _ hadj
  have hcompVerts_u : compVerts E S Cu = {u} := by
    ext v
    simp only [compVerts, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hv⟩
      have hreach : (graphOf E).Reachable u v :=
        (SimpleGraph.ConnectedComponent.eq.mp hv).symm
      rcases hreach with ⟨w⟩
      rcases w with ⟨⟩ | ⟨hadj, _⟩
      · rfl
      · exact False.elim (hisoE _ hadj)
    · rintro rfl
      exact ⟨hu, rfl⟩
  have hcompVerts_other : ∀ C ∈ comps E (S.erase u),
      compVerts E S C = compVerts E (S.erase u) C := by
    intro C hC
    ext v
    simp only [compVerts, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hvS, hvC⟩
      refine ⟨⟨?_, hvS⟩, hvC⟩
      intro hvu
      rcases hvu with rfl
      rw [← hvC] at hC
      exact hCu_not_mem hC
    · rintro ⟨⟨_, hvS⟩, hvC⟩
      exact ⟨hvS, hvC⟩
  rw [hcomps, Finset.prod_insert hCu_not_mem, hcompVerts_u, Finset.sum_singleton, hdeg_u]
  have hhead : (1 : ℝ) + (x - 1 - ((0 : ℕ) : ℝ)) = x := by simp
  rw [hhead]
  congr 1
  apply Finset.prod_congr rfl
  intro C hC
  rw [hcompVerts_other C hC]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun v hv => ?_)
  have hv' : v ∈ S.erase u := (Finset.mem_filter.mp hv).1
  rw [hdeg_other v hv']

lemma P_tendsto_div_pow {n d : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) :
    Filter.Tendsto (fun x : ℝ => P G Finset.univ x / x ^ n) Filter.atTop (nhds 1) := by
  classical
  have heq : ∀ x : ℝ, P G Finset.univ x / x ^ n =
      ∑ E ∈ forestsIn G Finset.univ,
        (∏ C ∈ comps E Finset.univ,
          (1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ)))) / x ^ n := by
    intro x
    rw [P, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro E _
    congr 1
    apply Finset.prod_congr rfl
    intro C _
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [degIn_univ, hreg v]
  simp_rw [heq]
  have hsplit : (1 : ℝ) = ∑ E ∈ forestsIn G Finset.univ, if E = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_eq', if_pos (empty_mem_forestsIn G Finset.univ)]
  conv_rhs => rw [hsplit]
  apply tendsto_finsetSum
  intro E hE
  by_cases hE0 : E = ∅
  · subst hE0
    rw [if_pos rfl]
    have hcomp0 : ∀ x : ℝ, ∏ C ∈ comps (∅ : Finset (Sym2 (Fin n))) Finset.univ,
        (1 + ∑ _v ∈ compVerts ∅ Finset.univ C, (x - 1 - (d : ℝ))) = (x - (d : ℝ)) ^ n := by
      intro x
      have hinj : Function.Injective (graphOf (∅ : Finset (Sym2 (Fin n)))).connectedComponentMk := by
        intro u v huv
        have hreach : (graphOf (∅ : Finset (Sym2 (Fin n)))).Reachable u v :=
          SimpleGraph.ConnectedComponent.eq.mp huv
        rcases hreach with ⟨w⟩
        rcases w with ⟨⟩ | ⟨hadj, _⟩
        · rfl
        · simp [graphOf] at hadj
      have hprod : ∏ C ∈ comps (∅ : Finset (Sym2 (Fin n))) Finset.univ,
          (1 + ∑ _v ∈ compVerts ∅ Finset.univ C, (x - 1 - (d : ℝ))) =
          ∏ u : Fin n, (1 + ∑ _v ∈ compVerts ∅ Finset.univ
            ((graphOf (∅ : Finset (Sym2 (Fin n)))).connectedComponentMk u), (x - 1 - (d : ℝ))) := by
        rw [comps, Finset.prod_image (fun a _ b _ h => hinj h)]
      rw [hprod]
      have hterm : ∀ u : Fin n,
          (1 + ∑ _v ∈ compVerts ∅ Finset.univ
            ((graphOf (∅ : Finset (Sym2 (Fin n)))).connectedComponentMk u), (x - 1 - (d : ℝ))) =
            x - (d : ℝ) := by
        intro u
        have hcv : compVerts ∅ Finset.univ
            ((graphOf (∅ : Finset (Sym2 (Fin n)))).connectedComponentMk u) = {u} := by
          ext v
          simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
        rw [hcv, Finset.sum_singleton]
        ring
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv : ∀ᶠ x : ℝ in Filter.atTop,
        (∏ C ∈ comps (∅ : Finset (Sym2 (Fin n))) Finset.univ,
          (1 + ∑ _v ∈ compVerts ∅ Finset.univ C, (x - 1 - (d : ℝ)))) / x ^ n =
        (1 - (d : ℝ) / x) ^ n := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hcomp0 x, ← div_pow, sub_div, div_self hx.ne']
    rw [Filter.tendsto_congr' hdiv]
    have h1 : Filter.Tendsto (fun x : ℝ => 1 - (d : ℝ) / x) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    simpa only [sub_zero, one_pow] using h1.pow n
  · rw [if_neg hE0]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
    have hEsub : ∀ e' ∈ E, e' ∈ G.edgeSet := fun e' he' => (mem_edgesIn.mp ((mem_forestsIn.mp hE).1 he')).1
    induction e using Sym2.ind with | _ u v =>
    have hadj : (graphOf E).Adj u v := (graphOf_adj_of_subset hEsub).mpr he
    have huv_ne : u ≠ v := (graphOf E).ne_of_adj hadj
    have hmk : (graphOf E).connectedComponentMk u = (graphOf E).connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    have himg : comps E Finset.univ =
        (Finset.univ.erase u).image (graphOf E).connectedComponentMk := by
      rw [comps]
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨w, _, rfl⟩
        by_cases hwu : w = u
        · exact ⟨v, ⟨huv_ne.symm, trivial⟩, hwu ▸ hmk.symm⟩
        · exact ⟨w, ⟨hwu, trivial⟩, rfl⟩
      · rintro ⟨w, _, rfl⟩
        exact ⟨w, trivial, rfl⟩
    have hcard_le : (comps E Finset.univ).card ≤ n - 1 := by
      rw [himg]
      calc ((Finset.univ.erase u).image (graphOf E).connectedComponentMk).card
          ≤ (Finset.univ.erase u).card := Finset.card_image_le
        _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ u)]
    let K : ℝ := ((n : ℝ) * (2 + (d : ℝ) + 1)) ^ (comps E Finset.univ).card
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        ‖(∏ C ∈ comps E Finset.univ,
          (1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ)))) / x ^ n‖ ≤ K / x := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hfac : ∀ C ∈ comps E Finset.univ,
          ‖1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ))‖ ≤
            ((n : ℝ) * (2 + (d : ℝ) + 1)) * x := by
        intro C _
        have hcv_card : ((compVerts E Finset.univ C).card : ℝ) ≤ n := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        rw [Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs]
        have hxd : |x - 1 - (d : ℝ)| ≤ x + 1 + (d : ℝ) := by
          have h1 : x - 1 - (d : ℝ) = x + (-1 - (d : ℝ)) := by ring
          rw [h1]
          calc |x + (-1 - (d : ℝ))| ≤ |x| + |-1 - (d : ℝ)| := abs_add_le _ _
            _ = x + (1 + (d : ℝ)) := by
                rw [abs_of_pos hx0]
                have hneg : -1 - (d : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
                rw [abs_of_nonpos hneg]; ring
            _ = x + 1 + (d : ℝ) := by ring
        have htri : |1 + ((compVerts E Finset.univ C).card : ℝ) * (x - 1 - (d : ℝ))| ≤
            1 + ((compVerts E Finset.univ C).card : ℝ) * (x + 1 + (d : ℝ)) := by
          calc |1 + ((compVerts E Finset.univ C).card : ℝ) * (x - 1 - (d : ℝ))|
              ≤ |1| + |((compVerts E Finset.univ C).card : ℝ) * (x - 1 - (d : ℝ))| := abs_add_le _ _
            _ = 1 + ((compVerts E Finset.univ C).card : ℝ) * |x - 1 - (d : ℝ)| := by
                rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ 1 + ((compVerts E Finset.univ C).card : ℝ) * (x + 1 + (d : ℝ)) :=
                add_le_add_right (mul_le_mul_of_nonneg_left hxd (Nat.cast_nonneg _)) 1
        have hxd_pos : 0 ≤ x + 1 + (d : ℝ) := by positivity
        calc |1 + ((compVerts E Finset.univ C).card : ℝ) * (x - 1 - (d : ℝ))|
            ≤ 1 + (n : ℝ) * (x + 1 + (d : ℝ)) :=
              le_trans htri (add_le_add_right (mul_le_mul_of_nonneg_right hcv_card hxd_pos) 1)
          _ ≤ (n : ℝ) * x + (n : ℝ) * (x + (1 + (d : ℝ)) * x) := by
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
              have h1nx : (1 : ℝ) ≤ n * x := by nlinarith
              have hdx : (n : ℝ) * (1 + (d : ℝ)) ≤ (n : ℝ) * (1 + (d : ℝ)) * x :=
                le_mul_of_one_le_right (by positivity) hx
              linarith
          _ = ((n : ℝ) * (2 + (d : ℝ) + 1)) * x := by ring
      rw [norm_div, norm_prod, norm_pow, Real.norm_of_nonneg hx0.le]
      have hprod_le : ∏ C ∈ comps E Finset.univ,
          ‖1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ))‖ ≤
          (((n : ℝ) * (2 + (d : ℝ) + 1)) * x) ^ (comps E Finset.univ).card := by
        calc ∏ C ∈ comps E Finset.univ,
              ‖1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ))‖
            ≤ ∏ _C ∈ comps E Finset.univ, (((n : ℝ) * (2 + (d : ℝ) + 1)) * x) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
          _ = (((n : ℝ) * (2 + (d : ℝ) + 1)) * x) ^ (comps E Finset.univ).card := by
              rw [Finset.prod_const]
      rw [mul_pow] at hprod_le
      calc (∏ C ∈ comps E Finset.univ,
              ‖1 + ∑ _v ∈ compVerts E Finset.univ C, (x - 1 - (d : ℝ))‖) / x ^ n
          ≤ (K * x ^ (comps E Finset.univ).card) / x ^ n := by gcongr
        _ ≤ (K * x ^ (n - 1)) / x ^ n := by
              have hp : x ^ (comps E Finset.univ).card ≤ x ^ (n - 1) :=
                pow_le_pow_right₀ hx hcard_le
              gcongr
        _ = K / x := by
              have hpow : x ^ n = x ^ (n - 1) * x := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
              rw [hpow]
              field_simp [hx0.ne']
    have hlim : Filter.Tendsto (fun x : ℝ => K / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    exact squeeze_zero_norm' hbound hlim

end Basic

section PathsAndAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsSimplePathIn (H : SimpleGraph V) (S : Finset V) (l : List V) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ S) ∧ l.IsChain H.Adj

omit [DecidableEq V] in
lemma isSimplePathIn_finite (H : SimpleGraph V) (S : Finset V) :
    Set.Finite {l : List V | IsSimplePathIn H S l} := by
  let f : List V → Fin (Fintype.card V + 1) × (Fin (Fintype.card V) → Option V) := fun l =>
    (⟨min l.length (Fintype.card V), Nat.lt_succ_of_le (min_le_right _ _)⟩, fun i => l[i.1]?)
  have hf : Set.InjOn f {l : List V | IsSimplePathIn H S l} := by
    intro l₁ hl₁ l₂ hl₂ heq
    have hlen₁ : l₁.length ≤ Fintype.card V := hl₁.2.1.length_le_card
    have hlen₂ : l₂.length ≤ Fintype.card V := hl₂.2.1.length_le_card
    have hlen : l₁.length = l₂.length := by
      have hfst := congrArg (fun p => (p.1 : ℕ)) heq
      simpa [f, Nat.min_eq_left hlen₁, Nat.min_eq_left hlen₂] using hfst
    have hsnd := congrArg Prod.snd heq
    apply List.ext_getElem?
    intro i
    by_cases hi : i < Fintype.card V
    · exact congrFun hsnd ⟨i, hi⟩
    · have hi₁ : l₁.length ≤ i := le_trans hlen₁ (le_of_not_gt hi)
      have hi₂ : l₂.length ≤ i := le_trans hlen₂ (le_of_not_gt hi)
      rw [List.getElem?_eq_none hi₁, List.getElem?_eq_none hi₂]
  exact Set.Finite.of_finite_image (Set.toFinite _) hf

noncomputable def simplePathsFrom (H : SimpleGraph V) (S : Finset V) (u : V) :
    Finset (List V) := by
  classical
  exact ((isSimplePathIn_finite H S).toFinset).filter (fun l => l.head? = some u)

noncomputable def simplePathsBetween (H : SimpleGraph V) (S : Finset V) (a b : V) :
    Finset (List V) := by
  classical
  exact ((isSimplePathIn_finite H S).toFinset).filter
    (fun l => l.head? = some a ∧ l.getLast? = some b)

lemma mem_simplePathsFrom {H : SimpleGraph V} {S : Finset V} {u : V} {l : List V} :
    l ∈ simplePathsFrom H S u ↔ IsSimplePathIn H S l ∧ l.head? = some u := by
  classical
  simp [simplePathsFrom]

lemma mem_simplePathsBetween {H : SimpleGraph V} {S : Finset V} {a b : V} {l : List V} :
    l ∈ simplePathsBetween H S a b ↔
      IsSimplePathIn H S l ∧ l.head? = some a ∧ l.getLast? = some b := by
  classical
  simp [simplePathsBetween]

def pathEdges : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: t => insert s(a, b) (pathEdges (b :: t))

omit [Fintype V] in
lemma mem_pathEdges_endpoints {p : List V} {e : Sym2 V} (he : e ∈ pathEdges p) :
    ∀ v ∈ e, v ∈ p := by
  induction p with
  | nil => simp [pathEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at he
    | cons b t' =>
      simp only [pathEdges, Finset.mem_insert] at he
      rcases he with rfl | he'
      · intro v hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> simp
      · intro v hv
        exact List.mem_cons_of_mem a (ih he' v hv)

lemma pathEdges_subset_edgesIn {H : SimpleGraph V} {S : Finset V} {p : List V}
    (hp : IsSimplePathIn H S p) :
    pathEdges p ⊆ edgesIn H S := by
  induction p with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b t' =>
      rcases hp with ⟨_, hnd, hS, hchain⟩
      rw [List.isChain_cons_cons] at hchain
      intro e he
      simp only [pathEdges, Finset.mem_insert] at he
      rcases he with rfl | he'
      · rw [mem_edgesIn]
        refine ⟨hchain.1, fun v hv => ?_⟩
        simp only [Sym2.mem_iff] at hv
        rcases hv with hva | hvb
        · rw [hva]; exact hS a (by simp)
        · rw [hvb]; exact hS b (by simp)
      · exact ih ⟨List.cons_ne_nil b t', (List.nodup_cons.mp hnd).2,
          fun v hv => hS v (List.mem_cons_of_mem a hv), hchain.2⟩ he'

omit [Fintype V] in
lemma pathEdges_reachable {p : List V} {u v : V} (hu : u ∈ p) (hv : v ∈ p) :
    (graphOf (pathEdges p)).Reachable u v := by
  have hhead : ∀ (l : List V) w, w ∈ l →
      ∃ a, l.head? = some a ∧ (graphOf (pathEdges l)).Reachable a w := by
    intro l
    induction l with
    | nil => intro w hw; simp at hw
    | cons a t ih =>
      intro w hw
      cases t with
      | nil =>
        simp only [List.mem_singleton] at hw
        rw [hw]
        exact ⟨a, rfl, SimpleGraph.Reachable.refl a⟩
      | cons b t' =>
        refine ⟨a, rfl, ?_⟩
        simp only [List.mem_cons] at hw
        rcases hw with hwa | hw'
        · rw [hwa]
        · obtain ⟨b', hb', hreach⟩ := ih w (List.mem_cons.mpr hw')
          have hbb' : b = b' := by simp at hb'; exact hb'
          subst hbb'
          have hreach_sub : (graphOf (pathEdges (b :: t'))).Reachable b w →
              (graphOf (pathEdges (a :: b :: t'))).Reachable b w := by
            apply SimpleGraph.Reachable.mono
            apply SimpleGraph.fromEdgeSet_mono
            intro e he
            simp [pathEdges, he]
          have hab_reach : (graphOf (pathEdges (a :: b :: t'))).Reachable a b := by
            by_cases hab : a = b
            · subst hab; exact SimpleGraph.Reachable.refl a
            · apply SimpleGraph.Adj.reachable
              rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
              exact ⟨by simp [pathEdges], hab⟩
          exact hab_reach.trans (hreach_sub hreach)
  obtain ⟨a, ha₁, ha₂⟩ := hhead p u hu
  obtain ⟨b, hb₁, hb₂⟩ := hhead p v hv
  have hab : a = b := by rw [ha₁] at hb₁; exact Option.some.inj hb₁
  subst hab
  exact ha₂.symm.trans hb₂

omit [Fintype V] in
lemma isAcyclic_insert_of_not_reachable {E : Finset (Sym2 V)} {a b : V}
    (hacyc : (graphOf E).IsAcyclic) (hnot : ¬ (graphOf E).Reachable a b) :
    (graphOf (insert s(a, b) E)).IsAcyclic := by
  intro v c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · have ha_supp : a ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c hmem
    let c' := c.rotate a ha_supp
    have hc' : c'.IsCycle := hc.rotate ha_supp
    have hmem' : s(a, b) ∈ c'.edges := (SimpleGraph.Walk.rotate_edges c a ha_supp).mem_iff.mpr hmem
    have hb_supp : b ∈ c'.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c' hmem'
    let p₁ := c'.takeUntil b hb_supp
    let p₂ := c'.dropUntil b hb_supp
    have hspec : p₁.append p₂ = c' := SimpleGraph.Walk.take_spec c' hb_supp
    have hedges : p₁.edges ++ p₂.edges = c'.edges := by
      rw [← SimpleGraph.Walk.edges_append, hspec]
    have hnodup : c'.edges.Nodup := hc'.edges_nodup
    rw [← hedges, List.nodup_append] at hnodup
    have hnot_both : s(a, b) ∉ p₁.edges ∨ s(a, b) ∉ p₂.edges := by
      by_cases h1 : s(a, b) ∈ p₁.edges
      · right
        intro h2
        exact hnodup.2.2 s(a, b) h1 s(a, b) h2 rfl
      · exact Or.inl h1
    have htransfer : ∀ {x y : V} (q : (graphOf (insert s(a, b) E)).Walk x y),
        s(a, b) ∉ q.edges → (graphOf E).Reachable x y := by
      intro x y q hq
      refine ⟨q.transfer (graphOf E) ?_⟩
      intro e he
      have he_mem : e ∈ (graphOf (insert s(a, b) E)).edgeSet := q.edges_subset_edgeSet he
      rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at he_mem
      rcases he_mem with ⟨he_ins, hnd⟩
      simp only [Finset.mem_coe, Finset.mem_insert] at he_ins
      rcases he_ins with rfl | heE
      · exact False.elim (hq he)
      · rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨heE, hnd⟩
    rcases hnot_both with h1 | h2
    · exact hnot (htransfer p₁ h1)
    · exact hnot (htransfer p₂ h2).symm
  · have htr_sub : ∀ e ∈ c.edges, e ∈ (graphOf E).edgeSet := fun e he => by
      have he_mem := c.edges_subset_edgeSet he
      rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at he_mem
      rcases he_mem with ⟨he_ins, hnd⟩
      simp only [Finset.mem_coe, Finset.mem_insert] at he_ins
      rcases he_ins with rfl | heE
      · exact False.elim (hmem he)
      · rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨heE, hnd⟩
    have hc_tr : (c.transfer (graphOf E) htr_sub).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_transfer]
        exact hc.edges_nodup
      · intro hnil
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => cases hnil
      · rw [SimpleGraph.Walk.support_transfer]
        exact hc.support_nodup
    exact hacyc _ hc_tr

omit [Fintype V] in
lemma graphOf_pathEdges_isAcyclic (p : List V) (hp : p.Nodup) :
    (graphOf (pathEdges p)).IsAcyclic := by
  induction p with
  | nil =>
    intro v c hc
    rcases c with ⟨⟩ | ⟨h, _⟩
    · exact hc.ne_nil rfl
    · simp [graphOf, pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil =>
      intro v c hc
      rcases c with ⟨⟩ | ⟨h, _⟩
      · exact hc.ne_nil rfl
      · simp [graphOf, pathEdges] at h
    | cons b t' =>
      rw [List.nodup_cons] at hp
      have hsub := ih hp.2
      rw [pathEdges]
      refine isAcyclic_insert_of_not_reachable hsub ?_
      · rintro ⟨w⟩
        cases w with
        | nil => exact hp.1 (by simp)
        | @cons _ z _ hadj _ =>
          rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj
          have hmem := mem_pathEdges_endpoints (Finset.mem_coe.mp hadj.1) a (by simp)
          exact hp.1 hmem

lemma path_to_walk {H : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)}
    (hE : E ⊆ edgesIn H S) {a b : V} {p : List V}
    (hp : p ∈ simplePathsBetween H S a b) (hsub : pathEdges p ⊆ E) :
    ∃ q : (graphOf E).Path a b, q.1.support = p := by
  rw [mem_simplePathsBetween] at hp
  rcases hp with ⟨⟨_, hnodup, _, hchain⟩, hhead, hlast⟩
  have haux : ∀ (l : List V) (x y : V),
      l.Nodup → l.IsChain H.Adj → l.head? = some x → l.getLast? = some y →
      pathEdges l ⊆ E → ∃ q : (graphOf E).Path x y, q.1.support = l := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hh _; simp at hh
    | cons u t ih =>
      intro x y hnd hch hh hl hps
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hh; subst hl
        exact ⟨⟨SimpleGraph.Walk.nil, by simp⟩, rfl⟩
      | cons v t' =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst u
        rw [List.nodup_cons] at hnd
        rw [List.isChain_cons_cons] at hch
        have hps' : pathEdges (v :: t') ⊆ E := fun e he => hps (by simp [pathEdges, he])
        have hl' : (v :: t').getLast? = some y := by simpa using hl
        obtain ⟨⟨q', hq'⟩, hsupp⟩ := ih v y hnd.2 hch.2 rfl hl' hps'
        have huv : (graphOf E).Adj x v := by
          apply (graphOf_adj_of_subset (fun e he => (mem_edgesIn.mp (hE he)).1)).mpr
          exact hps (by simp [pathEdges])
        refine ⟨⟨SimpleGraph.Walk.cons huv q', ?_⟩, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, hsupp]
          exact List.nodup_cons.mpr hnd
        · simp [hsupp]
  exact haux p a b hnodup hchain hhead hlast hsub

lemma reachable_iff_existsUnique_pathEdges {H : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)}
    (hE : E ∈ forestsIn H S) {a b : V} (ha : a ∈ S) :
    (graphOf E).Reachable a b ↔ ∃! p ∈ simplePathsBetween H S a b, pathEdges p ⊆ E := by
  rw [mem_forestsIn] at hE
  constructor
  · intro hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hmem_S : ∀ {x y : V} (w : (graphOf E).Walk x y), x ∈ S → ∀ v ∈ w.support, v ∈ S := by
      intro x y w hx v hv
      induction w with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        subst hv; exact hx
      | @cons u₁ u₂ u₃ hadj w' ih =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with hvu | hv'
        · subst hvu; exact hx
        · have he : s(u₁, u₂) ∈ E :=
            (graphOf_adj_of_subset (fun e he => (mem_edgesIn.mp (hE.1 he)).1)).mp hadj
          have hu₂ : u₂ ∈ S := (mem_edgesIn.mp (hE.1 he)).2 u₂ (by simp)
          exact ih hu₂ hv'
    have hhead_q : q.support.head? = some a := by
      rw [List.head?_eq_some_iff]
      exact ⟨q.support.tail, (SimpleGraph.Walk.cons_tail_support q).symm⟩
    have hlast_q : q.support.getLast? = some b := by
      rw [List.getLast?_eq_some_iff]
      refine ⟨q.support.dropLast, ?_⟩
      have hdl := List.dropLast_concat_getLast q.support_ne_nil
      rw [SimpleGraph.Walk.getLast_support] at hdl
      exact hdl.symm
    let p := q.support
    have hp_mem : p ∈ simplePathsBetween H S a b := by
      rw [mem_simplePathsBetween]
      refine ⟨⟨q.support_ne_nil, hq.support_nodup, hmem_S q ha, ?_⟩, hhead_q, hlast_q⟩
      exact (q.isChain_adj_support).imp (fun {u v} huv => by
        have he : s(u, v) ∈ E :=
          (graphOf_adj_of_subset (fun e he => (mem_edgesIn.mp (hE.1 he)).1)).mp huv
        exact (mem_edgesIn.mp (hE.1 he)).1)
    have hps : pathEdges p ⊆ E := by
      intro e he
      have hwalk : ∀ {u v : V} (w : (graphOf E).Walk u v), pathEdges w.support ⊆ E := by
        intro u v w
        induction w with
        | nil => simp [pathEdges]
        | @cons u₁ u₂ u₃ hadj w' ih =>
          rw [SimpleGraph.Walk.support_cons]
          cases hsupp : w'.support with
          | nil => exact False.elim (w'.support_ne_nil hsupp)
          | cons z t =>
            simp only [pathEdges]
            intro e' he'
            rw [Finset.mem_insert] at he'
            rcases he' with rfl | he''
            · have hz : z = u₂ := by
                have hhd := w'.head_support
                simp only [hsupp, List.head_cons] at hhd
                exact hhd
              subst hz
              exact (graphOf_adj_of_subset (fun e he => (mem_edgesIn.mp (hE.1 he)).1)).mp hadj
            · exact ih (by simpa [hsupp] using he'')
      exact hwalk q he
    refine ⟨p, ⟨hp_mem, hps⟩, ?_⟩
    rintro p' ⟨hp'_mem, hp'_sub⟩
    obtain ⟨q₁, hq₁⟩ := path_to_walk hE.1 hp'_mem hp'_sub
    obtain ⟨q₂, hq₂⟩ := path_to_walk hE.1 hp_mem hps
    have hqq : q₁ = q₂ := (hE.2.subsingleton_path a b).elim q₁ q₂
    have := congrArg (fun x : (graphOf E).Path a b => x.1.support) hqq
    rw [hq₁, hq₂] at this
    exact this
  · rintro ⟨p, ⟨hp_mem, hp_sub⟩, _⟩
    rw [mem_simplePathsBetween] at hp_mem
    have ha_p : a ∈ p := List.mem_of_head? hp_mem.2.1
    have hb_p : b ∈ p := List.mem_of_getLast? hp_mem.2.2
    exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hp_sub)
      (pathEdges_reachable ha_p hb_p)

end PathsAndAcyclic

section Extensions

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma not_reachable_erase_of_isAcyclic {H : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, e ∈ H.edgeSet) (hacyc : (graphOf E).IsAcyclic)
    {x y : V} (he : s(x, y) ∈ E) :
    ¬ (graphOf (E.erase s(x, y))).Reachable x y := by
  intro hreach
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hp_sub : ∀ e ∈ p.reverse.edges, e ∈ (graphOf E).edgeSet := by
    intro e he'
    have he'' := p.reverse.edges_subset_edgeSet he'
    rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at he'' ⊢
    exact ⟨Finset.erase_subset _ _ he''.1, he''.2⟩
  let r : (graphOf E).Walk y x := p.reverse.transfer (graphOf E) hp_sub
  have hr_path : r.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_transfer]
    exact hp.reverse.support_nodup
  have hadj : (graphOf E).Adj x y := (graphOf_adj_of_subset hE).mpr he
  let c : (graphOf E).Walk x x := SimpleGraph.Walk.cons hadj r
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [SimpleGraph.Walk.edges_transfer, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
        have := p.edges_subset_edgeSet hmem
        rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at this
        simp at this
      · exact hr_path.isTrail.edges_nodup
    · simp [c]
    · simpa [c] using hr_path.support_nodup
  exact hacyc c hc

noncomputable def crossEdges (H : SimpleGraph V) (U K : Finset V) : Finset (Sym2 V) := by
  classical
  exact H.edgeSet.toFinset.filter (fun e => ∃ u ∈ U, ∃ k ∈ K, e = s(u, k))

lemma mem_crossEdges {H : SimpleGraph V} {U K : Finset V} {e : Sym2 V} :
    e ∈ crossEdges H U K ↔ e ∈ H.edgeSet ∧ ∃ u ∈ U, ∃ k ∈ K, e = s(u, k) := by
  classical
  simp [crossEdges]

lemma crossEdges_subset_edgesIn {H : SimpleGraph V} {S U K : Finset V}
    (hUS : U ⊆ S) (hKS : K ⊆ S) :
    crossEdges H U K ⊆ edgesIn H S := by
  intro e he
  rw [mem_crossEdges] at he
  rw [mem_edgesIn]
  refine ⟨he.1, fun v hv => ?_⟩
  rcases he.2 with ⟨u, hu, k, hk, rfl⟩
  simp only [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact hUS hu
  · exact hKS hk

lemma crossEdges_disjoint {H : SimpleGraph V} {U₁ U₂ K : Finset V}
    (hU : Disjoint U₁ U₂) (hU₁K : Disjoint U₁ K) (_hU₂K : Disjoint U₂ K) :
    Disjoint (crossEdges H U₁ K) (crossEdges H U₂ K) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_crossEdges] at he₁ he₂
  rcases he₁.2 with ⟨u₁, hu₁, k₁, hk₁, rfl⟩
  rcases he₂.2 with ⟨u₂, hu₂, k₂, hk₂, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Finset.disjoint_left.mp hU hu₁ hu₂
  · exact Finset.disjoint_left.mp hU₁K hu₁ hk₂

lemma crossEdges_biUnion {H : SimpleGraph V} {E' : Finset (Sym2 V)} {S K : Finset V} :
    (comps E' (S \ K)).biUnion (fun C => crossEdges H (compVerts E' (S \ K) C) K) =
      crossEdges H (S \ K) K := by
  ext e
  simp only [Finset.mem_biUnion, mem_crossEdges, comps, compVerts, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, heH, u, ⟨hu, _⟩, k, hk, rfl⟩
    exact ⟨heH, u, hu, k, hk, rfl⟩
  · rintro ⟨heH, u, hu, k, hk, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, heH, u, ⟨hu, rfl⟩, k, hk, rfl⟩

lemma card_crossEdges {H : SimpleGraph V} {U K : Finset V} (hUK : Disjoint U K) :
    (crossEdges H U K).card = ∑ u ∈ U, degIn H K u := by
  classical
  have hdecomp : crossEdges H U K =
      U.biUnion (fun u => (K.filter (H.Adj u)).image (fun k => s(u, k))) := by
    ext e
    simp only [mem_crossEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨heH, u, hu, k, hk, rfl⟩
      exact ⟨u, hu, k, ⟨hk, by simpa using heH⟩, rfl⟩
    · rintro ⟨u, hu, k, ⟨hk, hadj⟩, rfl⟩
      exact ⟨by simpa using hadj, u, hu, k, hk, rfl⟩
  rw [hdecomp, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u _
    rw [degIn]
    convert (Finset.card_image_of_injOn (s := K.filter (H.Adj u)) (f := fun k => s(u, k)) ?_)
    intro k₁ hk₁ k₂ _ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact False.elim (H.ne_of_adj hk₁.2 h.symm)
  · intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image, Finset.mem_filter] at he₁ he₂
    rcases he₁ with ⟨k₁, ⟨hk₁, _⟩, rfl⟩
    rcases he₂ with ⟨k₂, ⟨hk₂, _⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hne h.symm
    · exact Finset.disjoint_left.mp hUK hu₂ (h ▸ hk₁)

noncomputable def goodSubsets {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℳ : Finset α) (E_C : α → Finset β) : Finset (Finset β) :=
  (ℳ.biUnion E_C).powerset.filter (fun X => ∀ C ∈ ℳ, (X ∩ E_C C).card ≤ 1)

lemma mem_goodSubsets {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℳ : Finset α} {E_C : α → Finset β} {X : Finset β} :
    X ∈ goodSubsets ℳ E_C ↔ X ⊆ ℳ.biUnion E_C ∧ ∀ C ∈ ℳ, (X ∩ E_C C).card ≤ 1 := by
  simp [goodSubsets]

lemma sum_goodSubsets_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℳ : Finset α) (E_C : α → Finset β) (w : α → ℝ)
    (hdisj : ∀ C₁ ∈ ℳ, ∀ C₂ ∈ ℳ, C₁ ≠ C₂ → Disjoint (E_C C₁) (E_C C₂)) :
    ∑ X ∈ goodSubsets ℳ E_C,
      ∏ C ∈ ℳ.filter (fun C => X ∩ E_C C = ∅), w C =
      ∏ C ∈ ℳ, (w C + ((E_C C).card : ℝ)) := by
  induction ℳ using Finset.induction_on with
  | empty =>
    simp [goodSubsets]
  | @insert C₀ ℳ' hC₀ ih =>
    have hdisj' : ∀ C₁ ∈ ℳ', ∀ C₂ ∈ ℳ', C₁ ≠ C₂ → Disjoint (E_C C₁) (E_C C₂) :=
      fun C₁ h₁ C₂ h₂ hne => hdisj C₁ (Finset.mem_insert_of_mem h₁) C₂ (Finset.mem_insert_of_mem h₂) hne
    have hdisj_C₀ : ∀ C ∈ ℳ', Disjoint (E_C C₀) (E_C C) :=
      fun C hC => hdisj C₀ (Finset.mem_insert_self _ _) C (Finset.mem_insert_of_mem hC)
        (fun h => hC₀ (h ▸ hC))
    let choices : Finset (Finset β) := insert ∅ ((E_C C₀).image (fun e => {e}))
    have hchoices_mem : ∀ Y ∈ choices, Y ⊆ E_C C₀ ∧ Y.card ≤ 1 := by
      intro Y hY
      simp only [choices, Finset.mem_insert, Finset.mem_image] at hY
      rcases hY with rfl | ⟨e, he, rfl⟩
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr he, by simp⟩
    have hdisj_XY : ∀ X' ∈ goodSubsets ℳ' E_C, ∀ Y ∈ choices, Disjoint X' Y := by
      intro X' hX' Y hY
      rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset] at hX'
      rw [Finset.disjoint_left]
      intro e heX heY
      have he₁ := hX'.1 heX
      rw [Finset.mem_biUnion] at he₁
      rcases he₁ with ⟨C, hC, heC⟩
      have he₂ := (hchoices_mem Y hY).1 heY
      exact Finset.disjoint_left.mp (hdisj_C₀ C hC) he₂ heC
    have hbij : ∑ X ∈ goodSubsets (insert C₀ ℳ') E_C,
          ∏ C ∈ (insert C₀ ℳ').filter (fun C => X ∩ E_C C = ∅), w C =
        ∑ p ∈ (goodSubsets ℳ' E_C) ×ˢ choices,
          ∏ C ∈ (insert C₀ ℳ').filter (fun C => (p.1 ∪ p.2) ∩ E_C C = ∅), w C := by
      symm
      apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
      · intro p hp
        rw [Finset.mem_product] at hp
        rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · rw [Finset.biUnion_insert]
          have h₁ : p.1 ⊆ ℳ'.biUnion E_C := by
            have := (Finset.mem_filter.mp hp.1).1
            exact Finset.mem_powerset.mp this
          have h₂ : p.2 ⊆ E_C C₀ := (hchoices_mem p.2 hp.2).1
          exact Finset.union_subset (h₁.trans Finset.subset_union_right) (h₂.trans Finset.subset_union_left)
        · intro C hC
          rw [Finset.union_inter_distrib_right]
          rw [Finset.mem_insert] at hC
          rcases hC with hCC | hC'
          · rw [hCC]
            have hempty : p.1 ∩ E_C C₀ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              rw [Finset.mem_inter] at he
              have he₁ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hp.1).1) he.1
              rw [Finset.mem_biUnion] at he₁
              rcases he₁ with ⟨C₁, hC₁, heC₁⟩
              exact Finset.disjoint_left.mp (hdisj_C₀ C₁ hC₁) he.2 heC₁
            rw [hempty, Finset.empty_union]
            exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hchoices_mem p.2 hp.2).2
          · have hempty : p.2 ∩ E_C C = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp
                ((hdisj_C₀ C hC').mono_left (hchoices_mem p.2 hp.2).1)
            rw [hempty, Finset.union_empty]
            exact (Finset.mem_filter.mp hp.1).2 C hC'
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_product] at hp₁ hp₂
        have hsub₁ : p₁.1 ⊆ ℳ'.biUnion E_C :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hp₁.1).1
        have hsub₂ : p₂.1 ⊆ ℳ'.biUnion E_C :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hp₂.1).1
        have hsub₁' : p₁.2 ⊆ E_C C₀ := (hchoices_mem p₁.2 hp₁.2).1
        have hsub₂' : p₂.2 ⊆ E_C C₀ := (hchoices_mem p₂.2 hp₂.2).1
        have hdU : Disjoint (ℳ'.biUnion E_C) (E_C C₀) := by
          rw [Finset.disjoint_biUnion_left]
          intro C hC
          exact (hdisj_C₀ C hC).symm
        have hp1_eq : p₁.1 = p₂.1 := by
          have := congrArg (· ∩ (ℳ'.biUnion E_C)) heq
          simp only [Finset.union_inter_distrib_right] at this
          rwa [Finset.inter_eq_left.mpr hsub₁, Finset.inter_eq_left.mpr hsub₂,
            Finset.disjoint_iff_inter_eq_empty.mp (hdU.symm.mono_left hsub₁'),
            Finset.disjoint_iff_inter_eq_empty.mp (hdU.symm.mono_left hsub₂'),
            Finset.union_empty, Finset.union_empty] at this
        have hp2_eq : p₁.2 = p₂.2 := by
          have := congrArg (· ∩ E_C C₀) heq
          simp only [Finset.union_inter_distrib_right] at this
          rwa [Finset.inter_eq_left.mpr hsub₁', Finset.inter_eq_left.mpr hsub₂',
            Finset.disjoint_iff_inter_eq_empty.mp (hdU.mono_left hsub₁),
            Finset.disjoint_iff_inter_eq_empty.mp (hdU.mono_left hsub₂),
            Finset.empty_union, Finset.empty_union] at this
        exact Prod.ext hp1_eq hp2_eq
      · intro X hX
        rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_insert] at hX
        refine ⟨(X ∩ ℳ'.biUnion E_C, X ∩ E_C C₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.inter_subset_right, fun C hC => ?_⟩
          have hsub : (X ∩ ℳ'.biUnion E_C) ∩ E_C C ⊆ X ∩ E_C C := by
            intro e he
            simp only [Finset.mem_inter] at he ⊢
            exact ⟨he.1.1, he.2⟩
          exact le_trans (Finset.card_le_card hsub) (hX.2 C (Finset.mem_insert_of_mem hC))
        · have hle1 := hX.2 C₀ (Finset.mem_insert_self _ _)
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0]
            exact Finset.mem_insert_self _ _
          · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
            rw [he]
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_image]
            have he_mem : e ∈ X ∩ E_C C₀ := he ▸ Finset.mem_singleton_self e
            exact ⟨e, (Finset.mem_inter.mp he_mem).2, rfl⟩
        · rw [← Finset.inter_union_distrib_left, Finset.union_comm (ℳ'.biUnion E_C)]
          exact Finset.inter_eq_left.mpr hX.1
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hsplit : ∀ X' ∈ goodSubsets ℳ' E_C, ∀ Y ∈ choices,
        ∏ C ∈ (insert C₀ ℳ').filter (fun C => (X' ∪ Y) ∩ E_C C = ∅), w C =
        (if Y = ∅ then w C₀ else 1) *
          ∏ C ∈ ℳ'.filter (fun C => X' ∩ E_C C = ∅), w C := by
      intro X' hX' Y hY
      have hX'_sub : X' ⊆ ℳ'.biUnion E_C :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hX').1
      have hY_sub : Y ⊆ E_C C₀ := (hchoices_mem Y hY).1
      have hrest : ℳ'.filter (fun C => (X' ∪ Y) ∩ E_C C = ∅) =
          ℳ'.filter (fun C => X' ∩ E_C C = ∅) := by
        apply Finset.filter_congr
        intro C hC
        have hd : Y ∩ E_C C = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp ((hdisj_C₀ C hC).mono_left hY_sub)
        rw [Finset.union_inter_distrib_right, hd, Finset.union_empty]
      have hC0_inter : (X' ∪ Y) ∩ E_C C₀ = Y := by
        have hd : X' ∩ E_C C₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_inter] at he
          rcases Finset.mem_biUnion.mp (hX'_sub he.1) with ⟨C, hC, heC⟩
          exact Finset.disjoint_left.mp (hdisj_C₀ C hC) he.2 heC
        rw [Finset.union_inter_distrib_right, hd, Finset.empty_union,
          Finset.inter_eq_left.mpr hY_sub]
      rw [Finset.filter_insert, hC0_inter]
      by_cases hY0 : Y = ∅
      · rw [if_pos hY0, if_pos hY0, hrest, Finset.prod_insert]
        simp [hC₀]
      · rw [if_neg hY0, if_neg hY0, hrest, one_mul]
    rw [Finset.sum_congr rfl (fun X' hX' => Finset.sum_congr rfl (fun Y hY => hsplit X' hX' Y hY))]
    simp_rw [← Finset.sum_mul]
    have hchoices_sum : ∑ Y ∈ choices, (if Y = ∅ then w C₀ else 1) =
        w C₀ + ((E_C C₀).card : ℝ) := by
      have h0_not : (∅ : Finset β) ∉ (E_C C₀).image (fun e => ({e} : Finset β)) := by
        simp
      dsimp only [choices]
      rw [Finset.sum_insert h0_not, if_pos rfl]
      have hothers : ∑ Y ∈ (E_C C₀).image (fun e => ({e} : Finset β)),
          (if Y = ∅ then w C₀ else (1 : ℝ)) = ((E_C C₀).card : ℝ) := by
        rw [Finset.sum_image]
        · have h1 : ∀ e ∈ E_C C₀, (if ({e} : Finset β) = ∅ then w C₀ else (1 : ℝ)) = 1 := by
            intro e _; simp
          rw [Finset.sum_congr rfl h1]
          simp
        · intro a _ b _ hab
          exact Finset.singleton_injective hab
      rw [hothers]
    simp_rw [hchoices_sum]
    rw [← Finset.mul_sum, ih hdisj', Finset.prod_insert hC₀]

omit [Fintype V] [DecidableEq V] in
lemma isAcyclic_of_subset {E₁ E₂ : Finset (Sym2 V)} (hsub : E₁ ⊆ E₂)
    (hacyc : (graphOf E₂).IsAcyclic) : (graphOf E₁).IsAcyclic := by
  intro v c hc
  have htr_sub : ∀ e ∈ c.edges, e ∈ (graphOf E₂).edgeSet := by
    intro e he
    have he_mem := c.edges_subset_edgeSet he
    rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at he_mem ⊢
    exact ⟨hsub he_mem.1, he_mem.2⟩
  have hc_tr : (c.transfer (graphOf E₂) htr_sub).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_transfer]
      exact hc.edges_nodup
    · intro hnil
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => cases hnil
    · rw [SimpleGraph.Walk.support_transfer]
      exact hc.support_nodup
  exact hacyc _ hc_tr

omit [Fintype V] in
lemma degIn_sdiff_add {H : SimpleGraph V} {S K : Finset V} (hKS : K ⊆ S) (v : V) :
    degIn H (S \ K) v + degIn H K v = degIn H S v := by
  classical
  simp only [degIn]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hwS, _⟩, hadj⟩ | ⟨hwK, hadj⟩)
      · exact ⟨hwS, hadj⟩
      · exact ⟨hKS hwK, hadj⟩
    · rintro ⟨hwS, hadj⟩
      by_cases hwK : w ∈ K
      · right; exact ⟨hwK, hadj⟩
      · left; exact ⟨⟨hwS, hwK⟩, hadj⟩
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hw1 hw2
    exact hw1.1.2 hw2.1

private lemma cut_isolation {H : SimpleGraph V} {S : Finset V} {p : List V}
    (_hp : IsSimplePathIn H S p) {E' Y : Finset (Sym2 V)}
    (hE' : E' ∈ forestsIn H (S \ p.toFinset))
    (hY : Y ⊆ crossEdges H (S \ p.toFinset) p.toFinset)
    {C₀ : (graphOf E').ConnectedComponent}
    (hdisj : Y ∩ crossEdges H (compVerts E' (S \ p.toFinset) C₀) p.toFinset = ∅) :
    ∀ {x y : V}, (graphOf (pathEdges p ∪ E' ∪ Y)).Adj x y →
      x ∈ compVerts E' (S \ p.toFinset) C₀ → y ∈ compVerts E' (S \ p.toFinset) C₀ := by
  classical
  set K := p.toFinset
  set U := compVerts E' (S \ K) C₀
  have hE'sub : E' ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hE').1
  have hE'H : ∀ e ∈ E', e ∈ H.edgeSet := fun e he => (mem_edgesIn.mp (hE'sub he)).1
  have hU_sub : U ⊆ S \ K := Finset.filter_subset _ _
  intro x y hadj hxU
  rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
  rcases hadj with ⟨he_mem, hne⟩
  simp only [Finset.mem_union] at he_mem
  rcases he_mem with (he_p | he_E') | he_Y
  · have hxK : x ∈ K := List.mem_toFinset.mpr (mem_pathEdges_endpoints he_p x (by simp))
    exact False.elim ((Finset.mem_sdiff.mp (hU_sub hxU)).2 hxK)
  · have hadjE' : (graphOf E').Adj x y := (graphOf_adj_of_subset hE'H).mpr he_E'
    have hySK : y ∈ S \ K := (mem_edgesIn.mp (hE'sub he_E')).2 y (by simp)
    have hmk_x : (graphOf E').connectedComponentMk x = C₀ := (Finset.mem_filter.mp hxU).2
    have hmk_y : (graphOf E').connectedComponentMk y = C₀ :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadjE'.reachable).symm.trans hmk_x
    exact Finset.mem_filter.mpr ⟨hySK, hmk_y⟩
  · have he_cross := hY he_Y
    rw [mem_crossEdges] at he_cross
    rcases he_cross with ⟨heH, u, _, k, hk, heq⟩
    have he_in_U : s(x, y) ∈ Y ∩ crossEdges H U K := by
      rw [Finset.mem_inter, mem_crossEdges]
      refine ⟨he_Y, heH, ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hxU, y, hk, rfl⟩
      · exact False.elim ((Finset.mem_sdiff.mp (hU_sub hxU)).2 hk)
    rw [hdisj] at he_in_U
    simp at he_in_U

private lemma walk_mem_of_cut_isolation {H : SimpleGraph V} {S : Finset V} {p : List V}
    (hp : IsSimplePathIn H S p) {E' Y : Finset (Sym2 V)}
    (hE' : E' ∈ forestsIn H (S \ p.toFinset))
    (hY : Y ⊆ crossEdges H (S \ p.toFinset) p.toFinset)
    {C₀ : (graphOf E').ConnectedComponent}
    (hdisj : Y ∩ crossEdges H (compVerts E' (S \ p.toFinset) C₀) p.toFinset = ∅)
    {x y : V} (w : (graphOf (pathEdges p ∪ E' ∪ Y)).Walk x y)
    (hx : x ∈ compVerts E' (S \ p.toFinset) C₀) :
    y ∈ compVerts E' (S \ p.toFinset) C₀ := by
  induction w with
  | nil => exact hx
  | cons hadj _ ih => exact ih (cut_isolation hp hE' hY hdisj hadj hx)

open Classical in
private lemma path_union_goodSubsets_isAcyclic {H : SimpleGraph V} {S : Finset V} {p : List V}
    (hp : IsSimplePathIn H S p) {E' X : Finset (Sym2 V)}
    (hE' : E' ∈ forestsIn H (S \ p.toFinset))
    (hX : X ∈ goodSubsets (comps E' (S \ p.toFinset))
      (fun C => crossEdges H (compVerts E' (S \ p.toFinset) C) p.toFinset)) :
    (graphOf (pathEdges p ∪ E' ∪ X)).IsAcyclic := by
  classical
  set K := p.toFinset
  let E_C : (graphOf E').ConnectedComponent → Finset (Sym2 V) :=
    fun C => crossEdges H (compVerts E' (S \ K) C) K
  have hE'sub : E' ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hE').1
  have hp_sub : pathEdges p ⊆ edgesIn H S := pathEdges_subset_edgesIn hp
  have hbase : (graphOf (pathEdges p ∪ E')).IsAcyclic := by
    intro v c hc
    by_cases hvK : v ∈ K
    · have hwalk_K : ∀ {x y : V} (w : (graphOf (pathEdges p ∪ E')).Walk x y),
          x ∈ K → ∀ e ∈ w.edges, e ∈ (graphOf (pathEdges p)).edgeSet := by
        intro x y w hxK
        induction w with
        | nil => intro e he; simp at he
        | @cons a b z hadj w' ih =>
          rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
          have he_p : s(a, b) ∈ pathEdges p := by
            rcases Finset.mem_union.mp hadj.1 with hp' | hE''
            · exact hp'
            · have haSK := (mem_edgesIn.mp (hE'sub hE'')).2 a (by simp)
              exact False.elim ((Finset.mem_sdiff.mp haSK).2 hxK)
          have hbK : b ∈ K := List.mem_toFinset.mpr (mem_pathEdges_endpoints he_p b (by simp))
          intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet]
            exact ⟨he_p, hadj.2⟩
          · exact ih hbK e he'
      have hc_tr : (c.transfer (graphOf (pathEdges p)) (hwalk_K c hvK)).IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨?_⟩, ?_, ?_⟩
        · rw [SimpleGraph.Walk.edges_transfer]; exact hc.edges_nodup
        · intro hnil
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => cases hnil
        · rw [SimpleGraph.Walk.support_transfer]; exact hc.support_nodup
      exact graphOf_pathEdges_isAcyclic p hp.2.1 _ hc_tr
    · have hwalk_notK : ∀ {x y : V} (w : (graphOf (pathEdges p ∪ E')).Walk x y),
          x ∉ K → ∀ e ∈ w.edges, e ∈ (graphOf E').edgeSet := by
        intro x y w hxnK
        induction w with
        | nil => intro e he; simp at he
        | @cons a b z hadj w' ih =>
          rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
          have he_E' : s(a, b) ∈ E' := by
            rcases Finset.mem_union.mp hadj.1 with hp' | hE''
            · have haK : a ∈ K := List.mem_toFinset.mpr (mem_pathEdges_endpoints hp' a (by simp))
              exact False.elim (hxnK haK)
            · exact hE''
          have hbSK := (mem_edgesIn.mp (hE'sub he_E')).2 b (by simp)
          have hbnK : b ∉ K := (Finset.mem_sdiff.mp hbSK).2
          intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet]
            exact ⟨he_E', hadj.2⟩
          · exact ih hbnK e he'
      have hc_tr : (c.transfer (graphOf E') (hwalk_notK c hvK)).IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨?_⟩, ?_, ?_⟩
        · rw [SimpleGraph.Walk.edges_transfer]; exact hc.edges_nodup
        · intro hnil
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => cases hnil
        · rw [SimpleGraph.Walk.support_transfer]; exact hc.support_nodup
      exact (mem_forestsIn.mp hE').2 _ hc_tr
  have hX_mem : X ⊆ crossEdges H (S \ K) K ∧
      ∀ C ∈ comps E' (S \ K), (X ∩ E_C C).card ≤ 1 := by
    rw [mem_goodSubsets] at hX
    refine ⟨?_, hX.2⟩
    simpa [E_C, crossEdges_biUnion] using hX.1
  have hmain : ∀ Y : Finset (Sym2 V), Y ⊆ crossEdges H (S \ K) K →
      (∀ C ∈ comps E' (S \ K), (Y ∩ E_C C).card ≤ 1) →
      (graphOf (pathEdges p ∪ E' ∪ Y)).IsAcyclic := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      intro _ _
      simpa using hbase
    | @insert e Y heY ih =>
      intro hins_sub hins_card
      have hY_sub : Y ⊆ crossEdges H (S \ K) K :=
        (Finset.subset_insert e Y).trans hins_sub
      have hY_card : ∀ C ∈ comps E' (S \ K), (Y ∩ E_C C).card ≤ 1 :=
        fun C hC => le_trans (Finset.card_le_card (fun x hx =>
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1,
            (Finset.mem_inter.mp hx).2⟩))
          (hins_card C hC)
      have hY_acyc : (graphOf (pathEdges p ∪ E' ∪ Y)).IsAcyclic := ih hY_sub hY_card
      have he_cross := hins_sub (Finset.mem_insert_self e Y)
      rw [mem_crossEdges] at he_cross
      rcases he_cross with ⟨heH, u, hu, k, hk, rfl⟩
      let C₀ := (graphOf E').connectedComponentMk u
      have hC₀_mem : C₀ ∈ comps E' (S \ K) := Finset.mem_image_of_mem _ hu
      have hu_U : u ∈ compVerts E' (S \ K) C₀ := Finset.mem_filter.mpr ⟨hu, rfl⟩
      have he_EC : s(u, k) ∈ E_C C₀ := by
        rw [mem_crossEdges]
        exact ⟨heH, u, hu_U, k, hk, rfl⟩
      have hY_empty : Y ∩ E_C C₀ = ∅ := by
        have hcard1 := hins_card C₀ hC₀_mem
        have he_inter : s(u, k) ∈ (insert s(u, k) Y) ∩ E_C C₀ :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, he_EC⟩
        have hsub_single : (insert s(u, k) Y) ∩ E_C C₀ = {s(u, k)} := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm hcard1
            (Finset.card_pos.mpr ⟨s(u, k), he_inter⟩))
          have hxeq : s(u, k) = x := Finset.mem_singleton.mp (hx ▸ he_inter)
          subst hxeq
          exact hx
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e' he'
        rw [Finset.mem_inter] at he'
        have he'_in : e' ∈ (insert s(u, k) Y) ∩ E_C C₀ :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem he'.1, he'.2⟩
        rw [hsub_single, Finset.mem_singleton] at he'_in
        subst he'_in
        exact heY he'.1
      have hnot : ¬ (graphOf (pathEdges p ∪ E' ∪ Y)).Reachable u k := by
        rintro ⟨w⟩
        have hk_U := walk_mem_of_cut_isolation hp hE' hY_sub hY_empty w hu_U
        have hk_SK := Finset.filter_subset _ _ hk_U
        exact (Finset.mem_sdiff.mp hk_SK).2 hk
      have hrew : pathEdges p ∪ E' ∪ insert s(u, k) Y =
          insert s(u, k) (pathEdges p ∪ E' ∪ Y) := by
        ext e'; simp [or_left_comm]
      rw [hrew]
      exact isAcyclic_insert_of_not_reachable hY_acyc hnot
  exact hmain X hX_mem.1 hX_mem.2

open Classical in
lemma sum_forests_containing_path {H : SimpleGraph V} {S : Finset V} {p : List V}
    (hp : IsSimplePathIn H S p) (x : ℝ) :
    ∑ E ∈ (forestsIn H S).filter (fun E => pathEdges p ⊆ E),
      ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk (p.head hp.1)),
        (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))
    = P H (S \ p.toFinset) x := by
  classical
  set K := p.toFinset
  set a := p.head hp.1
  have hKS : K ⊆ S := fun v hv => hp.2.2.1 v (List.mem_toFinset.mp hv)
  have ha_mem_p : a ∈ p := List.head_mem hp.1
  have haK : a ∈ K := List.mem_toFinset.mpr ha_mem_p
  have haS : a ∈ S := hKS haK
  let E_C : (E' : Finset (Sym2 V)) → (graphOf E').ConnectedComponent → Finset (Sym2 V) :=
    fun E' C => crossEdges H (compVerts E' (S \ K) C) K
  let g : (E' : Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) :=
    fun E' X => pathEdges p ∪ E' ∪ X
  have hp_sub : pathEdges p ⊆ edgesIn H S := pathEdges_subset_edgesIn hp
  have hbij :
      ∑ E ∈ (forestsIn H S).filter (fun E => pathEdges p ⊆ E),
        ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk a),
          (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) =
      ∑ q ∈ (forestsIn H (S \ K)).sigma
          (fun E' => goodSubsets (comps E' (S \ K)) (E_C E')),
        ∏ C ∈ (comps (g q.1 q.2) S).erase ((graphOf (g q.1 q.2)).connectedComponentMk a),
          (1 + ∑ v ∈ compVerts (g q.1 q.2) S C, (x - 1 - (degIn H S v : ℝ))) := by
    symm
    apply Finset.sum_bij (fun q _ => g q.1 q.2)
    · intro q hq
      rw [Finset.mem_sigma] at hq
      rcases hq with ⟨hE', hX⟩
      have hE'sub : q.1 ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hE').1
      have hX_sub : q.2 ⊆ crossEdges H (S \ K) K := by
        rw [mem_goodSubsets] at hX
        simpa [E_C, crossEdges_biUnion] using hX.1
      rw [Finset.mem_filter, mem_forestsIn]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        simp only [g, Finset.mem_union] at he
        rcases he with (he_p | he_E') | he_X
        · exact hp_sub he_p
        · have he' := mem_edgesIn.mp (hE'sub he_E')
          exact mem_edgesIn.mpr ⟨he'.1, fun v hv => Finset.sdiff_subset (he'.2 v hv)⟩
        · exact crossEdges_subset_edgesIn Finset.sdiff_subset hKS (hX_sub he_X)
      · exact path_union_goodSubsets_isAcyclic hp hE' hX
      · intro e he
        exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_sigma] at hq₁ hq₂
      have h1_E' : q₁.1 ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hq₁.1).1
      have h2_E' : q₂.1 ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hq₂.1).1
      have h1_X : q₁.2 ⊆ crossEdges H (S \ K) K := by
        rw [mem_goodSubsets] at hq₁
        simpa [E_C, crossEdges_biUnion] using hq₁.2.1
      have h2_X : q₂.2 ⊆ crossEdges H (S \ K) K := by
        rw [mem_goodSubsets] at hq₂
        simpa [E_C, crossEdges_biUnion] using hq₂.2.1
      have hp_disj_E' : Disjoint (pathEdges p) (edgesIn H (S \ K)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        induction e using Sym2.ind with | _ u v =>
        have huK : u ∈ K := List.mem_toFinset.mpr (mem_pathEdges_endpoints he1 u (by simp))
        have huSK : u ∈ S \ K := (mem_edgesIn.mp he2).2 u (by simp)
        exact (Finset.mem_sdiff.mp huSK).2 huK
      have hp_disj_X : Disjoint (pathEdges p) (crossEdges H (S \ K) K) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [mem_crossEdges] at he2
        rcases he2.2 with ⟨u, hu, _, _, rfl⟩
        have huK : u ∈ K := List.mem_toFinset.mpr (mem_pathEdges_endpoints he1 u (by simp))
        exact (Finset.mem_sdiff.mp hu).2 huK
      have hE'_disj_X : Disjoint (edgesIn H (S \ K)) (crossEdges H (S \ K) K) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [mem_crossEdges] at he2
        rcases he2.2 with ⟨_, _, k, hk, rfl⟩
        have hkSK : k ∈ S \ K := (mem_edgesIn.mp he1).2 k (by simp)
        exact (Finset.mem_sdiff.mp hkSK).2 hk
      have hq1_eq : q₁.1 = q₂.1 := by
        have h := congrArg (· ∩ edgesIn H (S \ K)) heq
        dsimp only [g] at h
        simp only [Finset.union_inter_distrib_right] at h
        rw [Finset.disjoint_iff_inter_eq_empty.mp hp_disj_E',
          Finset.inter_eq_left.mpr h1_E', Finset.inter_eq_left.mpr h2_E',
          Finset.disjoint_iff_inter_eq_empty.mp (hE'_disj_X.symm.mono_left h1_X),
          Finset.disjoint_iff_inter_eq_empty.mp (hE'_disj_X.symm.mono_left h2_X),
          Finset.empty_union, Finset.union_empty] at h
        simpa using h
      have hq2_eq : q₁.2 = q₂.2 := by
        have h := congrArg (· ∩ crossEdges H (S \ K) K) heq
        dsimp only [g] at h
        simp only [Finset.union_inter_distrib_right] at h
        rw [Finset.disjoint_iff_inter_eq_empty.mp hp_disj_X,
          Finset.disjoint_iff_inter_eq_empty.mp (hE'_disj_X.mono_left h1_E'),
          Finset.disjoint_iff_inter_eq_empty.mp (hE'_disj_X.mono_left h2_E'),
          Finset.inter_eq_left.mpr h1_X, Finset.inter_eq_left.mpr h2_X,
          Finset.empty_union, Finset.empty_union] at h
        simpa using h
      exact Sigma.ext hq1_eq (heq_of_eq hq2_eq)
    · intro E hE
      rw [Finset.mem_filter, mem_forestsIn] at hE
      rcases hE with ⟨⟨hE_sub, hE_acyc⟩, hp_E⟩
      let E' := E ∩ edgesIn H (S \ K)
      let X := E ∩ crossEdges H (S \ K) K
      have hEH : ∀ e ∈ E, e ∈ H.edgeSet := fun e he => (mem_edgesIn.mp (hE_sub he)).1
      have hE'_mem : E' ∈ forestsIn H (S \ K) := by
        rw [mem_forestsIn]
        exact ⟨Finset.inter_subset_right, isAcyclic_of_subset Finset.inter_subset_left hE_acyc⟩
      have hg_eq : g E' X = E := by
        ext e
        simp only [g, Finset.mem_union, Finset.mem_inter, E', X]
        constructor
        · rintro ((he | ⟨he, _⟩) | ⟨he, _⟩)
          · exact hp_E he
          · exact he
          · exact he
        · intro he
          have heS := mem_edgesIn.mp (hE_sub he)
          induction e using Sym2.ind with | _ u v =>
          have huS : u ∈ S := heS.2 u (by simp)
          have hvS : v ∈ S := heS.2 v (by simp)
          by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
          · left; left
            by_contra hnot
            have hp_erase : pathEdges p ⊆ E.erase s(u, v) :=
              fun e' he' => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ he'), hp_E he'⟩
            have hreach : (graphOf (E.erase s(u, v))).Reachable u v :=
              SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hp_erase)
                (pathEdges_reachable (List.mem_toFinset.mp huK) (List.mem_toFinset.mp hvK))
            exact not_reachable_erase_of_isAcyclic hEH hE_acyc he hreach
          · right
            refine ⟨he, mem_crossEdges.mpr ⟨heS.1, v, Finset.mem_sdiff.mpr ⟨hvS, hvK⟩, u, huK, Sym2.eq_swap⟩⟩
          · right
            refine ⟨he, mem_crossEdges.mpr ⟨heS.1, u, Finset.mem_sdiff.mpr ⟨huS, huK⟩, v, hvK, rfl⟩⟩
          · left; right
            refine ⟨he, mem_edgesIn.mpr ⟨heS.1, fun w hw => ?_⟩⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨huS, huK⟩
            · exact Finset.mem_sdiff.mpr ⟨hvS, hvK⟩
      have hX_mem : X ∈ goodSubsets (comps E' (S \ K)) (E_C E') := by
        rw [mem_goodSubsets]
        refine ⟨?_, ?_⟩
        · have hsub : X ⊆ crossEdges H (S \ K) K := Finset.inter_subset_right
          simpa [E_C, crossEdges_biUnion] using hsub
        · intro C _
          rw [Finset.card_le_one]
          intro e₁ he₁ e₂ he₂
          by_contra hne
          simp only [X, E_C, Finset.mem_inter, mem_crossEdges] at he₁ he₂
          rcases he₁ with ⟨⟨he₁E, _⟩, _, u₁, hu₁, k₁, hk₁, rfl⟩
          rcases he₂ with ⟨⟨he₂E, _⟩, _, u₂, hu₂, k₂, hk₂, rfl⟩
          have hE'_er : E' ⊆ E.erase s(u₁, k₁) := by
            intro e he
            rw [Finset.mem_erase]
            refine ⟨?_, (Finset.mem_inter.mp he).1⟩
            intro heq
            have hk₁SK : k₁ ∈ S \ K :=
              (mem_edgesIn.mp (Finset.mem_inter.mp he).2).2 k₁ (by simp [heq])
            exact (Finset.mem_sdiff.mp hk₁SK).2 hk₁
          have hp_er : pathEdges p ⊆ E.erase s(u₁, k₁) := by
            intro e he
            rw [Finset.mem_erase]
            refine ⟨?_, hp_E he⟩
            intro heq
            have hu₁K : u₁ ∈ K :=
              List.mem_toFinset.mpr (mem_pathEdges_endpoints he u₁ (by simp [heq]))
            have hu₁SK : u₁ ∈ S \ K := (Finset.filter_subset _ _ hu₁)
            exact (Finset.mem_sdiff.mp hu₁SK).2 hu₁K
          have he₂_er : s(u₂, k₂) ∈ E.erase s(u₁, k₁) :=
            Finset.mem_erase.mpr ⟨Ne.symm hne, he₂E⟩
          have hr₁ : (graphOf (E.erase s(u₁, k₁))).Reachable u₁ u₂ := by
            have h12 : (graphOf E').Reachable u₁ u₂ := by
              rw [← SimpleGraph.ConnectedComponent.eq]
              exact (Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm
            exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hE'_er) h12
          have hr₂ : (graphOf (E.erase s(u₁, k₁))).Reachable u₂ k₂ := by
            apply SimpleGraph.Adj.reachable
            exact (graphOf_adj_of_subset (fun e he => hEH e (Finset.erase_subset _ _ he))).mpr he₂_er
          have hr₃ : (graphOf (E.erase s(u₁, k₁))).Reachable k₂ k₁ :=
            SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hp_er)
              (pathEdges_reachable (List.mem_toFinset.mp hk₂) (List.mem_toFinset.mp hk₁))
          exact not_reachable_erase_of_isAcyclic hEH hE_acyc he₁E ((hr₁.trans hr₂).trans hr₃)
      exact ⟨⟨E', X⟩, Finset.mem_sigma.mpr ⟨hE'_mem, hX_mem⟩, hg_eq⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  have hterm_eq : ∀ E' ∈ forestsIn H (S \ K), ∀ X ∈ goodSubsets (comps E' (S \ K)) (E_C E'),
      ∏ C ∈ (comps (g E' X) S).erase ((graphOf (g E' X)).connectedComponentMk a),
        (1 + ∑ v ∈ compVerts (g E' X) S C, (x - 1 - (degIn H S v : ℝ))) =
      ∏ C ∈ (comps E' (S \ K)).filter (fun C => X ∩ E_C E' C = ∅),
        (1 + ∑ v ∈ compVerts E' (S \ K) C, (x - 1 - (degIn H S v : ℝ))) := by
    intro E' hE' X hX
    have hE'sub : E' ⊆ edgesIn H (S \ K) := (mem_forestsIn.mp hE').1
    have hE'H : ∀ e ∈ E', e ∈ H.edgeSet := fun e he => (mem_edgesIn.mp (hE'sub he)).1
    have hX_sub : X ⊆ crossEdges H (S \ K) K := by
      rw [mem_goodSubsets] at hX
      simpa [E_C, crossEdges_biUnion] using hX.1
    let φ : graphOf E' →g graphOf (g E' X) :=
      SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono (by
        intro e he
        exact Finset.mem_union_left _ (Finset.mem_union_right _ he)))
    have hcompVerts_eq : ∀ C ∈ comps E' (S \ K), X ∩ E_C E' C = ∅ →
        compVerts (g E' X) S (C.map φ) = compVerts E' (S \ K) C := by
      intro C hC hCE
      rcases Finset.mem_image.mp hC with ⟨u, huSK, huC⟩
      have huU : u ∈ compVerts E' (S \ K) C := Finset.mem_filter.mpr ⟨huSK, huC⟩
      have hmap_u : C.map φ = (graphOf (g E' X)).connectedComponentMk u := by
        rw [← huC, SimpleGraph.ConnectedComponent.map_mk]
        rfl
      ext v
      simp only [compVerts, Finset.mem_filter, hmap_u]
      constructor
      · rintro ⟨_, hv⟩
        have hreach : (graphOf (g E' X)).Reachable u v :=
          (SimpleGraph.ConnectedComponent.eq.mp hv).symm
        rcases hreach with ⟨w⟩
        exact Finset.mem_filter.mp (walk_mem_of_cut_isolation hp hE' hX_sub hCE w huU)
      · intro hvU
        have hvU' : v ∈ compVerts E' (S \ K) C := Finset.mem_filter.mpr hvU
        have hvSK : v ∈ S \ K := Finset.filter_subset _ _ hvU'
        refine ⟨Finset.sdiff_subset hvSK, ?_⟩
        have hreachE' : (graphOf E').Reachable u v :=
          SimpleGraph.ConnectedComponent.eq.mp (huC.trans hvU.2.symm)
        exact (SimpleGraph.ConnectedComponent.eq.mpr (hreachE'.map φ)).symm
    symm
    apply Finset.prod_bij (fun C _ => C.map φ)
    · intro C hC
      rw [Finset.mem_filter] at hC
      rcases Finset.mem_image.mp hC.1 with ⟨u, huSK, huC⟩
      have huU : u ∈ compVerts E' (S \ K) C := Finset.mem_filter.mpr ⟨huSK, huC⟩
      have hmap_u : C.map φ = (graphOf (g E' X)).connectedComponentMk u := by
        rw [← huC, SimpleGraph.ConnectedComponent.map_mk]
        rfl
      rw [Finset.mem_erase, hmap_u]
      refine ⟨?_, Finset.mem_image_of_mem _ (Finset.sdiff_subset huSK)⟩
      intro heq
      have hreach : (graphOf (g E' X)).Reachable u a :=
        SimpleGraph.ConnectedComponent.eq.mp heq
      rcases hreach with ⟨w⟩
      have haU := walk_mem_of_cut_isolation hp hE' hX_sub hC.2 w huU
      have haSK := Finset.filter_subset _ _ haU
      exact (Finset.mem_sdiff.mp haSK).2 haK
    · intro C₁ hC₁ C₂ hC₂ heq
      rw [Finset.mem_filter] at hC₁ hC₂
      rcases Finset.mem_image.mp hC₁.1 with ⟨u₁, hu₁, huC₁⟩
      have hu₁_cv : u₁ ∈ compVerts (g E' X) S (C₁.map φ) := by
        rw [hcompVerts_eq C₁ hC₁.1 hC₁.2]
        exact Finset.mem_filter.mpr ⟨hu₁, huC₁⟩
      rw [heq, hcompVerts_eq C₂ hC₂.1 hC₂.2] at hu₁_cv
      exact huC₁.symm.trans (Finset.mem_filter.mp hu₁_cv).2
    · intro D hD
      rw [Finset.mem_erase] at hD
      rcases Finset.mem_image.mp hD.2 with ⟨v, hvS, hvD⟩
      have hv_notK : v ∉ K := by
        intro hvK
        have hp_sub_g : pathEdges p ⊆ g E' X :=
          fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he)
        have hreach : (graphOf (g E' X)).Reachable v a :=
          SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hp_sub_g)
            (pathEdges_reachable (List.mem_toFinset.mp hvK) ha_mem_p)
        exact hD.1 (hvD.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hreach))
      have hvSK : v ∈ S \ K := Finset.mem_sdiff.mpr ⟨hvS, hv_notK⟩
      let C := (graphOf E').connectedComponentMk v
      have hC_mem : C ∈ comps E' (S \ K) := Finset.mem_image_of_mem _ hvSK
      have hCE_empty : X ∩ E_C E' C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inter, mem_crossEdges] at he
        rcases he with ⟨heX, _, u, hu, k, hk, rfl⟩
        have hE'_sub_g : E' ⊆ g E' X :=
          fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he)
        have hp_sub_g : pathEdges p ⊆ g E' X :=
          fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he)
        have hreach₁ : (graphOf (g E' X)).Reachable v u := by
          have hvu : (graphOf E').Reachable v u :=
            SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hu).2.symm
          exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hE'_sub_g) hvu
        have hreach₂ : (graphOf (g E' X)).Reachable u k := by
          apply SimpleGraph.Adj.reachable
          have he_g : s(u, k) ∈ g E' X := Finset.mem_union_right _ heX
          have heH : s(u, k) ∈ H.edgeSet := (mem_crossEdges.mp (hX_sub heX)).1
          rw [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
          exact ⟨he_g, H.ne_of_adj (by simpa using heH)⟩
        have hreach₃ : (graphOf (g E' X)).Reachable k a :=
          SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hp_sub_g)
            (pathEdges_reachable (List.mem_toFinset.mp hk) ha_mem_p)
        exact hD.1 (hvD.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach₁.trans hreach₂).trans hreach₃)))
      refine ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hCE_empty⟩, ?_⟩
      change ((graphOf E').connectedComponentMk v).map φ = D
      rw [SimpleGraph.ConnectedComponent.map_mk]
      exact hvD
    · intro C hC
      rw [Finset.mem_filter] at hC
      rw [hcompVerts_eq C hC.1 hC.2]
  rw [Finset.sum_congr rfl (fun E' hE' => Finset.sum_congr rfl (fun X hX => hterm_eq E' hE' X hX))]
  rw [P]
  apply Finset.sum_congr rfl
  intro E' hE'
  have hdisj_EC : ∀ C₁ ∈ comps E' (S \ K), ∀ C₂ ∈ comps E' (S \ K), C₁ ≠ C₂ →
      Disjoint (E_C E' C₁) (E_C E' C₂) := by
    intro C₁ _ C₂ _ hne
    exact crossEdges_disjoint (compVerts_disjoint hne)
      (Disjoint.mono_left (Finset.filter_subset _ _) disjoint_sdiff_self_left)
      (Disjoint.mono_left (Finset.filter_subset _ _) disjoint_sdiff_self_left)
  rw [sum_goodSubsets_prod (comps E' (S \ K)) (E_C E')
    (fun C => 1 + ∑ v ∈ compVerts E' (S \ K) C, (x - 1 - (degIn H S v : ℝ))) hdisj_EC]
  apply Finset.prod_congr rfl
  intro C _
  have hcard_EC : ((E_C E' C).card : ℝ) = ∑ v ∈ compVerts E' (S \ K) C, (degIn H K v : ℝ) := by
    have hdisj_UK : Disjoint (compVerts E' (S \ K) C) K :=
      Disjoint.mono_left (Finset.filter_subset _ _) disjoint_sdiff_self_left
    rw [show E_C E' C = crossEdges H (compVerts E' (S \ K) C) K from rfl,
      card_crossEdges hdisj_UK]
    push_cast
    rfl
  rw [hcard_EC, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hdeg : (degIn H (S \ K) v : ℝ) + (degIn H K v : ℝ) = (degIn H S v : ℝ) := by
    exact_mod_cast degIn_sdiff_add hKS v
  linarith

open Classical in
lemma sum_forests_erase_comp {H : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) (x : ℝ) :
    ∑ E ∈ forestsIn H S,
      ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
        (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))
    = P H (S.erase u) x := by
  have hp : IsSimplePathIn H S [u] := by
    refine ⟨List.cons_ne_nil u [], List.nodup_singleton u, ?_, List.isChain_singleton u⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    rwa [hv]
  have h := sum_forests_containing_path hp x
  have hfilt : (forestsIn H S).filter (fun E => pathEdges [u] ⊆ E) = forestsIn H S := by
    apply Finset.filter_true_of_mem
    intro E _
    simp [pathEdges]
  have hsdiff : S \ ([u] : List V).toFinset = S.erase u := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  rw [hfilt, hsdiff] at h
  exact h

open Classical in
lemma hasDerivAt_P (H : SimpleGraph V) (S : Finset V) (x : ℝ) :
    HasDerivAt (fun t => P H S t) (∑ u ∈ S, P H (S.erase u) x) x := by
  have hsum : HasDerivAt
      (fun t => ∑ E ∈ forestsIn H S,
        ∏ C ∈ comps E S, (1 + ∑ v ∈ compVerts E S C, (t - 1 - (degIn H S v : ℝ))))
      (∑ E ∈ forestsIn H S,
        ∑ C ∈ comps E S,
          (∏ C' ∈ (comps E S).erase C,
            (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ)))) •
              ((compVerts E S C).card : ℝ)) x := by
    apply HasDerivAt.fun_sum
    intro E _
    have hfun : (fun y : ℝ => ∏ C ∈ comps E S,
          (1 + ∑ v ∈ compVerts E S C, (y - 1 - (degIn H S v : ℝ)))) =
        ∏ C ∈ comps E S, fun y : ℝ =>
          1 + ∑ v ∈ compVerts E S C, (y - 1 - (degIn H S v : ℝ)) := by
      ext t
      exact (Finset.prod_apply t (comps E S)
        (fun C y => 1 + ∑ v ∈ compVerts E S C, (y - 1 - (degIn H S v : ℝ)))).symm
    rw [hfun]
    exact HasDerivAt.finsetProd (u := comps E S) (x := x)
      (f := fun C t => 1 + ∑ v ∈ compVerts E S C, (t - 1 - (degIn H S v : ℝ)))
      (f' := fun C => ((compVerts E S C).card : ℝ)) fun C _ => by
      have hterm : HasDerivAt
          (fun t => ∑ v ∈ compVerts E S C, (t - 1 - (degIn H S v : ℝ)))
          (∑ _v ∈ compVerts E S C, (1 : ℝ)) x := by
        apply HasDerivAt.fun_sum
        intro v _
        exact ((hasDerivAt_id x).sub_const 1).sub_const (degIn H S v : ℝ)
      simpa using hterm.const_add 1
  have heq_deriv :
      (∑ E ∈ forestsIn H S,
        ∑ C ∈ comps E S,
          (∏ C' ∈ (comps E S).erase C,
            (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ)))) •
              ((compVerts E S C).card : ℝ)) =
      ∑ u ∈ S, P H (S.erase u) x := by
    calc (∑ E ∈ forestsIn H S,
          ∑ C ∈ comps E S,
            (∏ C' ∈ (comps E S).erase C,
              (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ)))) •
                ((compVerts E S C).card : ℝ))
        = ∑ E ∈ forestsIn H S,
            ∑ C ∈ comps E S,
              ∑ u ∈ compVerts E S C,
                ∏ C' ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
                  (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ))) := by
            apply Finset.sum_congr rfl
            intro E _
            apply Finset.sum_congr rfl
            intro C _
            rw [smul_eq_mul, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro u hu
            rw [(Finset.mem_filter.mp hu).2]
      _ = ∑ E ∈ forestsIn H S, ∑ u ∈ S,
            ∏ C' ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
              (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ))) := by
            apply Finset.sum_congr rfl
            intro E _
            exact sum_compVerts _
      _ = ∑ u ∈ S, ∑ E ∈ forestsIn H S,
            ∏ C' ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
              (1 + ∑ v ∈ compVerts E S C', (x - 1 - (degIn H S v : ℝ))) := Finset.sum_comm
      _ = ∑ u ∈ S, P H (S.erase u) x := by
            apply Finset.sum_congr rfl
            intro u hu
            exact sum_forests_erase_comp hu x
  simpa only [P, heq_deriv] using hsum

lemma P_eq_path_expansion {H : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) (x : ℝ) :
    P H S x = P H (S.erase u) x +
      ∑ p ∈ simplePathsFrom H S u,
        (x - 1 - (degIn H S (p.getLastD u) : ℝ)) * P H (S \ p.toFinset) x := by
  classical
  have hbi : simplePathsFrom H S u = S.biUnion (simplePathsBetween H S u) := by
    ext p
    simp only [mem_simplePathsFrom, Finset.mem_biUnion, mem_simplePathsBetween]
    constructor
    · rintro ⟨hp, hhead⟩
      have hlast_mem : p.getLast hp.1 ∈ p := List.getLast_mem hp.1
      refine ⟨p.getLast hp.1, hp.2.2.1 _ hlast_mem, hp, hhead, ?_⟩
      rw [List.getLast?_eq_some_iff]
      exact ⟨p.dropLast, (List.dropLast_concat_getLast hp.1).symm⟩
    · rintro ⟨_, _, hp, hhead, _⟩
      exact ⟨hp, hhead⟩
  have hbi_disj : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ →
      Disjoint (simplePathsBetween H S u v₁) (simplePathsBetween H S u v₂) := by
    intro v₁ _ v₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_simplePathsBetween] at hp₁ hp₂
    have h12 : some v₁ = some v₂ := hp₁.2.2.symm.trans hp₂.2.2
    exact hne (Option.some.inj h12)
  have hgetLastD : ∀ {v : V} {p : List V}, p ∈ simplePathsBetween H S u v → p.getLastD u = v := by
    intro v p hp
    rw [mem_simplePathsBetween] at hp
    rw [List.getLast?_eq_some_iff] at hp
    rcases hp.2.2 with ⟨ys, rfl⟩
    simp
  have hhead_eq : ∀ {p : List V} (hp : IsSimplePathIn H S p),
      p ∈ simplePathsFrom H S u → p.head hp.1 = u := by
    intro p hp hmem
    rw [mem_simplePathsFrom] at hmem
    have hh := hmem.2
    rw [List.head?_eq_some_iff] at hh
    rcases hh with ⟨t, ht⟩
    have : (u :: t).head (by simp) = u := rfl
    simp [ht]
  have hP_split : P H S x =
      (∑ E ∈ forestsIn H S,
        ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
          (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))) +
      ∑ E ∈ forestsIn H S,
        (∑ v ∈ compVerts E S ((graphOf E).connectedComponentMk u),
          (x - 1 - (degIn H S v : ℝ))) *
          ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
            (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) := by
    rw [P, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro E _
    have hCu : (graphOf E).connectedComponentMk u ∈ comps E S := Finset.mem_image_of_mem _ hu
    rw [← Finset.mul_prod_erase (comps E S) _ hCu, add_mul, one_mul]
  rw [hP_split, sum_forests_erase_comp hu x]
  congr 1
  have hinner : ∀ E ∈ forestsIn H S,
      (∑ v ∈ compVerts E S ((graphOf E).connectedComponentMk u),
        (x - 1 - (degIn H S v : ℝ))) =
      ∑ p ∈ simplePathsFrom H S u,
        if pathEdges p ⊆ E then (x - 1 - (degIn H S (p.getLastD u) : ℝ)) else 0 := by
    intro E hE
    have h1 : (∑ v ∈ compVerts E S ((graphOf E).connectedComponentMk u),
          (x - 1 - (degIn H S v : ℝ))) =
        ∑ v ∈ S, if (graphOf E).Reachable u v then (x - 1 - (degIn H S v : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext v
        simp only [compVerts, Finset.mem_filter]
        exact and_congr_right fun _ =>
          SimpleGraph.ConnectedComponent.eq.trans reachable_comm
      · intro _ _; rfl
    have h2 : (∑ v ∈ S, if (graphOf E).Reachable u v then (x - 1 - (degIn H S v : ℝ)) else 0) =
        ∑ v ∈ S, ∑ p ∈ simplePathsBetween H S u v,
          if pathEdges p ⊆ E then (x - 1 - (degIn H S (p.getLastD u) : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hreach : (graphOf E).Reachable u v
      · rw [if_pos hreach]
        obtain ⟨p₀, ⟨hp₀_mem, hp₀_sub⟩, hp₀_uniq⟩ :=
          (reachable_iff_existsUnique_pathEdges hE hu).mp hreach
        symm
        calc (∑ p ∈ simplePathsBetween H S u v,
                if pathEdges p ⊆ E then x - 1 - (degIn H S (p.getLastD u) : ℝ) else 0)
            = if pathEdges p₀ ⊆ E then x - 1 - (degIn H S (p₀.getLastD u) : ℝ) else 0 := by
              apply Finset.sum_eq_single p₀
              · intro p hp hpne
                rw [if_neg]
                intro hsub
                exact hpne (hp₀_uniq p ⟨hp, hsub⟩)
              · intro hnot
                exact False.elim (hnot hp₀_mem)
          _ = x - 1 - (degIn H S v : ℝ) := by
              rw [if_pos hp₀_sub, hgetLastD hp₀_mem]
      · rw [if_neg hreach]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        rw [if_neg]
        intro hsub
        rw [mem_simplePathsBetween] at hp
        have ha : u ∈ p := List.mem_of_head? hp.2.1
        have hb : v ∈ p := List.mem_of_getLast? hp.2.2
        exact hreach (SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hsub)
          (pathEdges_reachable ha hb))
    rw [h1, h2, hbi, Finset.sum_biUnion]
    intro v₁ hv₁ v₂ hv₂ hne
    exact hbi_disj v₁ hv₁ v₂ hv₂ hne
  calc ∑ E ∈ forestsIn H S,
        (∑ v ∈ compVerts E S ((graphOf E).connectedComponentMk u),
          (x - 1 - (degIn H S v : ℝ))) *
          ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
            (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))
      = ∑ E ∈ forestsIn H S,
          ∑ p ∈ simplePathsFrom H S u,
            (if pathEdges p ⊆ E then (x - 1 - (degIn H S (p.getLastD u) : ℝ)) else 0) *
              ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
                (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) := by
          apply Finset.sum_congr rfl
          intro E hE
          rw [hinner E hE, Finset.sum_mul]
    _ = ∑ p ∈ simplePathsFrom H S u,
          ∑ E ∈ forestsIn H S,
            (if pathEdges p ⊆ E then (x - 1 - (degIn H S (p.getLastD u) : ℝ)) else 0) *
              ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
                (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) := Finset.sum_comm
    _ = ∑ p ∈ simplePathsFrom H S u,
          (x - 1 - (degIn H S (p.getLastD u) : ℝ)) * P H (S \ p.toFinset) x := by
          apply Finset.sum_congr rfl
          intro p hp_mem
          have hp := (mem_simplePathsFrom.mp hp_mem).1
          have hhead : p.head hp.1 = u := hhead_eq hp hp_mem
          have hite : ∀ E : Finset (Sym2 V),
              (if pathEdges p ⊆ E then (x - 1 - (degIn H S (p.getLastD u) : ℝ)) else 0) *
                ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk u),
                  (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ))) =
              if pathEdges p ⊆ E then
                (x - 1 - (degIn H S (p.getLastD u) : ℝ)) *
                  ∏ C ∈ (comps E S).erase ((graphOf E).connectedComponentMk (p.head hp.1)),
                    (1 + ∑ v ∈ compVerts E S C, (x - 1 - (degIn H S v : ℝ)))
              else 0 := by
            intro E
            by_cases hsub : pathEdges p ⊆ E
            · rw [if_pos hsub, if_pos hsub, hhead]
            · rw [if_neg hsub, if_neg hsub, zero_mul]
          simp_rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          exact sum_forests_containing_path hp x

end Extensions

section RatioBound

noncomputable def tVal (d : ℕ) (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) / 2

lemma tVal_disc_nonneg {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    0 ≤ x ^ 2 - 8 * ((d : ℝ) - 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d : ℝ) + 1) ^ 2 - 8 * ((d : ℝ) - 1) = ((d : ℝ) - 3) ^ 2 := by ring
  nlinarith [sq_nonneg ((d : ℝ) - 3)]

lemma tVal_ge_sub_one {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    (d : ℝ) - 1 ≤ tVal d x := by
  have hd3 : (0 : ℝ) ≤ (d : ℝ) - 3 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : ((d : ℝ) - 3) ^ 2 ≤ x ^ 2 - 8 * ((d : ℝ) - 1) := by nlinarith
  have hsqrt : (d : ℝ) - 3 ≤ Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) := by
    rw [← Real.sqrt_sq hd3]
    exact Real.sqrt_le_sqrt hsq
  rw [tVal]
  linarith

lemma tVal_ge_two {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    2 ≤ tVal d x := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [tVal_ge_sub_one hd hx]

lemma tVal_sq_sub {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    (tVal d x) ^ 2 - x * tVal d x + 2 * ((d : ℝ) - 1) = 0 := by
  have hnn := tVal_disc_nonneg hd hx
  have hsq := Real.sq_sqrt hnn
  rw [tVal]
  have hid : ((x + Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) / 2) ^ 2 -
      x * ((x + Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) / 2) + 2 * ((d : ℝ) - 1) =
      ((Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) ^ 2 - (x ^ 2 - 8 * ((d : ℝ) - 1))) / 4 := by
    ring
  rw [hid, hsq]
  ring

lemma x_eq_tVal_add {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    x = tVal d x + 2 * ((d : ℝ) - 1) / tVal d x := by
  have ht0 : tVal d x ≠ 0 := by linarith [tVal_ge_two hd hx]
  field_simp
  linarith [tVal_sq_sub hd hx]

lemma tVal_at_succ {d : ℕ} (hd : 3 ≤ d) :
    tVal d ((d : ℝ) + 1) = (d : ℝ) - 1 := by
  have hd3 : (0 : ℝ) ≤ (d : ℝ) - 3 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [tVal]
  have h1 : ((d : ℝ) + 1) ^ 2 - 8 * ((d : ℝ) - 1) = ((d : ℝ) - 3) ^ 2 := by ring
  rw [h1, Real.sqrt_sq hd3]
  ring

section GraphN

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def N (H : SimpleGraph V) (d : ℕ) (S : Finset V) (w : V) (x : ℝ) : ℝ :=
  P H (S.erase w) x +
    ∑ p ∈ simplePathsFrom H S w,
      ((d : ℝ) - (degIn H S (p.getLastD w) : ℝ)) * P H (S \ p.toFinset) x

omit [Fintype V] [DecidableEq V] in
lemma degIn_mono {H : SimpleGraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    degIn H S₁ v ≤ degIn H S₂ v := by
  classical
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, hu.2⟩

omit [Fintype V] in
lemma degIn_erase_add_one {H : SimpleGraph V} {S : Finset V} {w v : V}
    (hw : w ∈ S) (hadj : H.Adj w v) :
    degIn H (S.erase w) v + 1 = degIn H S v := by
  classical
  simp only [degIn]
  have hflt : S.filter (H.Adj v) = insert w ((S.erase w).filter (H.Adj v)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hzS, hzv⟩
      by_cases hzw : z = w
      · exact Or.inl hzw
      · exact Or.inr ⟨⟨hzw, hzS⟩, hzv⟩
    · rintro (rfl | ⟨⟨_, hzS⟩, hzv⟩)
      · exact ⟨hw, hadj.symm⟩
      · exact ⟨hzS, hzv⟩
  have hnot : w ∉ (S.erase w).filter (H.Adj v) := by simp
  rw [hflt, Finset.card_insert_of_notMem hnot]

lemma P_sub_N_eq {H : SimpleGraph V} {d : ℕ} {S : Finset V} {w : V} (hw : w ∈ S) (x : ℝ) :
    P H S x - N H d S w x =
      (x - 1 - (d : ℝ)) * ∑ p ∈ simplePathsFrom H S w, P H (S \ p.toFinset) x := by
  rw [P_eq_path_expansion hw x, N, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

open Classical in
lemma sum_paths_split {H : SimpleGraph V} {S : Finset V} {w : V} (hw : w ∈ S) (x : ℝ) :
    ∑ p ∈ simplePathsFrom H S w, P H (S \ p.toFinset) x =
      P H (S.erase w) x +
      ∑ v ∈ S.filter (H.Adj w),
        ∑ p' ∈ simplePathsFrom H (S.erase w) v, P H ((S.erase w) \ p'.toFinset) x := by
  have hw_mem : [w] ∈ simplePathsFrom H S w := by
    rw [mem_simplePathsFrom]
    refine ⟨⟨List.cons_ne_nil w [], List.nodup_singleton w, ?_, List.isChain_singleton w⟩, rfl⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    rwa [hz]
  have hsdiff_w : S \ ([w] : List V).toFinset = S.erase w := by
    ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  rw [← Finset.add_sum_erase _ _ hw_mem, hsdiff_w]
  congr 1
  symm
  rw [← Finset.sum_sigma (s := S.filter (H.Adj w))
    (t := fun v => simplePathsFrom H (S.erase w) v)
    (f := fun q => P H ((S.erase w) \ q.2.toFinset) x)]
  apply Finset.sum_bij (fun q _ => w :: q.2)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter, mem_simplePathsFrom] at hq
    rcases hq with ⟨⟨hvS, hwv⟩, ⟨hq2, hhead⟩⟩
    rw [Finset.mem_erase, mem_simplePathsFrom]
    refine ⟨?_, ⟨List.cons_ne_nil w q.2, ?_, ?_, ?_⟩, rfl⟩
    · intro hcons
      have hnil : q.2 = [] := List.cons.inj hcons |>.2
      exact hq2.1 hnil
    · rw [List.nodup_cons]
      refine ⟨?_, hq2.2.1⟩
      intro hw_in
      exact (Finset.mem_erase.mp (hq2.2.2.1 w hw_in)).1 rfl
    · intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hw
      · exact Finset.mem_of_mem_erase (hq2.2.2.1 z hz')
    · rw [List.head?_eq_some_iff] at hhead
      rcases hhead with ⟨t, ht⟩
      rw [ht, List.isChain_cons_cons]
      refine ⟨hwv, ?_⟩
      rw [← ht]
      exact hq2.2.2.2
  · intro q₁ hq₁ q₂ hq₂ heq
    have h2 : q₁.2 = q₂.2 := (List.cons.inj heq).2
    rw [Finset.mem_sigma, mem_simplePathsFrom] at hq₁ hq₂
    have hh1 : some q₁.1 = some q₂.1 := hq₁.2.2.symm.trans (h2 ▸ hq₂.2.2)
    exact Sigma.ext (Option.some.inj hh1) (heq_of_eq h2)
  · intro p hp
    rw [Finset.mem_erase, mem_simplePathsFrom] at hp
    rcases hp with ⟨hp_ne_w, ⟨⟨hp_ne, hp_nd, hp_S, hp_ch⟩, hp_head⟩⟩
    rw [List.head?_eq_some_iff] at hp_head
    rcases hp_head with ⟨t, rfl⟩
    have ht_ne : t ≠ [] := by
      intro hnil
      subst hnil
      exact hp_ne_w rfl
    obtain ⟨v, t', rfl⟩ := List.exists_cons_of_ne_nil ht_ne
    rw [List.isChain_cons_cons] at hp_ch
    rw [List.nodup_cons] at hp_nd
    have hvS : v ∈ S := hp_S v (by simp)
    refine ⟨⟨v, v :: t'⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_filter, mem_simplePathsFrom]
    refine ⟨⟨hvS, hp_ch.1⟩, ⟨List.cons_ne_nil v t', hp_nd.2, fun z hz => ?_, hp_ch.2⟩, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, hp_S z (List.mem_cons_of_mem w hz)⟩
    intro hzw
    subst hzw
    exact hp_nd.1 hz
  · intro q _
    congr 1
    ext z
    simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase,
      List.mem_toFinset]
    tauto

open Classical in
lemma P_sub_N_recurrence {H : SimpleGraph V} {d : ℕ} {S : Finset V} {w : V}
    (hw : w ∈ S) (x : ℝ) :
    P H S x - N H d S w x =
      (x - 1 - (d : ℝ)) * P H (S.erase w) x +
      ∑ v ∈ S.filter (H.Adj w), (P H (S.erase w) x - N H d (S.erase w) v x) := by
  classical
  rw [P_sub_N_eq hw x, sum_paths_split hw x, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hv_er : v ∈ S.erase w := by
    rw [Finset.mem_filter] at hv
    exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hv.2).symm, hv.1⟩
  rw [P_sub_N_eq hv_er x]

lemma N_ge_mul_P_erase {H : SimpleGraph V} {d : ℕ} {S : Finset V} {w : V} {x : ℝ}
    (hdeg : ∀ v ∈ S, degIn H S v ≤ d) (hx : (d : ℝ) + 1 ≤ x) (hw : w ∈ S) :
    (1 + (d : ℝ) - (degIn H S w : ℝ)) * P H (S.erase w) x ≤ N H d S w x := by
  have hw_mem : [w] ∈ simplePathsFrom H S w := by
    rw [mem_simplePathsFrom]
    refine ⟨⟨List.cons_ne_nil w [], List.nodup_singleton w, ?_, List.isChain_singleton w⟩, rfl⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    rwa [hz]
  have hterm_nn : ∀ p ∈ simplePathsFrom H S w,
      0 ≤ ((d : ℝ) - (degIn H S (p.getLastD w) : ℝ)) * P H (S \ p.toFinset) x := by
    intro p hp
    rw [mem_simplePathsFrom] at hp
    have hlast_mem : p.getLastD w ∈ S := by
      have hp_ne := hp.1.1
      have hl : p.getLastD w = p.getLast hp_ne := by
        have hys : p = p.dropLast ++ [p.getLast hp_ne] := (List.dropLast_concat_getLast hp_ne).symm
        conv_lhs => rw [hys]
        simp
      rw [hl]
      exact hp.1.2.2.1 _ (List.getLast_mem hp_ne)
    have hd1 : (degIn H S (p.getLastD w) : ℝ) ≤ d := by
      exact_mod_cast hdeg _ hlast_mem
    have hPpos : 0 < P H (S \ p.toFinset) x :=
      P_pos (fun v hv => le_trans (degIn_mono Finset.sdiff_subset v) (hdeg v (Finset.sdiff_subset hv))) hx
    exact mul_nonneg (by linarith) hPpos.le
  have hle := Finset.single_le_sum hterm_nn hw_mem
  have hsdiff_w : S \ ([w] : List V).toFinset = S.erase w := by
    ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  have hget : ([w] : List V).getLastD w = w := rfl
  rw [hsdiff_w, hget] at hle
  rw [N]
  linarith

open Classical in
lemma N_lower_bound {H : SimpleGraph V} {d : ℕ} {x : ℝ}
    (hd : 3 ≤ d) (hx : (d : ℝ) + 1 ≤ x) :
    ∀ (S : Finset V), (∀ v ∈ S, degIn H S v ≤ d) → ∀ w ∈ S,
      (1 + (d : ℝ) - (degIn H S w : ℝ)) * P H S x ≤
        (x - 2 * (degIn H S w : ℝ) / tVal d x) * N H d S w x := by
  classical
  have ht2 : 2 ≤ tVal d x := tVal_ge_two hd hx
  have htpos : 0 < tVal d x := by linarith
  have hx_id : x = tVal d x + 2 * ((d : ℝ) - 1) / tVal d x := x_eq_tVal_add hd hx
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hdeg w hw
    have hdeg_er : ∀ z ∈ S.erase w, degIn H (S.erase w) z ≤ d :=
      fun z hz => le_trans (degIn_mono (Finset.erase_subset w S) z) (hdeg z (Finset.mem_of_mem_erase hz))
    have hP_er_nn : 0 ≤ P H (S.erase w) x := (P_pos hdeg_er hx).le
    have hnbr : ∀ v ∈ S.filter (H.Adj w),
        (2 / tVal d x) * P H (S.erase w) x ≤ N H d (S.erase w) v x := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hv_er : v ∈ S.erase w := Finset.mem_erase.mpr ⟨(H.ne_of_adj hv.2).symm, hv.1⟩
      have hss : S.erase w ⊂ S := Finset.erase_ssubset hw
      have hih := ih (S.erase w) hss hdeg_er v hv_er
      have hdeg_v : degIn H (S.erase w) v ≤ d - 1 := by
        have h1 : degIn H (S.erase w) v + 1 = degIn H S v := degIn_erase_add_one hw hv.2
        have h2 : degIn H S v ≤ d := hdeg v hv.1
        omega
      have hmv : (degIn H (S.erase w) v : ℝ) ≤ (d : ℝ) - 1 := by
        have hle : degIn H (S.erase w) v + 1 ≤ d := by omega
        have : (degIn H (S.erase w) v : ℝ) + 1 ≤ d := by exact_mod_cast hle
        linarith
      set mv := (degIn H (S.erase w) v : ℝ)
      set t := tVal d x
      have hxmv_pos : 0 < x - 2 * mv / t := by
        have hdiv : 2 * mv / t ≤ 2 * ((d : ℝ) - 1) / t :=
          div_le_div_of_nonneg_right (by linarith) htpos.le
        rw [hx_id]
        linarith
      have hcoeff : (2 / t) * (x - 2 * mv / t) ≤ 1 + (d : ℝ) - mv := by
        have hdiff : (1 + (d : ℝ) - mv) - (2 / t) * (t + 2 * ((d : ℝ) - 1) / t - 2 * mv / t) =
            ((d : ℝ) - 1 - mv) * (t ^ 2 - 4) / t ^ 2 := by
          field_simp
          ring
        have hsq : 0 ≤ t ^ 2 - 4 := by nlinarith
        have hnonneg : 0 ≤ ((d : ℝ) - 1 - mv) * (t ^ 2 - 4) / t ^ 2 := by
          apply div_nonneg (mul_nonneg (by linarith) hsq) (sq_nonneg t)
        rw [← hx_id] at hdiff
        linarith
      have hmul : (2 / t) * (x - 2 * mv / t) * P H (S.erase w) x ≤
          (x - 2 * mv / t) * N H d (S.erase w) v x := by
        calc (2 / t) * (x - 2 * mv / t) * P H (S.erase w) x
            ≤ (1 + (d : ℝ) - mv) * P H (S.erase w) x :=
              mul_le_mul_of_nonneg_right hcoeff hP_er_nn
          _ ≤ (x - 2 * mv / t) * N H d (S.erase w) v x := hih
      nlinarith
    have hsum_le : ∑ v ∈ S.filter (H.Adj w), (P H (S.erase w) x - N H d (S.erase w) v x) ≤
        (degIn H S w : ℝ) * ((1 - 2 / tVal d x) * P H (S.erase w) x) := by
      have hterm : ∀ v ∈ S.filter (H.Adj w),
          P H (S.erase w) x - N H d (S.erase w) v x ≤ (1 - 2 / tVal d x) * P H (S.erase w) x := by
        intro v hv
        linarith [hnbr v hv]
      calc ∑ v ∈ S.filter (H.Adj w), (P H (S.erase w) x - N H d (S.erase w) v x)
          ≤ ∑ _v ∈ S.filter (H.Adj w), ((1 - 2 / tVal d x) * P H (S.erase w) x) :=
            Finset.sum_le_sum hterm
        _ = (degIn H S w : ℝ) * ((1 - 2 / tVal d x) * P H (S.erase w) x) := by
            rw [Finset.sum_const, nsmul_eq_mul, degIn]
    have hrec : P H S x - N H d S w x ≤
        (x - 1 - (d : ℝ) + (degIn H S w : ℝ) - 2 * (degIn H S w : ℝ) / tVal d x) *
          P H (S.erase w) x := by
      rw [P_sub_N_recurrence hw x]
      have hring : (x - 1 - (d : ℝ)) * P H (S.erase w) x +
          (degIn H S w : ℝ) * ((1 - 2 / tVal d x) * P H (S.erase w) x) =
          (x - 1 - (d : ℝ) + (degIn H S w : ℝ) - 2 * (degIn H S w : ℝ) / tVal d x) *
            P H (S.erase w) x := by ring
      linarith
    set m : ℝ := (degIn H S w : ℝ)
    set c := x - 1 - (d : ℝ) + m - 2 * m / tVal d x
    set a := 1 + (d : ℝ) - m
    have hm_le : m ≤ d := by
      dsimp [m]
      exact_mod_cast hdeg w hw
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hc_nn : 0 ≤ c := by
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      have h12t : 0 ≤ 1 - 2 / tVal d x := by
        rw [sub_nonneg, div_le_one htpos]
        exact ht2
      have hprod : 0 ≤ m * (1 - 2 / tVal d x) := mul_nonneg hm_nn h12t
      have hcid : c = (x - 1 - (d : ℝ)) + m * (1 - 2 / tVal d x) := by dsimp [c]; ring
      rw [hcid]
      linarith
    have hstep1 : a * (P H S x - N H d S w x) ≤ c * (a * P H (S.erase w) x) := by
      calc a * (P H S x - N H d S w x)
          ≤ a * (c * P H (S.erase w) x) := mul_le_mul_of_nonneg_left hrec ha_pos.le
        _ = c * (a * P H (S.erase w) x) := by ring
    have hstep2 : c * (a * P H (S.erase w) x) ≤ c * N H d S w x :=
      mul_le_mul_of_nonneg_left (N_ge_mul_P_erase hdeg hx hw) hc_nn
    have hca : c + a = x - 2 * m / tVal d x := by dsimp [c, a]; ring
    linarith

lemma regular_sum_erase_ge {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d) {x : ℝ} (hx : (d : ℝ) + 1 ≤ x) :
    (n : ℝ) * (tVal d x / ((tVal d x) ^ 2 - 2)) * P G Finset.univ x ≤
      ∑ u : Fin n, P G (Finset.univ.erase u) x := by
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
    intro v _
    rw [degIn_univ, hreg v]
  have ht2 : 2 ≤ tVal d x := tVal_ge_two hd hx
  have htpos : 0 < tVal d x := by linarith
  have hden_pos : 0 < (tVal d x) ^ 2 - 2 := by nlinarith
  have hterm : ∀ u : Fin n,
      (tVal d x / ((tVal d x) ^ 2 - 2)) * P G Finset.univ x ≤ P G (Finset.univ.erase u) x := by
    intro u
    have hlb := N_lower_bound hd hx Finset.univ hdeg u (Finset.mem_univ u)
    have hdu : degIn G Finset.univ u = d := by rw [degIn_univ, hreg u]
    have hN : N G d Finset.univ u x = P G (Finset.univ.erase u) x := by
      rw [N]
      have hzero : ∑ p ∈ simplePathsFrom G Finset.univ u,
          ((d : ℝ) - (degIn G Finset.univ (p.getLastD u) : ℝ)) *
            P G (Finset.univ \ p.toFinset) x = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [degIn_univ, hreg _, sub_self, zero_mul]
      rw [hzero, add_zero]
    rw [hdu, hN] at hlb
    have hcoeff1 : 1 + (d : ℝ) - (d : ℝ) = 1 := by ring
    have hcoeff2 : x - 2 * (d : ℝ) / tVal d x = ((tVal d x) ^ 2 - 2) / tVal d x := by
      have hxid := x_eq_tVal_add hd hx
      field_simp
      linarith [tVal_sq_sub hd hx]
    rw [hcoeff1, one_mul, hcoeff2] at hlb
    have hmul := mul_le_mul_of_nonneg_left hlb (div_nonneg htpos.le hden_pos.le)
    have hcancel : (tVal d x / ((tVal d x) ^ 2 - 2)) * (((tVal d x) ^ 2 - 2) / tVal d x) = 1 := by
      field_simp [htpos.ne', hden_pos.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  calc (n : ℝ) * (tVal d x / ((tVal d x) ^ 2 - 2)) * P G Finset.univ x
      = ∑ _u : Fin n, (tVal d x / ((tVal d x) ^ 2 - 2)) * P G Finset.univ x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ u : Fin n, P G (Finset.univ.erase u) x :=
        Finset.sum_le_sum (fun u _ => hterm u)

end GraphN

end RatioBound

section MainTheorem

noncomputable def gFunc {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (x : ℝ) : ℝ :=
  Real.log (P G Finset.univ x) -
    (n : ℝ) * (((d : ℝ) - 1) * Real.log (tVal d x) -
      ((d : ℝ) / 2 - 1) * Real.log ((tVal d x) ^ 2 - 2))

lemma P_continuous {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (S : Finset V) :
    Continuous (fun x : ℝ => P H S x) := by
  unfold P
  refine continuous_finsetSum _ fun E _ => ?_
  refine continuous_finsetProd _ fun C _ => ?_
  refine continuous_const.add ?_
  refine continuous_finsetSum _ fun v _ => ?_
  exact (continuous_id.sub continuous_const).sub continuous_const

lemma tVal_continuous (d : ℕ) : Continuous (tVal d) := by
  unfold tVal
  refine Continuous.div_const (continuous_id.add ?_) 2
  exact Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)

lemma gFunc_continuousOn {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d) :
    ContinuousOn (gFunc G d) (Set.Ici ((d : ℝ) + 1)) := by
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
    intro v _; rw [degIn_univ, hreg v]
  unfold gFunc
  refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_))
  · refine (P_continuous G Finset.univ).continuousOn.log ?_
    intro x hx
    exact (P_pos hdeg hx).ne'
  · refine ContinuousOn.mul continuousOn_const ((tVal_continuous d).continuousOn.log ?_)
    intro x hx
    have ht2 := tVal_ge_two hd hx
    linarith
  · refine ContinuousOn.mul continuousOn_const ?_
    refine (((tVal_continuous d).pow 2).sub continuous_const).continuousOn.log ?_
    intro x hx
    have ht2 := tVal_ge_two hd hx
    dsimp
    nlinarith

lemma tVal_disc_pos {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 < x) :
    0 < x ^ 2 - 8 * ((d : ℝ) - 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d : ℝ) + 1) ^ 2 - 8 * ((d : ℝ) - 1) = ((d : ℝ) - 3) ^ 2 := by ring
  have h2 : ((d : ℝ) + 1) ^ 2 < x ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((d : ℝ) - 3)]

lemma hasDerivAt_tVal {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : (d : ℝ) + 1 < x) :
    HasDerivAt (tVal d) (tVal d x / Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) x := by
  have hdisc : 0 < x ^ 2 - 8 * ((d : ℝ) - 1) := tVal_disc_pos hd hx
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) := Real.sqrt_pos.mpr hdisc
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 8 * ((d : ℝ) - 1)) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (8 * ((d : ℝ) - 1)))
  have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 - 8 * ((d : ℝ) - 1)))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)))) x := h1.sqrt hdisc.ne'
  have h3 : HasDerivAt (tVal d) ((1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)))) / 2) x :=
    ((hasDerivAt_id x).add h2).div_const 2
  have hval : (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)))) / 2 =
      tVal d x / Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) := by
    rw [tVal]
    field_simp [hsqrt_pos.ne']
    ring
  rwa [hval] at h3

lemma hasDerivAt_gFunc {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d) {x : ℝ} (hx : (d : ℝ) + 1 < x) :
    HasDerivAt (gFunc G d)
      ((∑ u : Fin n, P G (Finset.univ.erase u) x) / P G Finset.univ x -
        (n : ℝ) * (tVal d x / ((tVal d x) ^ 2 - 2))) x := by
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
    intro v _; rw [degIn_univ, hreg v]
  have hPpos := P_pos hdeg hx.le
  have ht2 := tVal_ge_two hd hx.le
  have htpos : 0 < tVal d x := by linarith
  have hden_pos : 0 < (tVal d x) ^ 2 - 2 := by nlinarith
  have hdisc : 0 < x ^ 2 - 8 * ((d : ℝ) - 1) := tVal_disc_pos hd hx
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) := Real.sqrt_pos.mpr hdisc
  have hsqrt_eq : Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) = 2 * tVal d x - x := by
    rw [tVal]; ring
  have ht_deriv := hasDerivAt_tVal hd hx
  have hlogP := (hasDerivAt_P G Finset.univ x).log hPpos.ne'
  have hlogt := ht_deriv.log htpos.ne'
  have hlogt2 : HasDerivAt (fun y => Real.log ((tVal d y) ^ 2 - 2))
      ((2 * (tVal d x) ^ 1 * (tVal d x / Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)))) /
        ((tVal d x) ^ 2 - 2)) x := by
    exact (((ht_deriv.pow 2).sub_const 2)).log hden_pos.ne'
  have hcomb := hlogP.sub ((((hlogt.const_mul ((d : ℝ) - 1)).sub
    (hlogt2.const_mul ((d : ℝ) / 2 - 1)))).const_mul (n : ℝ))
  have halg : ((d : ℝ) - 1) * ((tVal d x / Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) / tVal d x) -
      ((d : ℝ) / 2 - 1) * ((2 * (tVal d x) ^ 1 *
        (tVal d x / Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)))) / ((tVal d x) ^ 2 - 2)) =
      tVal d x / ((tVal d x) ^ 2 - 2) := by
    have hsq := tVal_sq_sub hd hx.le
    rw [hsqrt_eq] at hsqrt_pos ⊢
    have hts : tVal d x * (2 * tVal d x - x) = (tVal d x) ^ 2 - 2 * ((d : ℝ) - 1) := by linarith
    calc ((d : ℝ) - 1) * ((tVal d x / (2 * tVal d x - x)) / tVal d x) -
          ((d : ℝ) / 2 - 1) * ((2 * (tVal d x) ^ 1 *
            (tVal d x / (2 * tVal d x - x))) / ((tVal d x) ^ 2 - 2))
        = ((tVal d x) ^ 2 - 2 * ((d : ℝ) - 1)) /
            ((2 * tVal d x - x) * ((tVal d x) ^ 2 - 2)) := by
          field_simp [htpos.ne', hden_pos.ne', hsqrt_pos.ne']
          ring
      _ = (tVal d x * (2 * tVal d x - x)) / ((2 * tVal d x - x) * ((tVal d x) ^ 2 - 2)) := by
          rw [hts]
      _ = tVal d x / ((tVal d x) ^ 2 - 2) := by
          rw [mul_comm (2 * tVal d x - x), mul_div_mul_right _ _ hsqrt_pos.ne']
  rw [halg] at hcomb
  have hfeq : gFunc G d =
      (fun y => Real.log (P G Finset.univ y)) - fun y =>
        (n : ℝ) * ((fun y => ((d : ℝ) - 1) * Real.log (tVal d y)) -
          fun y => ((d : ℝ) / 2 - 1) * Real.log ((tVal d y) ^ 2 - 2)) y := by
    ext y; rfl
  rw [hfeq]
  exact hcomb

lemma gFunc_monotoneOn {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d) :
    MonotoneOn (gFunc G d) (Set.Ici ((d : ℝ) + 1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (gFunc_continuousOn G hd hreg)
  · rw [interior_Ici]
    intro x hx
    exact (hasDerivAt_gFunc G hd hreg hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hder := hasDerivAt_gFunc G hd hreg hx
    rw [hder.deriv]
    have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
      intro v _; rw [degIn_univ, hreg v]
    have hPpos := P_pos hdeg hx.le
    have hge := regular_sum_erase_ge G hd hreg hx.le
    rw [sub_nonneg]
    exact (le_div_iff₀ hPpos).mpr (by linarith)

lemma gFunc_tendsto_zero {n d : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    Filter.Tendsto (gFunc G d) Filter.atTop (nhds 0) := by
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
    intro v _; rw [degIn_univ, hreg v]
  have hlog_eq : ∀ᶠ x : ℝ in Filter.atTop,
      gFunc G d x =
        Real.log (P G Finset.univ x / x ^ n) -
          (n : ℝ) * (Real.log (tVal d x / x) -
            ((d : ℝ) / 2 - 1) * Real.log (1 - 2 / (tVal d x) ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop ((d : ℝ) + 1)] with x hx
    have hx0 : 0 < x := by
      have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      linarith
    have hPpos := P_pos hdeg hx
    have ht2 := tVal_ge_two hd hx
    have htpos : 0 < tVal d x := by linarith
    have hden_pos : 0 < (tVal d x) ^ 2 - 2 := by nlinarith
    have h12t : 0 < 1 - 2 / (tVal d x) ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos htpos)]
      nlinarith
    unfold gFunc
    have h1 : Real.log (P G Finset.univ x / x ^ n) =
        Real.log (P G Finset.univ x) - (n : ℝ) * Real.log x := by
      rw [Real.log_div hPpos.ne' (pow_ne_zero n hx0.ne'), Real.log_pow]
    have h2 : Real.log (tVal d x / x) = Real.log (tVal d x) - Real.log x :=
      Real.log_div htpos.ne' hx0.ne'
    have h3 : Real.log ((tVal d x) ^ 2 - 2) =
        2 * Real.log (tVal d x) + Real.log (1 - 2 / (tVal d x) ^ 2) := by
      have hmul : (tVal d x) ^ 2 - 2 = (tVal d x) ^ 2 * (1 - 2 / (tVal d x) ^ 2) := by
        field_simp [htpos.ne']
      rw [hmul, Real.log_mul (pow_ne_zero 2 htpos.ne') h12t.ne', Real.log_pow]
      push_cast
      ring
    rw [h1, h2, h3]
    ring
  rw [Filter.tendsto_congr' hlog_eq]
  have hlim1 : Filter.Tendsto (fun x : ℝ => Real.log (P G Finset.univ x / x ^ n))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (P_tendsto_div_pow hn G hreg)
  have ht_div_x : Filter.Tendsto (fun x : ℝ => tVal d x / x) Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ x : ℝ in Filter.atTop,
        tVal d x / x = (1 + Real.sqrt (1 - 8 * ((d : ℝ) - 1) / x ^ 2)) / 2 := by
      filter_upwards [Filter.eventually_ge_atTop ((d : ℝ) + 1)] with x hx
      have hx0 : 0 < x := by
        have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        linarith
      have hdisc : 0 ≤ x ^ 2 - 8 * ((d : ℝ) - 1) := tVal_disc_nonneg hd hx
      have hsqrt_div : Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) / x =
          Real.sqrt (1 - 8 * ((d : ℝ) - 1) / x ^ 2) := by
        calc Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) / x
            = Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) / Real.sqrt (x ^ 2) := by
              rw [Real.sqrt_sq hx0.le]
          _ = Real.sqrt ((x ^ 2 - 8 * ((d : ℝ) - 1)) / x ^ 2) := by
              rw [← Real.sqrt_div hdisc]
          _ = Real.sqrt (1 - 8 * ((d : ℝ) - 1) / x ^ 2) := by
              congr 1
              field_simp [hx0.ne']
      rw [tVal]
      calc ((x + Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1))) / 2) / x
          = (x / x + Real.sqrt (x ^ 2 - 8 * ((d : ℝ) - 1)) / x) / 2 := by ring
        _ = (1 + Real.sqrt (1 - 8 * ((d : ℝ) - 1) / x ^ 2)) / 2 := by
          rw [div_self hx0.ne', hsqrt_div]
    rw [Filter.tendsto_congr' heq]
    have hpow2 : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hdiv : Filter.Tendsto (fun x : ℝ => 1 - 8 * ((d : ℝ) - 1) / x ^ 2)
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow2)
    have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (1 - 8 * ((d : ℝ) - 1) / x ^ 2))
        Filter.atTop (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp (by simpa using hdiv)
    simpa [Real.sqrt_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt).div_const 2
  have hlim2 : Filter.Tendsto (fun x : ℝ => Real.log (tVal d x / x)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ht_div_x
  have ht_atTop : Filter.Tendsto (tVal d) Filter.atTop Filter.atTop := by
    have hx2 : Filter.Tendsto (fun x : ℝ => x / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hx2
    filter_upwards [Filter.eventually_ge_atTop ((d : ℝ) + 1)] with x hx
    rw [tVal]
    have hnn := Real.sqrt_nonneg (x ^ 2 - 8 * ((d : ℝ) - 1))
    linarith
  have hlim3 : Filter.Tendsto (fun x : ℝ => Real.log (1 - 2 / (tVal d x) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht2_atTop : Filter.Tendsto (fun x : ℝ => (tVal d x) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_atTop
    have h12 : Filter.Tendsto (fun x : ℝ => 1 - 2 / (tVal d x) ^ 2) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht2_atTop)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h12
  have hcomb : Filter.Tendsto
      (fun x : ℝ => Real.log (P G Finset.univ x / x ^ n) -
        (n : ℝ) * (Real.log (tVal d x / x) -
          ((d : ℝ) / 2 - 1) * Real.log (1 - 2 / (tVal d x) ^ 2)))
      Filter.atTop (nhds (0 - (n : ℝ) * (0 - ((d : ℝ) / 2 - 1) * 0))) :=
    hlim1.sub (tendsto_const_nhds.mul (hlim2.sub (tendsto_const_nhds.mul hlim3)))
  simpa using hcomb

end MainTheorem

end OMA.Proof_2105_06801

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06801.main := by
  intro d hd n hn G _ hreg
  open OMA.Proof_2105_06801 in
  have hmono := gFunc_monotoneOn G hd hreg
  have htend := gFunc_tendsto_zero hd hn G hreg
  have hle_ev : ∀ᶠ x : ℝ in Filter.atTop, gFunc G d ((d : ℝ) + 1) ≤ gFunc G d x := by
    filter_upwards [Filter.eventually_ge_atTop ((d : ℝ) + 1)] with x hx
    exact hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hg_le : gFunc G d ((d : ℝ) + 1) ≤ 0 := ge_of_tendsto htend hle_ev
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ v ≤ d := by
    intro v _; rw [degIn_univ, hreg v]
  have hF_pos : (0 : ℝ) < (OMA.S_arxiv_2105_06801.F G : ℝ) := by
    rw [← P_eq_F_of_regular G hreg]
    exact P_pos hdeg le_rfl
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 2 * d - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_succ : tVal d ((d : ℝ) + 1) = (d : ℝ) - 1 := tVal_at_succ hd
  have hsq_eq : ((d : ℝ) - 1) ^ 2 - 2 = (d : ℝ) ^ 2 - 2 * d - 1 := by ring
  unfold gFunc at hg_le
  rw [P_eq_F_of_regular G hreg, ht_succ, hsq_eq] at hg_le
  have hlog_le : Real.log (OMA.S_arxiv_2105_06801.F G : ℝ) * (1 / (n : ℝ)) ≤
      ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) -
        ((d : ℝ) / 2 - 1) * Real.log ((d : ℝ) ^ 2 - 2 * d - 1) := by
    rw [mul_one_div, div_le_iff₀ hn_pos]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sub, mul_comm ((d : ℝ) - 1), mul_comm ((d : ℝ) / 2 - 1),
    ← Real.rpow_def_of_pos hF_pos,
    ← Real.rpow_def_of_pos hd1_pos, ← Real.rpow_def_of_pos hd2_pos] at hexp
  exact hexp
