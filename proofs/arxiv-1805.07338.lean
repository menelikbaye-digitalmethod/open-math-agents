import OMAStatements.S_arxiv_1805_07338

-- Disproof of OMA.S_arxiv_1805_07338.main (degree conditions for embedding trees).
-- Counterexample with k = 30, n = 65:
-- Host graph G is a universal vertex (64) joined to the 8x8 Rook graph on Fin 64
-- (14-regular of diameter 2), giving minDegree G = 15 >= 30/2 and maxDegree G = 64 >= 60.
-- Tree T on 31 vertices consists of a central vertex 0 adjacent to 1 and 2, with 14 leaves
-- attached to 1 and 14 leaves attached to 2. Any embedding must saturate the neighborhoods
-- of f 1 and f 2, forcing f 0 = 64 and a collision at either an edge or a common neighbor
-- of f 1 and f 2 in the Rook graph.

namespace OMA.Arxiv180507338Disproof

def GAdj (u v : Fin 65) : Prop :=
  u ≠ v ∧ (u.val = 64 ∨ v.val = 64 ∨ u.val / 8 = v.val / 8 ∨ u.val % 8 = v.val % 8)

instance : DecidableRel GAdj := fun u v => by
  unfold GAdj
  infer_instance

def G : SimpleGraph (Fin 65) where
  Adj := GAdj
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (GAdj u v))

def w : Fin 65 := ⟨64, by omega⟩

lemma G_neighborFinset_w : G.neighborFinset w = Finset.univ.erase w := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, G, GAdj]
  constructor
  · intro h
    exact h.1.symm
  · intro h
    exact ⟨h.symm, Or.inl rfl⟩

lemma G_degree_w : G.degree w = 64 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, G_neighborFinset_w,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]

lemma G_degree_lt (x : Fin 65) (hx : x.val < 64) : G.degree x = 15 := by
  let rowSet : Finset (Fin 65) :=
    (Finset.univ.erase (⟨x.val % 8, by omega⟩ : Fin 8)).image
      (fun c : Fin 8 => (⟨8 * (x.val / 8) + c.val, by omega⟩ : Fin 65))
  let colSet : Finset (Fin 65) :=
    (Finset.univ.erase (⟨x.val / 8, by omega⟩ : Fin 8)).image
      (fun r : Fin 8 => (⟨8 * r.val + x.val % 8, by omega⟩ : Fin 65))
  have hnb : G.neighborFinset x = insert w (rowSet ∪ colSet) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, rowSet, colSet, G, GAdj]
    constructor
    · rintro ⟨hne, h⟩
      have hne' : x.val ≠ v.val := fun heq => hne (Fin.ext heq)
      by_cases hv64 : v.val = 64
      · exact Or.inl (Fin.ext (by dsimp [w]; exact hv64))
      · rcases h with h | h | h | h
        · omega
        · omega
        · right
          left
          refine ⟨⟨v.val % 8, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          intro hc
          have hc' : v.val % 8 = x.val % 8 := congrArg Fin.val hc
          omega
        · right
          right
          refine ⟨⟨v.val / 8, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          intro hr
          have hr' : v.val / 8 = x.val / 8 := congrArg Fin.val hr
          omega
    · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [w] at this; omega, Or.inr (Or.inl rfl)⟩
      · have hc' : c.val ≠ x.val % 8 := fun heq => hc (Fin.ext heq)
        refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
        have hv : x.val = 8 * (x.val / 8) + c.val := congrArg Fin.val h
        omega
      · have hr' : r.val ≠ x.val / 8 := fun heq => hr (Fin.ext heq)
        refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inr (by dsimp; omega)))⟩
        have hv : x.val = 8 * r.val + x.val % 8 := congrArg Fin.val h
        omega
  have hrow_card : rowSet.card = 7 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · intro a b hab
      have hv : 8 * (x.val / 8) + a.val = 8 * (x.val / 8) + b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
  have hcol_card : colSet.card = 7 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · intro a b hab
      have hv : 8 * a.val + x.val % 8 = 8 * b.val + x.val % 8 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  have hdisj : Disjoint rowSet colSet := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, rowSet, colSet] at hv1 hv2
    rcases hv1 with ⟨c, hc, rfl⟩
    rcases hv2 with ⟨r, hr, hEq⟩
    have hv : 8 * r.val + x.val % 8 = 8 * (x.val / 8) + c.val := congrArg Fin.val hEq
    have hc' : c.val ≠ x.val % 8 := fun heq => hc (Fin.ext heq)
    omega
  have hw_not_mem : w ∉ rowSet ∪ colSet := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      rowSet, colSet, w]
    rintro (⟨c, _, hEq⟩ | ⟨r, _, hEq⟩)
    · have hv : 8 * (x.val / 8) + c.val = 64 := congrArg Fin.val hEq
      omega
    · have hv : 8 * r.val + x.val % 8 = 64 := congrArg Fin.val hEq
      omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem hw_not_mem, Finset.card_union_of_disjoint hdisj,
    hrow_card, hcol_card]

lemma G_minDegree : 30 ≤ 2 * G.minDegree := by
  have hmin : 15 ≤ G.minDegree := by
    apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro v
    by_cases hv : v.val < 64
    · rw [G_degree_lt v hv]
    · have hvw : v = w := Fin.ext (by simp [w]; omega)
      rw [hvw, G_degree_w]
      omega
  omega

lemma G_maxDegree : 2 * 30 ≤ G.maxDegree := by
  have hmax : G.degree w ≤ G.maxDegree := G.degree_le_maxDegree w
  rw [G_degree_w] at hmax
  omega

def TAdj (u v : Fin 31) : Prop :=
  (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
  (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
  (u.val = 1 ∧ 3 ≤ v.val ∧ v.val ≤ 16) ∨
  (v.val = 1 ∧ 3 ≤ u.val ∧ u.val ≤ 16) ∨
  (u.val = 2 ∧ 17 ≤ v.val ∧ v.val ≤ 30) ∨
  (v.val = 2 ∧ 17 ≤ u.val ∧ u.val ≤ 30)

instance : DecidableRel TAdj := fun u v => by
  unfold TAdj
  infer_instance

def T : SimpleGraph (Fin 31) where
  Adj := TAdj
  symm := ⟨by
    intro u v h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨by
    intro u h
    simp only [TAdj] at h
    omega⟩

instance : DecidableRel T.Adj := fun u v => inferInstanceAs (Decidable (TAdj u v))

lemma T_reachable_zero (u : Fin 31) : T.Reachable u 0 := by
  by_cases h0 : u.val = 0
  · have hu : u = 0 := Fin.ext h0
    subst hu
    exact SimpleGraph.Reachable.refl 0
  · by_cases h1 : u.val = 1
    · have hu : u = 1 := Fin.ext h1
      subst hu
      exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · by_cases h2 : u.val = 2
      · have hu : u = 2 := Fin.ext h2
        subst hu
        exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · by_cases h16 : u.val ≤ 16
        · have hadj1 : T.Adj u 1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
          have hadj0 : T.Adj 1 0 := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          exact hadj1.reachable.trans hadj0.reachable
        · have hadj2 : T.Adj u 2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))))
          have hadj0 : T.Adj 2 0 := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          exact hadj2.reachable.trans hadj0.reachable

lemma T_connected : T.Connected := by
  refine ⟨fun u v => (T_reachable_zero u).trans (T_reachable_zero v).symm⟩

lemma T_two_nbrs_lt3 {x a b : Fin 31} (hab : a ≠ b) (h1 : T.Adj x a) (h2 : T.Adj x b) :
    x.val < 3 := by
  have hab' : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
  simp only [T, TAdj] at h1 h2
  omega

lemma T_no_triangle {a b c : Fin 31} (h1 : T.Adj a b) (h2 : T.Adj b c) (h3 : T.Adj c a) :
    False := by
  simp only [T, TAdj] at h1 h2 h3
  omega

lemma T_acyclic : T.IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hv0 : (p.getVert 0).val < 3 := by
    rw [SimpleGraph.Walk.getVert_zero]
    exact T_two_nbrs_lt3 hp.snd_ne_penultimate
      (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm
  have hvi : ∀ i, 1 ≤ i → i ≤ p.length - 1 → (p.getVert i).val < 3 := by
    intro i hi1 hi2
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) :=
      hp.getVert_sub_one_ne_getVert_add_one (by omega)
    have ha1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at hstep
      exact hstep.symm
    have ha2 : T.Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (i := i) (by omega)
    exact T_two_nbrs_lt3 hne ha1 ha2
  have hv1 : (p.getVert 1).val < 3 := hvi 1 (by omega) (by omega)
  have hv2 : (p.getVert 2).val < 3 := hvi 2 (by omega) (by omega)
  by_cases hlen4 : 4 ≤ p.length
  · have hv3 : (p.getVert 3).val < 3 := hvi 3 (by omega) (by omega)
    have hinj := hp.getVert_injOn'
    have h01 : (p.getVert 0).val ≠ (p.getVert 1).val := fun h => by
      have := hinj (show 0 ≤ p.length - 1 by omega) (show 1 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    have h02 : (p.getVert 0).val ≠ (p.getVert 2).val := fun h => by
      have := hinj (show 0 ≤ p.length - 1 by omega) (show 2 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    have h03 : (p.getVert 0).val ≠ (p.getVert 3).val := fun h => by
      have := hinj (show 0 ≤ p.length - 1 by omega) (show 3 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    have h12 : (p.getVert 1).val ≠ (p.getVert 2).val := fun h => by
      have := hinj (show 1 ≤ p.length - 1 by omega) (show 2 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    have h13 : (p.getVert 1).val ≠ (p.getVert 3).val := fun h => by
      have := hinj (show 1 ≤ p.length - 1 by omega) (show 3 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    have h23 : (p.getVert 2).val ≠ (p.getVert 3).val := fun h => by
      have := hinj (show 2 ≤ p.length - 1 by omega) (show 3 ≤ p.length - 1 by omega) (Fin.ext h)
      omega
    omega
  · have hlen3 : p.length = 3 := by omega
    have ha01 : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (i := 0) (by omega)
    have ha12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
    have ha23 : T.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (i := 2) (by omega)
    have h30 : p.getVert 3 = p.getVert 0 := by
      rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rw [h30] at ha23
    exact T_no_triangle ha01 ha12 ha23

lemma T_isTree : T.IsTree := ⟨T_connected, T_acyclic⟩

lemma T_card_nbr1 : (T.neighborFinset 1).card = 15 := by decide

lemma T_card_nbr2 : (T.neighborFinset 2).card = 15 := by decide

lemma T_not_adj_12 : ¬ T.Adj 1 2 := by decide

lemma T_common_nbr_12 {b : Fin 31} (h1 : T.Adj 1 b) (h2 : T.Adj 2 b) : b = 0 := by
  simp only [T, TAdj] at h1 h2
  exact Fin.ext (by omega)

lemma image_nbr_eq {f : Fin 31 → Fin 65} (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T.Adj u v → G.Adj (f u) (f v))
    {a : Fin 31} (hcard : (T.neighborFinset a).card = 15) (hfa : (f a).val < 64) :
    (T.neighborFinset a).image f = G.neighborFinset (f a) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hb ⊢
    exact hf_adj a b hb
  · rw [Finset.card_image_of_injective _ hf_inj, hcard,
      SimpleGraph.card_neighborFinset_eq_degree, G_degree_lt (f a) hfa]

lemma exists_preimage_of_GAdj {f : Fin 31 → Fin 65} (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T.Adj u v → G.Adj (f u) (f v))
    {a : Fin 31} (hcard : (T.neighborFinset a).card = 15) (hfa : (f a).val < 64)
    {y : Fin 65} (hy : G.Adj (f a) y) :
    ∃ b : Fin 31, T.Adj a b ∧ f b = y := by
  have hmem : y ∈ (T.neighborFinset a).image f := by
    rw [image_nbr_eq hf_inj hf_adj hcard hfa, SimpleGraph.mem_neighborFinset]
    exact hy
  rcases Finset.mem_image.1 hmem with ⟨b, hb, rfl⟩
  exact ⟨b, (SimpleGraph.mem_neighborFinset T a b).1 hb, rfl⟩

lemma no_embedding (f : Fin 31 → Fin 65) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T.Adj u v → G.Adj (f u) (f v)) : False := by
  have h12_ne : f 1 ≠ f 2 := fun h => by
    have := hf_inj h
    exact (by decide : (1 : Fin 31) ≠ 2) this
  by_cases h1w : f 1 = w
  · have h2lt : (f 2).val < 64 := by
      have : f 2 ≠ w := fun h => h12_ne (h1w.trans h.symm)
      have : (f 2).val ≠ 64 := fun h => this (Fin.ext h)
      omega
    have hadj : G.Adj (f 2) w := ⟨fun h => by have := congrArg Fin.val h; simp [w] at this; omega,
      Or.inr (Or.inl rfl)⟩
    obtain ⟨b, hb, hfb⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr2 h2lt hadj
    have hb1 : b = 1 := hf_inj (hfb.trans h1w.symm)
    subst hb1
    exact T_not_adj_12 hb.symm
  · have h1lt : (f 1).val < 64 := by
      have : (f 1).val ≠ 64 := fun h => h1w (Fin.ext h)
      omega
    by_cases h2w : f 2 = w
    · have hadj : G.Adj (f 1) w := ⟨fun h => by have := congrArg Fin.val h; simp [w] at this; omega,
        Or.inr (Or.inl rfl)⟩
      obtain ⟨b, hb, hfb⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr1 h1lt hadj
      have hb2 : b = 2 := hf_inj (hfb.trans h2w.symm)
      subst hb2
      exact T_not_adj_12 hb
    · have h2lt : (f 2).val < 64 := by
        have : (f 2).val ≠ 64 := fun h => h2w (Fin.ext h)
        omega
      -- Both f 1 and f 2 are adjacent to w, so their unique common neighbor 0 must map to w.
      have h1_to_w : G.Adj (f 1) w := ⟨fun h => by have := congrArg Fin.val h; simp [w] at this; omega,
        Or.inr (Or.inl rfl)⟩
      have h2_to_w : G.Adj (f 2) w := ⟨fun h => by have := congrArg Fin.val h; simp [w] at this; omega,
        Or.inr (Or.inl rfl)⟩
      obtain ⟨b1, hb1, hfb1⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr1 h1lt h1_to_w
      obtain ⟨b2, hb2, hfb2⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr2 h2lt h2_to_w
      have hb_eq : b1 = b2 := hf_inj (hfb1.trans hfb2.symm)
      subst hb_eq
      have hb0 : b1 = 0 := T_common_nbr_12 hb1 hb2
      subst hb0
      have hf0 : f 0 = w := hfb1
      -- Now f 1 and f 2 are distinct vertices of the 8x8 Rook graph (diameter 2).
      by_cases hrc : (f 1).val / 8 = (f 2).val / 8 ∨ (f 1).val % 8 = (f 2).val % 8
      · have hadj12 : G.Adj (f 1) (f 2) := ⟨h12_ne, Or.inr (Or.inr hrc)⟩
        obtain ⟨b, hb, hfb⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr1 h1lt hadj12
        have hb2' : b = 2 := hf_inj hfb
        subst hb2'
        exact T_not_adj_12 hb
      · push Not at hrc
        let z : Fin 65 := ⟨8 * ((f 1).val / 8) + (f 2).val % 8, by omega⟩
        have hz_lt : z.val < 64 := by dsimp [z]; omega
        have hz1 : G.Adj (f 1) z := by
          refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl (by dsimp [z]; omega)))⟩
          have hv : (f 1).val = 8 * ((f 1).val / 8) + (f 2).val % 8 := congrArg Fin.val h
          omega
        have hz2 : G.Adj (f 2) z := by
          refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inr (by dsimp [z]; omega)))⟩
          have hv : (f 2).val = 8 * ((f 1).val / 8) + (f 2).val % 8 := congrArg Fin.val h
          omega
        obtain ⟨c1, hc1, hfc1⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr1 h1lt hz1
        obtain ⟨c2, hc2, hfc2⟩ := exists_preimage_of_GAdj hf_inj hf_adj T_card_nbr2 h2lt hz2
        have hc_eq : c1 = c2 := hf_inj (hfc1.trans hfc2.symm)
        subst hc_eq
        have hc0 : c1 = 0 := T_common_nbr_12 hc1 hc2
        subst hc0
        have hzw : z = w := hfc1.symm.trans hf0
        have hval : z.val = 64 := congrArg Fin.val hzw
        omega

end OMA.Arxiv180507338Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_07338.main) := by
  intro h
  obtain ⟨f, hf_inj, hf_adj⟩ :=
    h 30 65 (by omega)
      OMA.Arxiv180507338Disproof.G
      OMA.Arxiv180507338Disproof.G_minDegree
      OMA.Arxiv180507338Disproof.G_maxDegree
      OMA.Arxiv180507338Disproof.T
      OMA.Arxiv180507338Disproof.T_isTree
  exact OMA.Arxiv180507338Disproof.no_embedding f hf_inj hf_adj
