import FormalConjectures.ErdosProblems.«762»

namespace Erdos762

universe u

theorem ramsey (a b : ℕ) : ∃ R : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (s : Finset V),
    R ≤ s.card →
    (∃ t ⊆ s, t.card = a ∧ G.IsClique (t : Set V)) ∨
    (∃ t ⊆ s, t.card = b ∧ (t : Set V).Pairwise fun u v => ¬ G.Adj u v) := by
  classical
  induction a generalizing b with
  | zero => exact ⟨0, fun V G s _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
  | succ a iha =>
    induction b with
    | zero => exact ⟨0, fun V G s _ => Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
    | succ b ihb =>
      obtain ⟨R1, h1⟩ := iha (b + 1)
      obtain ⟨R2, h2⟩ := ihb
      refine ⟨R1 + R2 + 1, fun V G s hs => ?_⟩
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      set N := (s.erase v).filter (fun x => G.Adj v x) with hN
      set M := (s.erase v).filter (fun x => ¬ G.Adj v x) with hM
      have hcard : N.card + M.card = s.card - 1 := by
        rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hNs : N ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hMs : M ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hvN : v ∉ N := fun h => Finset.notMem_erase v s (Finset.mem_of_mem_filter _ h)
      have hvM : v ∉ M := fun h => Finset.notMem_erase v s (Finset.mem_of_mem_filter _ h)
      rcases Nat.lt_or_ge N.card R1 with hlt | hge
      · have hM2 : R2 ≤ M.card := by omega
        rcases h2 V G M hM2 with ⟨t, htM, htc, htcl⟩ | ⟨t, htM, htc, hti⟩
        · exact Or.inl ⟨t, htM.trans hMs, htc, htcl⟩
        · refine Or.inr ⟨insert v t, ?_, ?_, ?_⟩
          · exact Finset.insert_subset hv (htM.trans hMs)
          · rw [Finset.card_insert_of_notMem (fun h => hvM (htM h)), htc]
          · rw [Finset.coe_insert]
            refine hti.insert fun x hx _ => ?_
            have hx' := (Finset.mem_filter.1 (htM hx)).2
            exact ⟨hx', fun h => hx' h.symm⟩
      · rcases h1 V G N hge with ⟨t, htN, htc, htcl⟩ | ⟨t, htN, htc, hti⟩
        · refine Or.inl ⟨insert v t, ?_, ?_, ?_⟩
          · exact Finset.insert_subset hv (htN.trans hNs)
          · rw [Finset.card_insert_of_notMem (fun h => hvN (htN h)), htc]
          · rw [Finset.coe_insert]
            exact htcl.insert fun x hx _ => (Finset.mem_filter.1 (htN hx)).2
        · exact Or.inr ⟨t, htN.trans hNs, htc, hti⟩

lemma color_finset {V : Type u} (G : SimpleGraph V) (n R : ℕ) (hn : 0 < n)
    (hR : ∀ s : Finset V, R ≤ s.card →
      ∃ t ⊆ s, t.card = n ∧ (t : Set V).Pairwise fun u v => ¬ G.Adj u v) :
    ∀ (k : ℕ) (s : Finset V), s.card = k →
      ∃ c : V → ℕ, (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) ∧
        ∀ v ∈ s, c v < s.card / n + R := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    rcases Nat.lt_or_ge s.card R with hlt | hge
    · refine ⟨fun v => if h : v ∈ s then (s.equivFin ⟨v, h⟩ : ℕ) else 0, ?_, ?_⟩
      · intro u hu v hv hadj heq
        simp only [dif_pos hu, dif_pos hv] at heq
        have := s.equivFin.injective (Fin.ext heq)
        exact G.ne_of_adj hadj (congrArg Subtype.val this)
      · intro v hv
        simp only [dif_pos hv]
        have h1 := (s.equivFin ⟨v, hv⟩).isLt
        exact lt_of_lt_of_le (lt_trans h1 hlt) (Nat.le_add_left _ _)
    · obtain ⟨t, hts, htc, hti⟩ := hR s hge
      have hcard : (s \ t).card = s.card - n := by
        rw [Finset.card_sdiff_of_subset hts, htc]
      have hnle : n ≤ s.card := htc ▸ Finset.card_le_card hts
      obtain ⟨c', hc1, hc2⟩ := ih (s \ t).card (by omega) (s \ t) rfl
      refine ⟨fun v => if v ∈ t then (s \ t).card / n + R else c' v, ?_, ?_⟩
      · intro u hu v hv hadj heq
        by_cases hut : u ∈ t <;> by_cases hvt : v ∈ t
        · exact hti hut hvt (G.ne_of_adj hadj) hadj
        · simp only [if_pos hut, if_neg hvt] at heq
          have := hc2 v (Finset.mem_sdiff.2 ⟨hv, hvt⟩)
          omega
        · simp only [if_neg hut, if_pos hvt] at heq
          have := hc2 u (Finset.mem_sdiff.2 ⟨hu, hut⟩)
          omega
        · simp only [if_neg hut, if_neg hvt] at heq
          exact hc1 u (Finset.mem_sdiff.2 ⟨hu, hut⟩) v (Finset.mem_sdiff.2 ⟨hv, hvt⟩) hadj heq
      · intro v hv
        have hdiv : s.card / n = (s \ t).card / n + 1 := by
          have h1 : s.card = (s \ t).card + n := by omega
          rw [h1, Nat.add_div_right _ hn]
        by_cases hvt : v ∈ t
        · simp only [if_pos hvt]
          omega
        · simp only [if_neg hvt]
          have := hc2 v (Finset.mem_sdiff.2 ⟨hv, hvt⟩)
          omega

theorem solution (n : ℕ) (hn : 2 < n) :
    ∃ f : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree n → G.chromaticNumber ≤ G.cochromaticNumber + f := by
  classical
  obtain ⟨R, hR⟩ := ramsey n n
  refine ⟨R, fun V _ G hG => ?_⟩
  have key : ∀ z : ℕ, G.Cocolorable z → G.chromaticNumber ≤ (z : ℕ∞) + R := by
    intro z hz
    obtain ⟨col, hcol⟩ := hz
    set K : Finset (Fin z) := Finset.univ.filter (fun i => G.induce {v | col v = i} ≠ ⊥) with hK
    have hindep : ∀ u v, col u = col v → col u ∉ K → ¬ G.Adj u v := by
      intro u v huv hu hadj
      have hbot : G.induce {w | col w = col u} = ⊥ := by
        by_contra h
        exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h1 : (G.induce {w | col w = col u}).Adj ⟨u, rfl⟩ ⟨v, huv.symm⟩ := hadj
      rw [hbot] at h1
      exact h1
    have hclique : ∀ u v, col u = col v → col u ∈ K → u ≠ v → G.Adj u v := by
      intro u v huv hu hne
      have htop : G.induce {w | col w = col u} = ⊤ := by
        rcases hcol (col u) with h | h
        · exact absurd h (Finset.mem_filter.1 hu).2
        · exact h
      have h1 : (G.induce {w | col w = col u}).Adj ⟨u, rfl⟩ ⟨v, huv.symm⟩ := by
        rw [htop, SimpleGraph.top_adj]
        intro h
        exact hne (congrArg Subtype.val h)
      exact h1
    have hsize : ∀ i ∈ K, (Finset.univ.filter (fun v => col v = i)).card < n := by
      intro i hi
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hge
      refine hG t ⟨?_, htc⟩
      intro u hu v hv hne
      have hu' := (Finset.mem_filter.1 (ht hu)).2
      have hv' := (Finset.mem_filter.1 (ht hv)).2
      exact hclique u v (hu'.trans hv'.symm) (by rw [hu']; exact hi) hne
    set W : Finset V := Finset.univ.filter (fun v => col v ∈ K) with hW
    have hWcard : W.card ≤ n * K.card := by
      have hsub : W ⊆ K.biUnion (fun i => Finset.univ.filter (fun v => col v = i)) := by
        intro v hv
        exact Finset.mem_biUnion.2 ⟨col v, (Finset.mem_filter.1 hv).2,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      calc W.card ≤ (K.biUnion (fun i => Finset.univ.filter (fun v => col v = i))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i ∈ K, (Finset.univ.filter (fun v => col v = i)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ K, n := Finset.sum_le_sum fun i hi => (hsize i hi).le
        _ = n * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hWdiv : W.card / n ≤ K.card := Nat.div_le_of_le_mul hWcard
    have hRn : ∀ s : Finset V, R ≤ s.card →
        ∃ t ⊆ s, t.card = n ∧ (t : Set V).Pairwise fun u v => ¬ G.Adj u v := by
      intro s hs
      rcases hR V G s hs with ⟨t, hts, htc, hcl⟩ | h
      · exact absurd ⟨hcl, htc⟩ (hG t)
      · exact h
    obtain ⟨c, hc1, hc2⟩ := color_finset G n R (by omega) hRn W.card W rfl
    have hc3 : ∀ v ∈ W, c v < K.card + R := fun v hv => by
      have := hc2 v hv
      omega
    have hmemW : ∀ v, col v ∈ K → v ∈ W := fun v h =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    let fcol : V → {i : Fin z // i ∉ K} ⊕ Fin (K.card + R) := fun v =>
      if h : col v ∈ K then Sum.inr ⟨c v, hc3 v (hmemW v h)⟩ else Sum.inl ⟨col v, h⟩
    have hvalid : ∀ u v, G.Adj u v → fcol u ≠ fcol v := by
      intro u v hadj heq
      by_cases hu : col u ∈ K <;> by_cases hv : col v ∈ K
      · simp only [fcol, dif_pos hu, dif_pos hv, Sum.inr.injEq, Fin.mk.injEq] at heq
        exact hc1 u (hmemW u hu) v (hmemW v hv) hadj heq
      · simp [fcol, dif_pos hu, dif_neg hv] at heq
      · simp [fcol, dif_neg hu, dif_pos hv] at heq
      · simp only [fcol, dif_neg hu, dif_neg hv, Sum.inl.injEq, Subtype.mk.injEq] at heq
        exact hindep u v heq hu hadj
    have hcolorable := (SimpleGraph.Coloring.mk fcol (fun {u v} h => hvalid u v h)).colorable
    have h1 : Fintype.card {i : Fin z // i ∉ K} = z - K.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have h2 : K.card ≤ z := by simpa using Finset.card_le_univ K
    have hcard : Fintype.card ({i : Fin z // i ∉ K} ⊕ Fin (K.card + R)) = z + R := by
      rw [Fintype.card_sum, h1, Fintype.card_fin]
      omega
    rw [hcard] at hcolorable
    have := hcolorable.chromaticNumber_le
    exact_mod_cast this
  rcases eq_or_ne G.cochromaticNumber ⊤ with htop | hfin
  · rw [htop]
    simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin
    have hlt : G.cochromaticNumber < ((k + 1 : ℕ) : ℕ∞) := by
      rw [← hk]
      exact_mod_cast Nat.lt_succ_self k
    unfold SimpleGraph.cochromaticNumber at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨z, hz⟩ := hlt
    rw [iInf_lt_iff] at hz
    obtain ⟨hzc, hzk⟩ := hz
    have hzk' : z ≤ k := by
      have : z < k + 1 := by exact_mod_cast hzk
      omega
    calc G.chromaticNumber ≤ (z : ℕ∞) + R := key z hzc
      _ ≤ (k : ℕ∞) + R := by gcongr
      _ = G.cochromaticNumber + R := by rw [hk]

end Erdos762

theorem OMA.solution : type_of% @Erdos762.erdos_762.variants.bounded_clique_number := @Erdos762.solution
