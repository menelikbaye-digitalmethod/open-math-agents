import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R2

/-! Some vertex has out-degree at least n-1 (out-degrees sum to N(N-1)/2 with N = 2n-2, and (2n-2)(n-2) < (n-1)(2n-3)); map the star centre there and the leaves injectively into its out-neighbours. In-stars: reverse all arcs. -/

theorem OMA.exists_large_outdeg {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (n : ℕ) (hn : 2 ≤ n)
    (hV : Fintype.card V = 2 * n - 2) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  set N := Fintype.card V with hN
  have hpt : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card
      + (Finset.univ.filter (fun w => G.Adj w v)).card = N - 1 := by
    intro v
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ w : V, ((if G.Adj v w then 1 else 0) + (if G.Adj w v then 1 else 0) : ℕ)
        = if w ≠ v then 1 else 0 := by
      intro w
      by_cases hw : w = v
      · subst hw
        simp [hG.1 w]
      · have h2 := hG.2 v w (Ne.symm hw)
        by_cases h : G.Adj v w
        · have : ¬ G.Adj w v := h2.mp h
          simp [h, this, hw]
        · have : G.Adj w v := by
            by_contra h'
            exact h (h2.mpr h')
          simp [h, this, hw]
    rw [Finset.sum_congr rfl (fun w _ => this w), ← Finset.card_filter, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hsym : ∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card
      = ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : ∑ v : V, ((Finset.univ.filter (fun w => G.Adj v w)).card
      + (Finset.univ.filter (fun w => G.Adj w v)).card) = N * (N - 1) := by
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib, hsym] at htot
  have hle : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ N * (n - 2) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset V)
      (fun v => (Finset.univ.filter (fun w => G.Adj v w)).card) (n - 2)
      (fun v _ => by have := hcon v; omega)
    simpa [Finset.card_univ] using this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hN2 : N = 2 * m + 2 := by omega
  rw [hN2] at htot hle
  have e1 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1] at htot
  rw [e2] at hle
  nlinarith

theorem OMA.embeds_outstar {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) (n : ℕ)
    (hn : 2 ≤ n) (hW : Fintype.card W = n) (c : W) (hc : ∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.IsTournament)
    (hV : Fintype.card V = 2 * n - 2) : SumnerUniversalTournamentConjecture.Embeds D G := by
  classical
  obtain ⟨v, hv⟩ := OMA.exists_large_outdeg G hG n hn hV
  set S := Finset.univ.filter (fun w => G.Adj v w) with hS
  have hcard : Fintype.card {w : W // w ≠ c} ≤ Fintype.card S := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, hW, Fintype.card_coe]
    exact hv
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : W → V := fun w => if h : w = c then v else (g ⟨w, h⟩).1
  have hfadj : ∀ w (h : w ≠ c), G.Adj v (f w) := by
    intro w h
    have := (Finset.mem_filter.mp (g ⟨w, h⟩).2).2
    simpa [f, h] using this
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    obtain ⟨rfl, hb⟩ := (hc a b).mp hab
    have := hfadj b hb
    simpa [f] using this
  · intro a b hab
    change f a = f b at hab
    by_cases ha : a = c
    · by_cases hb : b = c
      · rw [ha, hb]
      · exfalso
        have h1 := hfadj b hb
        have h2 : f a = v := by simp [f, ha]
        rw [← hab, h2] at h1
        exact hG.1 v h1
    · by_cases hb : b = c
      · exfalso
        have h1 := hfadj a ha
        have h2 : f b = v := by simp [f, hb]
        rw [hab, h2] at h1
        exact hG.1 v h1
      · have : (g ⟨a, ha⟩).1 = (g ⟨b, hb⟩).1 := by simpa [f, ha, hb] using hab
        have := g.injective (Subtype.ext this)
        simpa using this

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2.H1 := by
  intro n hn W _ _ D _ hW _ hstar V _ _ G _ hV hG
  obtain ⟨c, hout | hin⟩ := hstar
  · exact OMA.embeds_outstar D n hn hW c hout G hG hV
  · let D' : Digraph W := ⟨fun a b => D.Adj b a⟩
    let G' : Digraph V := ⟨fun a b => G.Adj b a⟩
    have hG' : G'.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u (Ne.symm huv)⟩
    have hD' : ∀ u v, D'.Adj u v ↔ u = c ∧ v ≠ c := fun u v => hin v u
    obtain ⟨f, hf⟩ := OMA.embeds_outstar D' n hn hW c hD' G' hG' hV
    exact ⟨⟨f, fun h => f.map_adj' h⟩, hf⟩
