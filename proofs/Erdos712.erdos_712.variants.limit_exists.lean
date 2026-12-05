import FormalConjectures.ErdosProblems.«712»
open Filter Topology Finset
open scoped Classical in
lemma L {n r b : ℕ} {P : Finset (Finset (Fin n)) → Prop} :
    Hypergraph.extremalNumber n r P ≤ b ↔
      ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → H.card ≤ b :=
  ⟨fun h H h1 h2 => (le_sup (f := card) (by rw [mem_filter, mem_powerset]; exact ⟨h1, h2⟩)).trans h,
    fun h => Finset.sup_le fun H hH => by rw [mem_filter, mem_powerset] at hH; exact h H hH.1 hH.2⟩

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.limit_exists := by
  classical
  intro r k
  let ex (n : ℕ) := Hypergraph.cliqueExtremalNumber n r k
  have st (n : ℕ) (hn : r ≤ n) :
      (ex (n + 1) : ℝ) / ((n + 1).choose r : ℕ) ≤ (ex n : ℝ) / (n.choose r : ℕ) := by
    have hc : 0 < n + 1 - r := by omega
    have hk : ex (n + 1) * (n + 1 - r) ≤ (n + 1) * ex n := by
      rw [← Nat.le_div_iff_mul_le hc]
      refine L.2 fun H h1 h2 => (Nat.le_div_iff_mul_le hc).2 ?_
      have hs : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = H.card * (n + 1 - r) := by
        simp_rw [card_filter]
        rw [sum_comm, card_eq_sum_ones, sum_mul]
        refine sum_congr rfl fun e he => ?_
        rw [← card_filter, show (univ.filter fun v : Fin (n + 1) => v ∉ e) = eᶜ by ext; simp,
          card_compl, Fintype.card_fin, (mem_powersetCard.1 (h1 he)).2, one_mul]
      rw [← hs]
      refine (sum_le_sum fun v _ => (?_ : (H.filter fun e => v ∉ e).card ≤ ex n)).trans_eq (by simp)
      let f := v.succAboveEmb
      let G := ((univ : Finset (Fin n)).powersetCard r).filter (·.map f ∈ H)
      have hsub : (H.filter fun e => v ∉ e) ⊆ G.image (·.map f) := fun e he => by
        rw [mem_filter] at he
        obtain ⟨u, -, rfl⟩ := subset_map_iff.1
          (show e ⊆ (univ : Finset (Fin n)).map f from fun x hx => by
            obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (fun h : x = v => he.2 (h ▸ hx))
            exact mem_map.2 ⟨z, mem_univ _, hz⟩)
        exact mem_image.2 ⟨u, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
          by simpa using (mem_powersetCard.1 (h1 he.1)).2⟩, he.1⟩, rfl⟩
      refine (card_le_card hsub).trans (card_image_le.trans (L.1 le_rfl G (filter_subset _ _) ?_))
      rintro ⟨S, hS, hSG⟩
      refine h2 ⟨S.map f, by rw [card_map, hS], fun T hT => ?_⟩
      rw [mem_powersetCard] at hT
      obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 hT.1
      rw [card_map] at hT
      exact (mem_filter.1 (hSG (mem_powersetCard.2 ⟨hU, hT.2⟩))).2
    have h1 : ex (n + 1) * n.choose r * (n + 1 - r) ≤ ex n * (n + 1).choose r * (n + 1 - r) := by
      nlinarith [Nat.mul_le_mul_right (n.choose r) hk, Nat.choose_mul_succ_eq n r]
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos hn)]
    exact_mod_cast Nat.le_of_mul_le_mul_right h1 hc
  let b (m : ℕ) : ℝ := (ex (m + r) : ℝ) / ((m + r).choose r : ℕ)
  have h0 : ∀ m, 0 ≤ b m := fun _ => by positivity
  have hd : BddBelow (Set.range b) := ⟨0, by rintro _ ⟨m, rfl⟩; exact h0 m⟩
  refine ⟨⨅ m, b m, ⟨le_ciInf h0, (ciInf_le hd 0).trans ?_⟩, ?_⟩
  · have : ex r ≤ 1 := L.2 fun H h1 _ => (card_le_card h1).trans_eq (by simp)
    simpa [b] using (show (ex r : ℝ) ≤ 1 by exact_mod_cast this)
  · rw [← tendsto_add_atTop_iff_nat r]
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m => by
      simpa only [b, Nat.succ_add] using st (m + r) (by omega)) hd
