import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1

/-! Proof of H1. -/

open Filter

private lemma ramsey_two_color : ∀ s a b : ℕ, a + b ≤ s →
    ∃ m : ℕ, ∀ G : SimpleGraph (Fin m),
      (∃ S : Finset (Fin m), S.card = a ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
      (∃ T : Finset (Fin m), T.card = b ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ G.Adj u v) := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    refine ⟨0, fun _ => Or.inl ⟨∅, by simp [ha], by simp⟩⟩
  | succ s ih =>
    intro a b hab
    cases a with
    | zero => exact ⟨0, fun _ => Or.inl ⟨∅, by simp, by simp⟩⟩
    | succ a' =>
      cases b with
      | zero => exact ⟨0, fun _ => Or.inr ⟨∅, by simp, by simp⟩⟩
      | succ b' =>
        obtain ⟨m₁, hm₁⟩ := ih a' (b' + 1) (by omega)
        obtain ⟨m₂, hm₂⟩ := ih (a' + 1) b' (by omega)
        refine ⟨m₁ + m₂ + 1, fun G => ?_⟩
        classical
        let v₀ : Fin (m₁ + m₂ + 1) := ⟨0, by omega⟩
        let rest := (Finset.univ : Finset (Fin (m₁ + m₂ + 1))).erase v₀
        let N := rest.filter (fun w => G.Adj v₀ w)
        let M := rest.filter (fun w => ¬ G.Adj v₀ w)
        have hsum : N.card + M.card = m₁ + m₂ := by
          have hdisj : Disjoint N M := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunion : N ∪ M = rest := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter, N, M]; tauto
          have h1 : N.card + M.card = rest.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have h2 : rest.card = m₁ + m₂ := by simp [rest, Finset.card_erase_of_mem]
          omega
        by_cases hN : m₁ ≤ N.card
        · let eN : Fin N.card ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
          let φ : Fin m₁ ↪ Fin (m₁ + m₂ + 1) :=
            ⟨fun i => (eN (Fin.castLE hN i)).1, fun i j hij => by
              have hsub : eN (Fin.castLE hN i) = eN (Fin.castLE hN j) := Subtype.ext hij
              have hcast : Fin.castLE hN i = Fin.castLE hN j := eN.injective hsub
              exact Fin.ext (by simpa using congrArg Fin.val hcast)⟩
          have hφ_mem : ∀ i : Fin m₁, φ i ∈ N := fun i => (eN (Fin.castLE hN i)).2
          rcases hm₁ (G.comap φ) with ⟨S, hScard, hSclq⟩ | ⟨T, hTcard, hTis⟩
          · left
            have hv0_not : v₀ ∉ S.map φ := by
              intro hm
              rcases Finset.mem_map.mp hm with ⟨i, -, hi⟩
              have hmem := hφ_mem i
              rw [hi] at hmem
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
            refine ⟨insert v₀ (S.map φ), ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hScard]
            · intro u hu v hv huv
              simp only [Finset.mem_insert, Finset.mem_map] at hu hv
              rcases hu with rfl | ⟨i, hiS, rfl⟩
              · rcases hv with rfl | ⟨j, hjS, rfl⟩
                · exact absurd rfl huv
                · exact (Finset.mem_filter.mp (hφ_mem j)).2
              · rcases hv with rfl | ⟨j, hjS, rfl⟩
                · exact G.adj_symm (Finset.mem_filter.mp (hφ_mem i)).2
                · exact hSclq i hiS j hjS (fun hij => huv (congrArg φ hij))
          · right
            refine ⟨T.map φ, by rw [Finset.card_map, hTcard], ?_⟩
            intro u hu v hv huv
            rcases Finset.mem_map.mp hu with ⟨i, hiT, rfl⟩
            rcases Finset.mem_map.mp hv with ⟨j, hjT, rfl⟩
            exact hTis i hiT j hjT (fun hij => huv (congrArg φ hij))
        · have hM : m₂ ≤ M.card := by omega
          let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
          let φ : Fin m₂ ↪ Fin (m₁ + m₂ + 1) :=
            ⟨fun i => (eM (Fin.castLE hM i)).1, fun i j hij => by
              have hsub : eM (Fin.castLE hM i) = eM (Fin.castLE hM j) := Subtype.ext hij
              have hcast : Fin.castLE hM i = Fin.castLE hM j := eM.injective hsub
              exact Fin.ext (by simpa using congrArg Fin.val hcast)⟩
          have hφ_mem : ∀ i : Fin m₂, φ i ∈ M := fun i => (eM (Fin.castLE hM i)).2
          rcases hm₂ (G.comap φ) with ⟨S, hScard, hSclq⟩ | ⟨T, hTcard, hTis⟩
          · left
            refine ⟨S.map φ, by rw [Finset.card_map, hScard], ?_⟩
            intro u hu v hv huv
            rcases Finset.mem_map.mp hu with ⟨i, hiS, rfl⟩
            rcases Finset.mem_map.mp hv with ⟨j, hjS, rfl⟩
            exact hSclq i hiS j hjS (fun hij => huv (congrArg φ hij))
          · right
            have hv0_not : v₀ ∉ T.map φ := by
              intro hm
              rcases Finset.mem_map.mp hm with ⟨i, -, hi⟩
              have hmem := hφ_mem i
              rw [hi] at hmem
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
            refine ⟨insert v₀ (T.map φ), ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hTcard]
            · intro u hu v hv huv
              simp only [Finset.mem_insert, Finset.mem_map] at hu hv
              rcases hu with rfl | ⟨i, hiT, rfl⟩
              · rcases hv with rfl | ⟨j, hjT, rfl⟩
                · exact absurd rfl huv
                · exact (Finset.mem_filter.mp (hφ_mem j)).2
              · rcases hv with rfl | ⟨j, hjT, rfl⟩
                · exact fun hadj => (Finset.mem_filter.mp (hφ_mem i)).2 (G.adj_symm hadj)
                · exact hTis i hiT j hjT (fun hij => huv (congrArg φ hij))


private lemma graphRamsey_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    {r : ℕ | ∀ C : SimpleGraph (Fin r), G.IsContained C ∨ G.IsContained Cᶜ}.Nonempty := by
  obtain ⟨r, hr⟩ := ramsey_two_color (n + n) n n le_rfl
  refine ⟨r, fun C => ?_⟩
  rcases hr C with ⟨S, hScard, hSclq⟩ | ⟨T, hTcard, hTis⟩
  · left
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    exact ⟨⟨⟨fun i => (e i).1, fun {u v} huv => hSclq _ (e u).2 _ (e v).2 (fun heq => G.ne_of_adj huv (e.injective (Subtype.ext heq)))⟩,
      fun i j hij => e.injective (Subtype.ext hij)⟩⟩
  · right
    let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    refine ⟨⟨⟨fun i => (e i).1, fun {u v} huv => ?_⟩, fun i j hij => e.injective (Subtype.ext hij)⟩⟩
    have hne : (e u).1 ≠ (e v).1 := fun heq => G.ne_of_adj huv (e.injective (Subtype.ext heq))
    exact ⟨hne, hTis _ (e u).2 _ (e v).2 hne⟩

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R1.H1 := by
  rintro ⟨M, K, hM1, hmain⟩
  refine ⟨1 / (M : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨max K 1, fun k hk => ?_⟩⟩
  have hkK : K ≤ k := le_trans (le_max_left K 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  obtain ⟨m, hm_ram, hm_avoid⟩ := hmain k hkK
  have hdiag_le : SimpleGraph.diagonalRamsey k ≤ m := by
    apply Nat.sInf_le
    intro C
    rcases hm_ram C with ⟨S, hScard, hSclq⟩ | ⟨T, hTcard, hTis⟩
    · left
      let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      exact ⟨⟨⟨fun i => (e i).1, fun {u v} huv => hSclq _ (e u).2 _ (e v).2 (fun heq => huv (e.injective (Subtype.ext heq)))⟩,
        fun i j hij => e.injective (Subtype.ext hij)⟩⟩
    · right
      let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
      refine ⟨⟨⟨fun i => (e i).1, fun {u v} huv => ?_⟩, fun i j hij => e.injective (Subtype.ext hij)⟩⟩
      have hne : (e u).1 ≠ (e v).1 := fun heq => huv (e.injective (Subtype.ext heq))
      exact ⟨hne, hTis _ (e u).2 _ (e v).2 hne⟩
  intro V _ G hchi
  let n := Fintype.card V
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap eV
  have hcol_k : ∃ col : Fin n → Fin k, ∀ u v : Fin n, G'.Adj u v → col u ≠ col v := by
    have hGcol : G.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi])
    obtain ⟨c⟩ := hGcol
    exact ⟨fun i => c (eV i), fun {u v} huv => c.valid huv⟩
  have hncol : ∀ col : Fin n → Fin (k - 1), ∃ u v : Fin n, G'.Adj u v ∧ col u = col v := by
    intro col
    by_contra h
    push Not at h
    have hGcol : G.Colorable (k - 1) :=
      ⟨⟨fun v => col (eV.symm v), fun {x y} hxy => by
        apply h (eV.symm x) (eV.symm y)
        simpa [G'] using hxy⟩⟩
    have hle : G.chromaticNumber ≤ (k - 1 : ℕ) := hGcol.chromaticNumber_le
    rw [hchi] at hle
    have hle' : k ≤ k - 1 := by exact_mod_cast hle
    omega
  have hram_eq : SimpleGraph.diagonalGraphRamsey G = SimpleGraph.diagonalGraphRamsey G' := by
    unfold SimpleGraph.diagonalGraphRamsey SimpleGraph.graphRamsey
    congr 1
    ext r
    constructor
    · intro hr C
      rcases hr C with ⟨⟨f, hfinj⟩⟩ | ⟨⟨f, hfinj⟩⟩
      · left
        exact ⟨⟨⟨fun i => f (eV i), fun {u v} huv => f.map_rel huv⟩, hfinj.comp eV.injective⟩⟩
      · right
        exact ⟨⟨⟨fun i => f (eV i), fun {u v} huv => f.map_rel huv⟩, hfinj.comp eV.injective⟩⟩
    · intro hr C
      rcases hr C with ⟨⟨f, hfinj⟩⟩ | ⟨⟨f, hfinj⟩⟩
      · left
        exact ⟨⟨⟨fun x => f (eV.symm x), fun {x y} hxy => f.map_rel (by simpa [G'] using hxy)⟩,
          hfinj.comp eV.symm.injective⟩⟩
      · right
        exact ⟨⟨⟨fun x => f (eV.symm x), fun {x y} hxy => f.map_rel (by simpa [G'] using hxy)⟩,
          hfinj.comp eV.symm.injective⟩⟩
  have hm_lt : m < M * SimpleGraph.diagonalGraphRamsey G' := by
    by_contra hle
    have hle' : M * SimpleGraph.diagonalGraphRamsey G' ≤ m := by omega
    obtain ⟨C, hnoC, hnoCc⟩ := hm_avoid n G' hcol_k hncol (SimpleGraph.diagonalGraphRamsey G') hle'
    have hmem := Nat.sInf_mem (graphRamsey_nonempty G') C
    rcases hmem with ⟨⟨f, hfinj⟩⟩ | ⟨⟨f, hfinj⟩⟩
    · rcases hnoC f hfinj with ⟨u, v, huv, hna⟩
      exact hna (f.map_rel huv)
    · rcases hnoCc f hfinj with ⟨u, v, huv, ha⟩
      exact (f.map_rel huv).2 ha
  rw [hram_eq]
  have hnat : SimpleGraph.diagonalRamsey k < M * SimpleGraph.diagonalGraphRamsey G' :=
    lt_of_le_of_lt hdiag_le hm_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hnat_r : (SimpleGraph.diagonalRamsey k : ℝ) < (M : ℝ) * (SimpleGraph.diagonalGraphRamsey G' : ℝ) := by
    exact_mod_cast hnat
  rw [gt_iff_lt, one_div, inv_mul_lt_iff₀ hM_pos]
  linarith
