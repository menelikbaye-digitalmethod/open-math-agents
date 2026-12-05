import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1

/-! Proof of H1. -/

open Combinatorics Filter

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
          have h2 : rest.card = m₁ + m₂ := by
            simp [rest, Finset.card_erase_of_mem]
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
              have hne : v₀ ∈ rest := (Finset.mem_filter.mp hmem).1
              exact (Finset.mem_erase.mp hne).1 rfl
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
              have hne : v₀ ∈ rest := (Finset.mem_filter.mp hmem).1
              exact (Finset.mem_erase.mp hne).1 rfl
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

private lemma hypergraph_iff_simplegraph (m n : ℕ) :
    (∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = color) ↔
    (∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
      ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) := by
  constructor
  · intro hH G
    classical
    let c : Finset (Fin m) → Bool := fun e => decide (∃ u ∈ e, ∃ v ∈ e, G.Adj u v)
    obtain ⟨S, hScard, color, hcol⟩ := hH c
    refine ⟨S, hScard, ?_⟩
    cases color with
    | true =>
      left
      intro u hu v hv huv
      have he : c {u, v} = true := hcol {u, v}
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (Finset.card_pair huv)
      have hex : ∃ a ∈ ({u, v} : Finset (Fin m)), ∃ b ∈ ({u, v} : Finset (Fin m)), G.Adj a b :=
        of_decide_eq_true he
      rcases hex with ⟨a, ha, b, hb, hab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd hab (G.loopless.irrefl _)
      · exact hab
      · exact G.adj_symm hab
      · exact absurd hab (G.loopless.irrefl _)
    | false =>
      right
      intro u hu v hv huv hadj
      have he : c {u, v} = false := hcol {u, v}
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (Finset.card_pair huv)
      have hne : ¬ (∃ a ∈ ({u, v} : Finset (Fin m)), ∃ b ∈ ({u, v} : Finset (Fin m)), G.Adj a b) :=
        of_decide_eq_false he
      exact hne ⟨u, by simp, v, by simp, hadj⟩
  · intro hG c
    let G : SimpleGraph (Fin m) :=
      { Adj := fun u v => u ≠ v ∧ c {u, v} = true
        symm := ⟨fun u v ⟨hne, hc⟩ => ⟨hne.symm, by rw [Finset.pair_comm]; exact hc⟩⟩
        loopless := ⟨fun u h => h.1 rfl⟩ }
    obtain ⟨S, hScard, hS⟩ := hG G
    refine ⟨S, hScard, ?_⟩
    rcases hS with hclq | his
    · refine ⟨true, fun e heS he2 => ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      have hu : u ∈ S := heS (by simp)
      have hv : v ∈ S := heS (by simp)
      exact (hclq u hu v hv huv).2
    · refine ⟨false, fun e heS he2 => ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      have hu : u ∈ S := heS (by simp)
      have hv : v ∈ S := heS (by simp)
      have hn : ¬ G.Adj u v := his u hu v hv huv
      cases hval : c {u, v} with
      | false => rfl
      | true => exact absurd ⟨huv, hval⟩ hn

private lemma hypergraphRamsey_nonempty (n : ℕ) :
    {m : ℕ | ∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = color}.Nonempty := by
  obtain ⟨m, hm⟩ := ramsey_two_color (n + n) n n le_rfl
  exact ⟨m, (hypergraph_iff_simplegraph m n).mpr fun G => by
    rcases hm G with ⟨S, hS, hclq⟩ | ⟨T, hT, his⟩
    · exact ⟨S, hS, Or.inl hclq⟩
    · exact ⟨T, hT, Or.inr his⟩⟩

private lemma hypergraphRamsey_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Combinatorics.hypergraphRamsey 2 n := by
  have hmem := Nat.sInf_mem (hypergraphRamsey_nonempty n)
  by_contra h0
  have heq : Combinatorics.hypergraphRamsey 2 n = 0 := by omega
  change Combinatorics.hypergraphRamsey 2 n ∈ _ at hmem
  rw [heq] at hmem
  obtain ⟨S, hScard, -⟩ := hmem (fun _ => true)
  have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
  omega


private lemma hypergraphRamsey_le_succ (n : ℕ) :
    hypergraphRamsey 2 n ≤ hypergraphRamsey 2 (n + 1) := by
  have hmem : hypergraphRamsey 2 (n + 1) ∈ {m : ℕ | ∀ c : Finset (Fin m) → Bool,
      ∃ S : Finset (Fin m), S.card = n + 1 ∧ ∃ color : Bool, ∀ e ⊆ S, e.card = 2 → c e = color} :=
    Nat.sInf_mem (hypergraphRamsey_nonempty (n + 1))
  apply Nat.sInf_le
  intro c
  obtain ⟨S, hScard, color, hcol⟩ := hmem c
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  refine ⟨S.erase x, ?_, color, fun e he he2 => hcol e (Finset.Subset.trans he (Finset.erase_subset x S)) he2⟩
  rw [Finset.card_erase_of_mem hx, hScard]
  omega

theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_ii_R1.H1 := by
  rintro ⟨k, N, hk1, hmain⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(k : ℝ), Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  obtain ⟨m, hm_ram, hm_avoid⟩ := hmain n hn
  have hRn_le : hypergraphRamsey 2 n ≤ m :=
    Nat.sInf_le ((hypergraph_iff_simplegraph m n).mpr hm_ram)
  have hRn1_ge : k * m + n ^ 2 ≤ k * hypergraphRamsey 2 (n + 1) := by
    by_contra hlt
    have hlt' : k * hypergraphRamsey 2 (n + 1) < k * m + n ^ 2 := by omega
    obtain ⟨H, hH⟩ := hm_avoid (hypergraphRamsey 2 (n + 1)) hlt'
    have hmem := (hypergraph_iff_simplegraph (hypergraphRamsey 2 (n + 1)) (n + 1)).mp
      (Nat.sInf_mem (hypergraphRamsey_nonempty (n + 1))) H
    rcases hmem with ⟨T, hTcard, hTclq | hTis⟩
    · rcases (hH T hTcard).1 with ⟨u, hu, v, hv, huv, hna⟩
      exact hna (hTclq u hu v hv huv)
    · rcases (hH T hTcard).2 with ⟨u, hu, v, hv, huv, ha⟩
      exact hTis u hu v hv huv ha
  have hmono : hypergraphRamsey 2 n ≤ hypergraphRamsey 2 (n + 1) := hypergraphRamsey_le_succ n
  have hnat : k * hypergraphRamsey 2 n + n ^ 2 ≤ k * hypergraphRamsey 2 (n + 1) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left k hRn_le) _) hRn1_ge
  have hnat_r : (k : ℝ) * (hypergraphRamsey 2 n : ℝ) + (n : ℝ) ^ 2 ≤
      (k : ℝ) * (hypergraphRamsey 2 (n + 1) : ℝ) := by exact_mod_cast hnat
  have hdiff_nn : (0 : ℝ) ≤ (hypergraphRamsey 2 (n + 1) : ℝ) - (hypergraphRamsey 2 n : ℝ) := by
    have : (hypergraphRamsey 2 n : ℝ) ≤ (hypergraphRamsey 2 (n + 1) : ℝ) := by exact_mod_cast hmono
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hdiff_nn]
  linarith
