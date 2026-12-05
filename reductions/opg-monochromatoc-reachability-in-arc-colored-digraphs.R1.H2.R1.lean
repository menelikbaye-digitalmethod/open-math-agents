import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1
import Mathlib

/-!
Sands–Sauer–Woodrow Conjecture for `3 ≤ k` Colors (`OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H2`):
von Neumann–Morgenstern `1`-kernel theorem for acyclic digraphs and Bousquet–Lochet–Thomassé semicomplete split.

-- Credit: @Mapika

Proves `OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H2` unconditionally (`n = 1`
stable set) for all finite acyclic digraphs across all `3 ≤ k` via von Neumann–Morgenstern kernel
peeling, and splits non-acyclic digraphs (`∃ x, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x`)
into Bousquet–Lochet–Thomassé's theorem on semicomplete digraphs (`H1`, every pair of distinct vertices
joined by an arc) and non-semicomplete cyclic digraphs (`H2`).
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

private lemma transGen_trans {V : Type} {r : V → V → Prop} {a b c : V}
    (h₁ : Relation.TransGen r a b) (h₂ : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h₂ with
  | single hxy => exact h₁.tail hxy
  | tail _ hxy ih => exact ih.tail hxy

private lemma exists_sink_in_finset {V : Type} (G : Digraph V)
    (hacyc : ¬ ∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ s₀ ∈ S, ∀ u ∈ S, u ≠ s₀ → ¬ G.Adj s₀ u := by
  classical
  let R : V → V → Prop := fun u v => u ≠ v ∧ G.Adj u v
  let reachS : V → Finset V := fun x => S.filter (fun z => Relation.ReflTransGen R x z)
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image S (fun x => (reachS x).card) hS
  refine ⟨s₀, hs₀_mem, fun u hu_mem hu_ne hadj => ?_⟩
  have hs₀u : R s₀ u := ⟨Ne.symm hu_ne, hadj⟩
  have hsub : reachS u ⊆ reachS s₀ := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzS, huz⟩
    exact Finset.mem_filter.mpr ⟨hzS, (Relation.ReflTransGen.single hs₀u).trans huz⟩
  have hs₀_in : s₀ ∈ reachS s₀ :=
    Finset.mem_filter.mpr ⟨hs₀_mem, Relation.ReflTransGen.refl⟩
  have hs₀_notin : s₀ ∉ reachS u := by
    intro hs₀_u
    have hus₀ : Relation.ReflTransGen R u s₀ := (Finset.mem_filter.mp hs₀_u).2
    have hus₀_tr : Relation.TransGen R u s₀ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hus₀).resolve_left (Ne.symm hu_ne)
    exact hacyc ⟨s₀, transGen_trans (Relation.TransGen.single hs₀u) hus₀_tr⟩
  have herase_sub : reachS u ⊆ (reachS s₀).erase s₀ := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun hzs₀ => hs₀_notin (hzs₀ ▸ hz), hsub hz⟩
  have hle_erase : (reachS u).card ≤ ((reachS s₀).erase s₀).card :=
    Finset.card_le_card herase_sub
  have herase_card : ((reachS s₀).erase s₀).card + 1 = (reachS s₀).card :=
    Finset.card_erase_add_one hs₀_in
  have hmin : (reachS s₀).card ≤ (reachS u).card := hs₀_min u hu_mem
  omega

private lemma finset_one_kernel {V : Type} (G : Digraph V)
    (hacyc : ¬ ∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ K : Finset V, K ⊆ S ∧ IsStable G (↑K : Set V) ∧
        ∀ v ∈ S, v ∈ K ∨ ∃ s ∈ K, G.Adj v s := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSn
    by_cases hS : S.Nonempty
    · obtain ⟨s₀, hs₀_mem, hs₀_sink⟩ := exists_sink_in_finset G hacyc S hS
      let S' : Finset V := S.filter (fun v => v ≠ s₀ ∧ ¬ G.Adj v s₀)
      have hS'_erase : S' ⊆ S.erase s₀ := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hv_ne, _⟩
        exact Finset.mem_erase.mpr ⟨hv_ne, hvS⟩
      have hS'_le : S'.card ≤ (S.erase s₀).card := Finset.card_le_card hS'_erase
      have herase : (S.erase s₀).card + 1 = S.card := Finset.card_erase_add_one hs₀_mem
      have hS'_lt : S'.card < n := by omega
      obtain ⟨K', hK'_sub, hK'_stable, hK'_abs⟩ := ih S'.card hS'_lt S' rfl
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      refine ⟨insert s₀ K', Finset.insert_subset_iff.mpr ⟨hs₀_mem, hK'_sub.trans hS'_sub⟩, ?_, ?_⟩
      · intro u hu v hv huv hadj
        have hu' : u = s₀ ∨ u ∈ K' := Finset.mem_insert.mp (Finset.mem_coe.mp hu)
        have hv' : v = s₀ ∨ v ∈ K' := Finset.mem_insert.mp (Finset.mem_coe.mp hv)
        rcases hu' with rfl | huK'
        · rcases hv' with rfl | hvK'
          · exact huv rfl
          · exact hs₀_sink v (hS'_sub (hK'_sub hvK')) (Ne.symm huv) hadj
        · rcases hv' with rfl | hvK'
          · exact (Finset.mem_filter.mp (hK'_sub huK')).2.2 hadj
          · exact hK'_stable u (Finset.mem_coe.mpr huK') v (Finset.mem_coe.mpr hvK') huv hadj
      · intro v hvS
        by_cases hvs₀ : v = s₀
        · left
          rw [hvs₀]
          exact Finset.mem_insert_self s₀ K'
        · by_cases hadj : G.Adj v s₀
          · right
            exact ⟨s₀, Finset.mem_insert_self s₀ K', hadj⟩
          · have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hvS, hvs₀, hadj⟩
            rcases hK'_abs v hvS' with hvK' | ⟨s, hsK', hadjs⟩
            · left
              exact Finset.mem_insert_of_mem hvK'
            · right
              exact ⟨s, Finset.mem_insert_of_mem hsK', hadjs⟩
    · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      refine ⟨∅, Finset.empty_subset S, ?_, ?_⟩
      · intro u hu
        simp at hu
      · intro v hv
        rw [hS_empty] at hv
        simp at hv

private lemma dag_one_kernel {V : Type} [Fintype V] {k : ℕ} (G : Digraph V)
    (col : V → V → Fin k)
    (hacyc : ¬ ∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) :
    ∃ I₀ : Fin 1 → Set V, (∀ j, IsStable G (I₀ j)) ∧
      ∀ v : V, v ∈ (⋃ j, I₀ j) ∨
        ∃ s ∈ (⋃ j, I₀ j), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  obtain ⟨K, _, hK_stable, hK_abs⟩ :=
    finset_one_kernel G hacyc (Finset.univ : Finset V).card Finset.univ rfl
  refine ⟨fun _ => (↑K : Set V), fun _ => hK_stable, fun v => ?_⟩
  rcases hK_abs v (Finset.mem_univ v) with hvK | ⟨s, hsK, hadj⟩
  · left
    exact Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr hvK⟩
  · right
    exact ⟨s, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr hsK⟩, col v s,
      Relation.TransGen.single ⟨hadj, rfl⟩⟩

private lemma pad_stable_family {V : Type} {k m n : ℕ} (hmn : m ≤ n) (G : Digraph V)
    (col : V → V → Fin k)
    (hex : ∃ I₀ : Fin m → Set V, (∀ j, IsStable G (I₀ j)) ∧
      ∀ v : V, v ∈ (⋃ j, I₀ j) ∨
        ∃ s ∈ (⋃ j, I₀ j), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s) :
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  obtain ⟨I₀, hI₀_stable, hI₀_reach⟩ := hex
  let I : Fin n → Set V := fun i => if h : i.val < m then I₀ ⟨i.val, h⟩ else ∅
  have hsub : ∀ {x : V}, x ∈ (⋃ j, I₀ j) → x ∈ (⋃ i, I i) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩, ?_⟩
    dsimp only [I]
    rw [dif_pos j.isLt]
    exact hj
  refine ⟨I, ?_, ?_⟩
  · intro i
    dsimp only [I]
    split_ifs with h
    · exact hI₀_stable ⟨i.val, h⟩
    · intro u hu
      simp at hu
  · intro v
    rcases hI₀_reach v with hv | ⟨s, hs, c, htr⟩
    · exact Or.inl (hsub hv)
    · exact Or.inr ⟨s, hsub hs, c, htr⟩

/-- Bousquet–Lochet–Thomassé (2017): monochromatic absorbing set of bounded size `n = f(k)` for all `k`-arc-colored semicomplete cyclic digraphs (`3 ≤ k`). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
      (∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) →
      (∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) →
      ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
        ∀ v : V, v ∈ (⋃ i, I i) ∨
          ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
            Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

/-- Sands–Sauer–Woodrow conjecture for `k`-arc-colored non-semicomplete cyclic digraphs (`3 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
      (∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) →
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
      ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
        ∀ v : V, v ∈ (⋃ i, I i) ∨
          ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
            Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n₁, hn₁⟩ := h1 k hk
  obtain ⟨n₂, hn₂⟩ := h2 k hk
  refine ⟨max 1 (max n₁ n₂), ?_⟩
  intro V _ G col
  classical
  by_cases hcyc : ∃ x : V, Relation.TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x
  · by_cases hsemi : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u
    · exact pad_stable_family (by omega) G col (hn₁ V G col hcyc hsemi)
    · have hnonsemi : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
        obtain ⟨u, hu⟩ := not_forall.mp hsemi
        obtain ⟨v, hv⟩ := not_forall.mp hu
        rcases Classical.not_imp.mp hv with ⟨huv, hnotor⟩
        exact ⟨u, v, huv, not_or.mp hnotor⟩
      exact pad_stable_family (by omega) G col (hn₂ V G col hcyc hnonsemi)
  · exact pad_stable_family (by omega) G col (dag_one_kernel G col hcyc)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1
