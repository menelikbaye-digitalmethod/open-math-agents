import OMAStatements.S_mo_498868
import Mathlib

/-!
Oxtoby's argument. Suppose `σ` is a winning strategy for the first player.

* Below every legal history `p`, Zorn's lemma gives a maximal family `F p` of answers `V` whose
  replies `σ (V :: p)` are pairwise disjoint. Maximality makes the union of these replies dense in
  `σ p` (`exists_family`).
* The histories built from these families form a tree. On each level the replies are pairwise
  disjoint (`tree_disj`), and their unions `O n` are open and dense in `U₀ = σ []`.
* By the Baire property some `x ∈ U₀` lies in every `O n`. Disjointness forces the histories through
  `x` to form a single run, and `x` lies in every move of that run. This contradicts `Wins σ`.
-/

open Set

namespace OMA.P498868
open OMA.S_mo_498868

variable {X : Type*} [TopologicalSpace X]

lemma exists_family (σ : List (Set X) → Set X) (hS : IsStrategy σ) (p : List (Set X))
    (hp : Legal σ p) :
    ∃ m : Set (Set X), (∀ V ∈ m, IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p) ∧
      (m.PairwiseDisjoint fun V => σ (V :: p)) ∧
      ∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ σ p → ∃ V ∈ m, (σ (V :: p) ∩ W).Nonempty := by
  let Fam : Set (Set (Set X)) :=
    {S | (∀ V ∈ S, IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p) ∧ S.PairwiseDisjoint fun V => σ (V :: p)}
  have h0 : (∅ : Set (Set X)) ∈ Fam := ⟨by simp, Set.pairwiseDisjoint_empty⟩
  have hchain : ∀ c ⊆ Fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hc _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro V hV
      obtain ⟨s, hs, hVs⟩ := Set.mem_sUnion.mp hV
      exact (hcF hs).1 V hVs
    · intro V hV W hW hne
      obtain ⟨s, hs, hVs⟩ := Set.mem_sUnion.mp hV
      obtain ⟨t, ht, hWt⟩ := Set.mem_sUnion.mp hW
      by_cases hst : s = t
      · subst hst; exact (hcF hs).2 hVs hWt hne
      · rcases hc hs ht hst with h | h
        · exact (hcF ht).2 (h hVs) hWt hne
        · exact (hcF hs).2 hVs (h hWt) hne
  obtain ⟨m, -, hm⟩ := zorn_subset_nonempty Fam hchain ∅ h0
  refine ⟨m, hm.prop.1, hm.prop.2, ?_⟩
  intro W hWo hWne hWsub
  by_contra hcon
  push_neg at hcon
  have hlegW : Legal σ (W :: p) := ⟨hp, hWo, hWne, hWsub⟩
  obtain ⟨-, hne', hsubW⟩ := hS (W :: p) hlegW
  have hsub : σ (W :: p) ⊆ W := hsubW W p rfl
  have hWm : W ∉ m := by
    intro hWm
    have h1 := hcon W hWm
    obtain ⟨y, hy⟩ := hne'
    exact (Set.not_nonempty_iff_eq_empty.mpr h1) ⟨y, hy, hsub hy⟩
  have hins : insert W m ∈ Fam := by
    refine ⟨?_, ?_⟩
    · intro V hV
      rcases Set.mem_insert_iff.mp hV with rfl | hV
      · exact ⟨hWo, hWne, hWsub⟩
      · exact hm.prop.1 V hV
    · refine Set.PairwiseDisjoint.insert hm.prop.2 ?_
      intro V hV _
      rw [Set.disjoint_iff_inter_eq_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨hy1, hy2⟩
      have h2 := hcon V hV
      exact (Set.not_nonempty_iff_eq_empty.mpr h2) ⟨y, hy2, hsub hy1⟩
  exact hWm (hm.2 hins (Set.subset_insert W m) (Set.mem_insert W m))

/-- The levels of the tree of histories built from the families `F`. -/
def tree (F : List (Set X) → Set (Set X)) : ℕ → Set (List (Set X))
  | 0 => {[]}
  | n + 1 => {q | ∃ p ∈ tree F n, ∃ V ∈ F p, q = V :: p}

end OMA.P498868

open OMA.P498868 OMA.S_mo_498868 in
theorem OMA.solution : type_of% @OMA.S_mo_498868.main := by
  intro X _ _ _ ⟨σ, hS, hW⟩
  classical
  have hfam := fun p (hp : Legal σ p) => exists_family σ hS p hp
  let F : List (Set X) → Set (Set X) := fun p =>
    if hp : Legal σ p then Classical.choose (hfam p hp) else ∅
  have hF1 : ∀ p, ∀ V ∈ F p, Legal σ p ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p := by
    intro p V hV
    by_cases hp : Legal σ p
    · simp only [F, dif_pos hp] at hV
      exact ⟨hp, (Classical.choose_spec (hfam p hp)).1 V hV⟩
    · simp only [F, dif_neg hp] at hV
      exact absurd hV (Set.notMem_empty V)
  have hF2 : ∀ p, Legal σ p → (F p).PairwiseDisjoint fun V => σ (V :: p) := by
    intro p hp
    simp only [F, dif_pos hp]
    exact (Classical.choose_spec (hfam p hp)).2.1
  have hF3 : ∀ p, Legal σ p → ∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ σ p →
      ∃ V ∈ F p, (σ (V :: p) ∩ W).Nonempty := by
    intro p hp
    simp only [F, dif_pos hp]
    exact (Classical.choose_spec (hfam p hp)).2.2
  -- replies are contained in the answers
  have hreply : ∀ V p, Legal σ (V :: p) → σ (V :: p) ⊆ V := fun V p h => (hS _ h).2.2 V p rfl
  have hT_legal : ∀ n, ∀ p ∈ tree F n, Legal σ p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [tree, Set.mem_singleton_iff] at hp
      subst hp; trivial
    | succ n ih =>
      intro q hq
      obtain ⟨p, hp, V, hV, rfl⟩ := hq
      obtain ⟨-, h1, h2, h3⟩ := hF1 p V hV
      exact ⟨ih p hp, h1, h2, h3⟩
  have hT_disj : ∀ n, ∀ p ∈ tree F n, ∀ q ∈ tree F n, (σ p ∩ σ q).Nonempty → p = q := by
    intro n
    induction n with
    | zero =>
      intro p hp q hq _
      rw [tree, Set.mem_singleton_iff] at hp hq
      rw [hp, hq]
    | succ n ih =>
      intro p hp q hq hne
      obtain ⟨p', hp', V, hV, rfl⟩ := hp
      obtain ⟨q', hq', W, hW', rfl⟩ := hq
      have hVsub : σ (V :: p') ⊆ σ p' :=
        (hreply V p' (hT_legal (n + 1) _ ⟨p', hp', V, hV, rfl⟩)).trans (hF1 p' V hV).2.2.2
      have hWsub : σ (W :: q') ⊆ σ q' :=
        (hreply W q' (hT_legal (n + 1) _ ⟨q', hq', W, hW', rfl⟩)).trans (hF1 q' W hW').2.2.2
      have hpq : p' = q' := by
        obtain ⟨y, hy1, hy2⟩ := hne
        exact ih p' hp' q' hq' ⟨y, hVsub hy1, hWsub hy2⟩
      subst hpq
      by_cases hVW : V = W
      · rw [hVW]
      · exfalso
        have hd := hF2 p' (hT_legal n p' hp') hV hW' hVW
        obtain ⟨y, hy1, hy2⟩ := hne
        exact Set.disjoint_left.mp hd hy1 hy2
  -- the level unions
  let O : ℕ → Set X := fun n => ⋃ p ∈ tree F n, σ p
  have hO_open : ∀ n, IsOpen (O n) := fun n =>
    isOpen_biUnion fun p hp => (hS p (hT_legal n p hp)).1
  obtain ⟨hU0o, hU0ne, -⟩ := hS [] trivial
  have hdense : ∀ n, σ [] ⊆ closure (O n) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      apply subset_closure
      exact Set.mem_biUnion (x := []) (by rw [tree]; exact Set.mem_singleton _) hx
    | succ n ih =>
      intro x hx
      rw [mem_closure_iff]
      intro N hN hxN
      obtain ⟨y, hyN, hyO⟩ := (mem_closure_iff.mp (ih hx)) N hN hxN
      obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hyO
      have hpl := hT_legal n p hp
      obtain ⟨V, hV, z, hz1, hzN, -⟩ := hF3 p hpl (N ∩ σ p) (hN.inter (hS p hpl).1)
        ⟨y, hyN, hy⟩ Set.inter_subset_right
      exact ⟨z, hzN, Set.mem_biUnion (x := V :: p) ⟨p, hp, V, hV, rfl⟩ hz1⟩
  let G : ℕ → Set X := fun n => O n ∪ (closure (σ []))ᶜ
  have hG_open : ∀ n, IsOpen (G n) := fun n => (hO_open n).union isClosed_closure.isOpen_compl
  have hG_dense : ∀ n, Dense (G n) := by
    intro n y
    by_cases hy : y ∈ closure (σ [])
    · exact closure_mono Set.subset_union_left
        (closure_minimal (hdense n) isClosed_closure hy)
    · exact subset_closure (Set.mem_union_right _ hy)
  have hD := dense_iInter_of_isOpen_nat hG_open hG_dense
  obtain ⟨x, hxU, hxG⟩ := hD.inter_open_nonempty (σ []) hU0o hU0ne
  have hxO : ∀ n, x ∈ O n := by
    intro n
    rcases (Set.mem_iInter.mp hxG n) with h | h
    · exact h
    · exact absurd (subset_closure hxU) h
  have hex : ∀ n, ∃ p ∈ tree F n, x ∈ σ p := fun n => by
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp (hxO n)
    exact ⟨p, hp, h⟩
  choose P hPT hxP using hex
  have hstep : ∀ n, ∃ V, P (n + 1) = V :: P n := by
    intro n
    obtain ⟨q, hq, V, hV, hPq⟩ := hPT (n + 1)
    have hx1 := hxP (n + 1)
    rw [hPq] at hx1
    have hx2 : x ∈ σ q := (hF1 q V hV).2.2.2 (hreply V q (by rw [← hPq]; exact hT_legal _ _ (hPT (n + 1))) hx1)
    have := hT_disj n q hq (P n) (hPT n) ⟨x, hx2, hxP n⟩
    exact ⟨V, by rw [hPq, this]⟩
  let Vs : ℕ → Set X := fun n => (P (n + 1)).headD ∅
  have hP : ∀ n, P (n + 1) = Vs n :: P n := by
    intro n
    obtain ⟨V, hV⟩ := hstep n
    simp only [Vs, hV, List.headD_cons]
  have hhist : ∀ n, hist Vs n = P n := by
    intro n
    induction n with
    | zero =>
      have h0 := hPT 0
      rw [tree, Set.mem_singleton_iff] at h0
      rw [h0]; rfl
    | succ n ih => rw [hist, ih, hP]
  have hlegal : ∀ n, Legal σ (hist Vs n) := fun n => by rw [hhist]; exact hT_legal n _ (hPT n)
  have hmem : x ∈ ⋂ n, Vs n := by
    rw [Set.mem_iInter]
    intro n
    have h1 := hxP (n + 1)
    rw [hP] at h1
    exact hreply (Vs n) (P n) (by rw [← hP]; exact hT_legal _ _ (hPT (n + 1))) h1
  rw [hW Vs hlegal] at hmem
  exact hmem
