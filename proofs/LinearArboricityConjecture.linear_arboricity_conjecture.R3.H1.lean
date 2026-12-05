import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3
import Mathlib

/-!
# Akiyama, Exoo and Harary (1980): the linear arboricity conjecture for forests

Credit: @mht77

This is a known result. With `k = (Δ + 2) / 2` colours, colour the edges of a forest so that every
vertex meets at most two edges of each colour: by induction on the number of edges, delete the
edge at a leaf (the end of a longest path), colour the rest, and give the deleted edge a colour
used at most once at its other end, which exists by pigeonhole since that end has fewer than
`2k` remaining edges. Each colour class is a subgraph of the forest, so it is acyclic, and its
degrees are at most two, so it is a linear forest.
-/

namespace R3LA

open LinearArboricityConjecture

variable {V : Type}

/-- A nonempty finite forest has a leaf `v` whose only neighbour is `u`. -/
lemma exists_leaf [Finite V] (H : SimpleGraph V) (hH : H.IsAcyclic) {a b : V} (hab : H.Adj a b) :
    ∃ u v, H.Adj u v ∧ ∀ w, H.Adj v w → w = u := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨x, y, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hnil : ¬ p.Nil := by
    intro hn
    have h1 := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) (by simp [hab.ne])
    rw [hn.length_eq_zero] at h1
    simp at h1
  refine ⟨p.snd, x, (p.adj_snd hnil).symm, fun w hadj => ?_⟩
  apply hH.eq_snd_of_adj_start hp hadj
  by_contra hw
  have h1 := hmax w y (p.cons hadj.symm) (hp.cons hw)
  simp at h1

/-- Every vertex meets at most two edges of each colour. -/
def Good (H : SimpleGraph V) (k : ℕ) (c : Sym2 V → Fin k) : Prop :=
  ∀ v (i : Fin k), {w | H.Adj v w ∧ c s(v, w) = i}.ncard ≤ 2

lemma pigeon [Fintype V] (H : SimpleGraph V) (k : ℕ) (c : Sym2 V → Fin k) (u : V)
    (h : (H.neighborSet u).ncard < 2 * k) : ∃ j, {w | H.Adj u w ∧ c s(u, w) = j}.ncard ≤ 1 := by
  classical
  have e1 : (H.neighborSet u).ncard = (Finset.univ.filter (H.Adj u)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have hs : (Finset.univ.filter (H.Adj u)).card < (Finset.univ : Finset (Fin k)).card * 2 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := fun w => c s(u, w)) hs
  refine ⟨j, ?_⟩
  have e2 : {w | H.Adj u w ∧ c s(u, w) = j}.ncard =
      ({x ∈ Finset.univ.filter (H.Adj u) | c s(u, x) = j}).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [e2]; omega

lemma color [Fintype V] (k : ℕ) (hk : 0 < k) : ∀ n (H : SimpleGraph V), H.edgeSet.ncard = n →
    H.IsAcyclic → (∀ v, (H.neighborSet v).ncard ≤ 2 * k) → ∃ c : Sym2 V → Fin k, Good H k c := by
  intro n
  induction n with
  | zero =>
    intro H hn _ _
    have he : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hn
    refine ⟨fun _ => ⟨0, hk⟩, fun v i => ?_⟩
    have : {w | H.Adj v w ∧ (⟨0, hk⟩ : Fin k) = i} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩
      have h2 : s(v, w) ∈ H.edgeSet := h
      rw [he] at h2
      exact h2
    rw [this]
    simp
  | succ n ih =>
    intro H hn hH hdeg
    obtain ⟨e, he⟩ : H.edgeSet.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h] at hn
      simp at hn
    revert he
    refine Sym2.ind (fun a b hab => ?_) e
    obtain ⟨u, v, huv, hleaf⟩ := exists_leaf H hH (a := a) (b := b) hab
    set H' := H.deleteEdges {s(u, v)} with hH'def
    have hadj' : ∀ x w, H'.Adj x w ↔ H.Adj x w ∧ s(x, w) ≠ s(u, v) := by
      intro x w
      simp [hH'def, SimpleGraph.deleteEdges_adj]
    have hn' : H'.edgeSet.ncard = n := by
      rw [hH'def, SimpleGraph.edgeSet_deleteEdges,
        Set.ncard_sdiff_singleton_of_mem (show s(u, v) ∈ H.edgeSet from huv)]
      omega
    have hsub : ∀ x, H'.neighborSet x ⊆ H.neighborSet x := fun x w hw => ((hadj' x w).mp hw).1
    obtain ⟨c', hc'⟩ := ih H' hn' (hH.anti (SimpleGraph.deleteEdges_le _))
      (fun x => (Set.ncard_le_ncard (hsub x) (Set.toFinite _)).trans (hdeg x))
    have hvnot : v ∉ H'.neighborSet u := fun h => ((hadj' u v).mp h).2 rfl
    have hlt : (H'.neighborSet u).ncard < 2 * k := by
      have h1 : insert v (H'.neighborSet u) ⊆ H.neighborSet u := by
        intro w hw
        rcases hw with rfl | hw
        · exact huv
        · exact hsub u hw
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hvnot (Set.toFinite _)] at h2
      have := hdeg u
      omega
    obtain ⟨j, hj⟩ := pigeon H' k c' u hlt
    classical
    refine ⟨fun e => if e = s(u, v) then j else c' e, fun x i => ?_⟩
    beta_reduce
    have key : ∀ w, H.Adj x w → s(x, w) ≠ s(u, v) →
        (if s(x, w) = s(u, v) then j else c' s(x, w)) = i →
        w ∈ {w | H'.Adj x w ∧ c' s(x, w) = i} := by
      intro w hw hne hc
      rw [if_neg hne] at hc
      exact ⟨(hadj' x w).mpr ⟨hw, hne⟩, hc⟩
    by_cases hxv : x = v
    · subst hxv
      have h1 : {w | H.Adj x w ∧ (if s(x, w) = s(u, x) then j else c' s(x, w)) = i} ⊆ {u} :=
        fun w hw => hleaf w hw.1
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_singleton] at h2
      omega
    by_cases hxu : x = u
    · subst hxu
      have hne : ∀ w, w ≠ v → s(x, w) ≠ s(x, v) := by
        intro w hwv h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hwv h
        · exact hxv h
      by_cases hij : i = j
      · subst hij
        have h1 : {w | H.Adj x w ∧ (if s(x, w) = s(x, v) then i else c' s(x, w)) = i} ⊆
            insert v {w | H'.Adj x w ∧ c' s(x, w) = i} := by
          intro w hw
          by_cases hwv : w = v
          · exact Or.inl hwv
          · exact Or.inr (key w hw.1 (hne w hwv) hw.2)
        have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
        have h3 := Set.ncard_insert_le v {w | H'.Adj x w ∧ c' s(x, w) = i}
        omega
      · have h1 : {w | H.Adj x w ∧ (if s(x, w) = s(x, v) then j else c' s(x, w)) = i} ⊆
            {w | H'.Adj x w ∧ c' s(x, w) = i} := by
          intro w hw
          by_cases hwv : w = v
          · subst hwv
            have h4 := hw.2
            rw [if_pos rfl] at h4
            exact absurd h4.symm hij
          · exact key w hw.1 (hne w hwv) hw.2
        exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hc' x i)
    · have h1 : {w | H.Adj x w ∧ (if s(x, w) = s(u, v) then j else c' s(x, w)) = i} ⊆
          {w | H'.Adj x w ∧ c' s(x, w) = i} := by
        intro w hw
        refine key w hw.1 ?_ hw.2
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hxu h
        · exact hxv h
      exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hc' x i)

theorem forest {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : linearArboricity G ≤ (G.maxDegree + 2) / 2 := by
  have hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2 * ((G.maxDegree + 2) / 2) := fun v => by
    have : (G.neighborSet v).ncard ≤ G.maxDegree := by
      rw [Set.ncard_eq_toFinset_card']
      exact G.degree_le_maxDegree v
    omega
  obtain ⟨c, hc⟩ := color ((G.maxDegree + 2) / 2) (by omega) _ G rfl hG hdeg
  let D : Fin ((G.maxDegree + 2) / 2) → SimpleGraph V := fun i =>
    { Adj := fun a b => G.Adj a b ∧ c s(a, b) = i
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hD : HasLinearForestDecomposition G ((G.maxDegree + 2) / 2) := by
    refine ⟨D, fun i => ⟨⟨hG.anti (fun _ _ h => h.1), fun v => hc v i⟩, fun _ _ h => h.1⟩, ?_⟩
    intro a b
    constructor
    · intro h
      exact ⟨c s(a, b), ⟨h, rfl⟩, fun j hj => hj.2.symm⟩
    · rintro ⟨i, hi, -⟩
      exact hi.1
  exact Nat.sInf_le hD

end R3LA

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3.H1 := by
  intro V _ G _ hG
  exact R3LA.forest G hG
