import OMAStatements.S_mo_172770
import Mathlib

namespace OMA.Aux_mo_172770
open OMA.S_mo_172770
universe u v

theorem lemmaK {V : Type u} {G : SimpleGraph V} {s t a : V} (w : G.Walk s t) (hw : w.IsPath)
    (ha : a ∈ w.support) (has : a ≠ s) (hat : a ≠ t)
    (hno : ∀ x ∈ w.support, x ≠ s → x ≠ t → ¬ G.Adj x a) :
    w.length = 2 ∧ w.getVert 1 = a := by
  obtain ⟨n, hn, hnl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 ha
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [SimpleGraph.Walk.getVert_zero] at hn
    exact has hn.symm
  have hnL : n ≠ w.length := by
    rintro rfl
    rw [SimpleGraph.Walk.getVert_length] at hn
    exact hat hn.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hadj1 := w.adj_getVert_succ (i := m) (by omega)
  rw [hn] at hadj1
  have hxs : w.getVert m ∈ w.support := w.getVert_mem_support m
  have hxt : w.getVert m ≠ t := fun h => by
    have := (hw.getVert_eq_end_iff (by omega)).1 h
    omega
  have hm : w.getVert m = s := by
    by_contra h
    exact hno _ hxs h hxt hadj1
  have hm0 : m = 0 := (hw.getVert_eq_start_iff (by omega)).1 hm
  subst hm0
  have hadj2 := w.adj_getVert_succ (i := 1) (by omega)
  rw [hn] at hadj2
  have hys : w.getVert (1 + 1) ∈ w.support := w.getVert_mem_support _
  have hyS : w.getVert (1 + 1) ≠ s := fun h => by
    have := (hw.getVert_eq_start_iff (by omega)).1 h
    omega
  have hyt : w.getVert (1 + 1) = t := by
    by_contra h
    exact hno _ hys hyS h hadj2.symm
  have := (hw.getVert_eq_end_iff (by omega)).1 hyt
  exact ⟨by omega, hn⟩

theorem lemmaD {V : Type u} {G : SimpleGraph V} {s t : V} (p q : G.Path s t) (hpq : p ≠ q)
    (h : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  rw [Set.disjoint_left]
  intro a hap haq
  obtain ⟨hap1, hap2, hap3⟩ := hap
  obtain ⟨haq1, haq2, haq3⟩ := haq
  have hKp := lemmaK p.val p.property hap1 hap2 hap3 (fun x hx hxs hxt => h ⟨hx, hxs, hxt⟩ ⟨haq1, haq2, haq3⟩)
  have hKq := lemmaK q.val q.property haq1 haq2 haq3 (fun y hy hys hyt hadj =>
    h ⟨hap1, hap2, hap3⟩ ⟨hy, hys, hyt⟩ hadj.symm)
  apply hpq
  apply Subtype.ext
  apply SimpleGraph.Walk.ext_getVert
  intro k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp
    · rw [hKp.2, hKq.2]
  · rw [SimpleGraph.Walk.getVert_of_length_le _ (by omega), SimpleGraph.Walk.getVert_of_length_le _ (by omega)]

theorem part1 {V : Type u} {G : SimpleGraph V} {s t : V} (ι : Type v) :
    HasPacking (G := G) (s := s) (t := t) pathVertices ι ↔
      Subsingleton ι ∧ (Nonempty ι → G.Reachable s t) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hsub : Subsingleton ι := by
      refine ⟨fun i j => ?_⟩
      by_contra hij
      have hne : f i ≠ f j := fun h => hij (f.injective h)
      have hna := hf hij
      by_cases hst : s = t
      · subst hst
        exact hne ((SimpleGraph.Path.loop_eq _).trans (SimpleGraph.Path.loop_eq _).symm)
      · have hnn : ¬ (f i).val.Nil := SimpleGraph.Walk.not_nil_of_ne hst
        have hadj := SimpleGraph.Walk.adj_snd hnn
        have hc : (f i).val.snd ∈ pathVertices (f i) := SimpleGraph.Walk.getVert_mem_support _ _
        have hs : s ∈ pathVertices (f j) := SimpleGraph.Walk.start_mem_support _
        exact hna hc hs hadj.symm
    exact ⟨hsub, fun ⟨i⟩ => ⟨(f i).val⟩⟩
  · rintro ⟨hsub, hr⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · exact ⟨Function.Embedding.ofIsEmpty, fun i => isEmptyElim i⟩
    · obtain ⟨w⟩ := hr ⟨i0⟩
      refine ⟨⟨fun _ => w.toPath, Function.injective_of_subsingleton _⟩, fun i j hij => ?_⟩
      exact absurd (Subsingleton.elim i j) hij

theorem part2b {V : Type u} {G : SimpleGraph V} {s t : V} (ι : Type v) :
    HasPacking (G := G) (s := s) (t := t) internalVertices ι ↔
      HasIndependentSet (conflictGraph (G := G) (s := s) (t := t) internalVertices) ι := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    simp only [conflictGraph, SimpleGraph.fromRel_adj]
    rintro ⟨-, h | h⟩
    · exact h (hf hij)
    · exact h (hf hij.symm)
  · rintro ⟨f, hf⟩
    refine ⟨f, fun i j hij => ?_⟩
    rw [SimpleGraph.isIndepSet_iff] at hf
    have := hf ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hij (f.injective h))
    simp only [conflictGraph, SimpleGraph.fromRel_adj] at this
    by_contra hna
    exact this ⟨fun h => hij (f.injective h), Or.inl hna⟩

theorem adj_ll {V : Type u} {G : SimpleGraph V} {x y : V} :
    (terminalExtension G).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  simp only [terminalExtension, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Sum.inl.inj e), Or.inl h⟩

theorem adj_rl {V : Type u} {G : SimpleGraph V} {b : Bool} {x : V} :
    (terminalExtension G).Adj (Sum.inr b) (Sum.inl x) := by
  simp [terminalExtension, SimpleGraph.fromRel_adj]

theorem adj_lr {V : Type u} {G : SimpleGraph V} {b : Bool} {x : V} :
    (terminalExtension G).Adj (Sum.inl x) (Sum.inr b) := adj_rl.symm

theorem not_adj_rr {V : Type u} {G : SimpleGraph V} {b b' : Bool} :
    ¬ (terminalExtension G).Adj (Sum.inr b) (Sum.inr b') := by
  simp [terminalExtension, SimpleGraph.fromRel_adj]

theorem part3 {V : Type u} {G : SimpleGraph V} (ι : Type v) :
    HasIndependentSet G ι ↔
      HasPacking (G := terminalExtension G) (s := Sum.inr false) (t := Sum.inr true)
        internalVertices ι := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    have key : ∀ x : V, ∃ p : (terminalExtension G).Path (Sum.inr false) (Sum.inr true),
        p.val.support = [Sum.inr false, Sum.inl x, Sum.inr true] := by
      intro x
      have hpath : (SimpleGraph.Walk.cons (adj_rl (G := G) (b := false) (x := x))
          (SimpleGraph.Walk.cons (adj_lr (G := G) (b := true) (x := x)) SimpleGraph.Walk.nil)).IsPath := by
        simp [SimpleGraph.Walk.isPath_def]
      exact ⟨⟨_, hpath⟩, rfl⟩
    choose P hP using key
    have hint : ∀ x : V, internalVertices (P x) = {Sum.inl x} := by
      intro x
      ext a
      simp only [internalVertices, Set.mem_ofPred_eq, hP, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h | h, h1, h2⟩
        · exact absurd h h1
        · exact h
        · exact absurd h h2
      · rintro rfl
        simp
    have hinj : Function.Injective (fun i => P (g i)) := by
      intro i j h
      have h2 := congrArg (fun p => p.val.support) h
      simp only [hP] at h2
      have : (Sum.inl (g i) : V ⊕ Bool) = Sum.inl (g j) := by
        simpa using h2
      exact g.injective (Sum.inl.inj this)
    refine ⟨⟨fun i => P (g i), hinj⟩, fun i j hij => ?_⟩
    intro a b ha hb
    have ha : a ∈ internalVertices (P (g i)) := ha
    have hb : b ∈ internalVertices (P (g j)) := hb
    simp only [hint, Set.mem_singleton_iff] at ha hb
    subst ha
    subst hb
    rw [adj_ll]
    exact hg ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hij (g.injective h))
  · rintro ⟨F, hF⟩
    have hnil : ∀ i, ¬ (F i).val.Nil := fun i =>
      SimpleGraph.Walk.not_nil_of_ne (by simp)
    have hex : ∀ i, ∃ x : V, (F i).val.snd = Sum.inl x := by
      intro i
      have hadj := SimpleGraph.Walk.adj_snd (hnil i)
      cases h : (F i).val.snd with
      | inl x => exact ⟨x, rfl⟩
      | inr b =>
        rw [h] at hadj
        exact absurd hadj not_adj_rr
    choose x hx using hex
    have hmem : ∀ i, (Sum.inl (x i) : V ⊕ Bool) ∈ internalVertices (F i) := by
      intro i
      refine ⟨?_, by simp, by simp⟩
      rw [← hx i]
      exact SimpleGraph.Walk.getVert_mem_support _ _
    have hxinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      have hFne : F i ≠ F j := fun h => hne (F.injective h)
      have hna := hF hne
      have hd := lemmaD (F i) (F j) hFne hna
      refine Set.disjoint_left.1 hd (hmem i) ?_
      rw [hij]
      exact hmem j
    refine ⟨⟨x, hxinj⟩, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    intro hadj
    exact hF hij (hmem i) (hmem j) (adj_ll.2 hadj)

theorem assembly : type_of% @OMA.S_mo_172770.main := by
  refine ⟨fun V G s t ι => part1 ι, fun V G s t => ⟨lemmaD, fun ι => part2b ι⟩,
    fun V G ι => part3 ι⟩

end OMA.Aux_mo_172770

theorem OMA.solution : type_of% @OMA.S_mo_172770.main := OMA.Aux_mo_172770.assembly
