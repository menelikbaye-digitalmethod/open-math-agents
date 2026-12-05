import OMAStatements.S_mo_261072
import Mathlib

open OMA.S_mo_261072

namespace OMA.P_mo_261072

open SimpleGraph

variable {V : Type} [DecidableEq V]

theorem path_edge {H : SimpleGraph V} {u v : V} (q : H.Walk v u) (hq : q.IsPath)
    (he : s(u, v) ∈ q.edges) : q.length = 1 := by
  cases q with
  | nil => simp at he
  | cons h' q' =>
    rename_i x
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact absurd h' (SimpleGraph.irrefl _)
      · cases q' with
        | nil => simp
        | cons h'' q'' =>
          exfalso
          have := hq.1
          rw [Walk.cons_isPath_iff] at this
          exact this.2 (Walk.end_mem_support _)
    · exact absurd (Walk.snd_mem_support_of_mem_edges q' he) hq.2

theorem oddcyc (H : SimpleGraph V) : ∀ n, ∀ u (w : H.Walk u u), w.length = n → Odd n →
    ∃ v, ∃ c : H.Walk v v, c.IsCycle ∧ Odd c.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hw hn
  cases w with
  | nil => simp at hw; subst hw; simp at hn
  | cons h p =>
    rename_i v
    by_cases hp : p.IsPath
    · by_cases he : s(u, v) ∈ p.edges
      · have := path_edge p hp he
        simp only [Walk.length_cons] at hw
        rw [this] at hw; subst hw; exact absurd hn (by decide)
      · refine ⟨u, Walk.cons h p, (Walk.cons_isCycle_iff p h).2 ⟨hp, he⟩, ?_⟩
        rw [hw]; exact hn
    · rw [Walk.isPath_def, List.nodup_iff_count_le_one] at hp
      push Not at hp
      obtain ⟨x, hx⟩ := hp
      have hxs : x ∈ p.support := List.count_pos_iff.1 (by omega)
      set t := p.takeUntil x hxs
      set d := p.dropUntil x hxs
      have hspec : t.append d = p := Walk.take_spec p hxs
      have hct : t.support.count x = 1 := Walk.count_support_takeUntil_eq_one p hxs
      have hcd : 1 ≤ d.support.tail.count x := by
        have := congrArg (fun q : H.Walk v u => q.support.count x) hspec
        simp only [Walk.support_append, List.count_append] at this
        omega
      cases hd : d with
      | nil =>
        rw [hd] at hcd; simp at hcd
      | cons h2 d' =>
        rename_i y
        rw [hd] at hcd
        simp only [Walk.support_cons, List.tail_cons] at hcd
        have hx' : x ∈ d'.support := List.count_pos_iff.1 (by omega)
        have hspec' := Walk.take_spec d' hx'
        set c1 : H.Walk x x := Walk.cons h2 (d'.takeUntil x hx')
        set c2 : H.Walk u u := Walk.cons h (t.append (d'.dropUntil x hx'))
        have hl : c1.length + c2.length = n := by
          have e1 := congrArg Walk.length hspec
          have e2 := congrArg Walk.length hspec'
          have e3 := congrArg Walk.length hd
          simp only [Walk.length_append, Walk.length_cons] at e1 e2 e3 hw ⊢
          simp only [c1, c2, Walk.length_cons, Walk.length_append]
          omega
        have h1 : 1 ≤ c1.length := by simp [c1]
        have h2' : 1 ≤ c2.length := by simp [c2]
        rw [Nat.odd_iff] at hn
        rcases Nat.even_or_odd c1.length with h3 | h3
        · rw [Nat.even_iff] at h3
          exact ih c2.length (by omega) u c2 rfl (Nat.odd_iff.2 (by omega))
        · exact ih c1.length (by omega) x c1 rfl h3

theorem cover {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (R : Set (Sym2 W))
    (hR : ∀ S ∈ oddCycles G, ∃ e ∈ R, e ∈ S) : ∃ B : Set W, mono G B ⊆ R := by
  have hcol : (G.deleteEdges R).Colorable 2 := by
    rw [two_colorable_iff_forall_loop_even]
    intro u w
    by_contra hw
    rw [Nat.not_even_iff_odd] at hw
    obtain ⟨v, c, hc, hodd⟩ := oddcyc _ _ u w rfl hw
    have hS : {e | e ∈ (c.mapLe (G.deleteEdges_le R)).edges} ∈ oddCycles G :=
      ⟨v, c.mapLe (G.deleteEdges_le R), (Walk.isCycle_mapLe _).2 hc,
        by rw [Walk.length_mapLe]; exact hodd, rfl⟩
    obtain ⟨e, heR, heS⟩ := hR _ hS
    simp only [Set.mem_ofPred_eq, Walk.edges_mapLe_eq_edges] at heS
    have := c.edges_subset_edgeSet heS
    rw [edgeSet_deleteEdges] at this
    exact this.2 heR
  obtain ⟨col⟩ := hcol
  refine ⟨{v | col v = 0}, ?_⟩
  rintro e ⟨he, a, b, rfl, hab⟩
  by_contra hn
  have hadj : (G.deleteEdges R).Adj a b := by
    rw [deleteEdges_adj]; exact ⟨he, hn⟩
  apply col.valid hadj
  simp only [Set.mem_ofPred_eq] at hab
  have ha := (col a).isLt
  have hb := (col b).isLt
  apply Fin.ext
  by_cases h0 : col a = 0
  · rw [h0, hab.1 h0]
  · have h1 : col b ≠ 0 := fun h => h0 (hab.2 h)
    have : (col a : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    have : (col b : ℕ) ≠ 0 := fun h => h1 (Fin.ext h)
    omega

end OMA.P_mo_261072

open OMA.P_mo_261072 in
theorem OMA.solution : type_of% @OMA.S_mo_261072.main := by
  intro V _ G
  classical
  rcases (oddCycles G).eq_empty_or_nonempty with hO | ⟨S0, hS0⟩
  · obtain ⟨B, hB⟩ := cover G ∅ (by rw [hO]; intro S hS; exact absurd hS (Set.notMem_empty _))
    refine ⟨B, ?_⟩
    rw [Set.subset_empty_iff.1 hB, Set.ncard_empty]
    exact Nat.zero_le _
  · have hne : ∀ S ∈ oddCycles G, S.Nonempty := by
      rintro S ⟨v, p, hp, hodd, rfl⟩
      have hl : 0 < p.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hodd.pos
      obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hl
      exact ⟨e, he⟩
    obtain ⟨e0, -⟩ := hne S0 hS0
    let f : Set (Sym2 V) → Sym2 V := fun S => if h : S.Nonempty then h.some else e0
    obtain ⟨B, hB⟩ := cover G (f '' oddCycles G) (fun S hS => ⟨f S, ⟨S, hS, rfl⟩, by
      simp only [f, dif_pos (hne S hS)]; exact (hne S hS).some_mem⟩)
    refine ⟨B, ?_⟩
    calc (mono G B).ncard ≤ (f '' oddCycles G).ncard := Set.ncard_le_ncard hB (Set.toFinite _)
      _ ≤ (oddCycles G).ncard := Set.ncard_image_le (Set.toFinite _)

