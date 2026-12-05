import OMAReductions.R_opg_chords_of_longest_cycles_R2
import Mathlib

/-!
Thomassen's Chord Conjecture on Non-Hamiltonian `3`-Connected Graphs (`OMA.R_opg_chords_of_longest_cycles_R2.H2`):
minimum degree `3`, internal-cycle-vertex chord theorem, and Thomassen's cubic split.

-- Credit: @LAPRAI, @dogaozden

Proves `OMA.R_opg_chords_of_longest_cycles_R2.H2` unconditionally whenever a longest cycle `c` in a
`3`-connected graph `G` contains a vertex `x ∈ c.support` whose `G`-neighborhood lies wholly inside
`c.support` (establishing `3 ≤ G.degree x` from `3`-connectivity and showing at most `2` neighbors of `x`
can be joined to `x` by edges of `c`), and splits remaining dominating-complement instances (`∀ x ∈ c.support,
∃ y ∉ c.support, G.Adj x y`) into Thomassen's 1997 cubic theorem (`H1`, `G.IsRegularOfDegree 3`) and
non-cubic `3`-connected non-Hamiltonian graphs (`H2`, `¬ G.IsRegularOfDegree 3`).
-/

namespace OMA.R_opg_chords_of_longest_cycles_R2_H2_R1

open OMA.S_opg_chords_of_longest_cycles

private lemma walk_start_mem {V : Type} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    a ∈ w.support := by
  cases w <;> simp

private lemma walk_end_mem {V : Type} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    b ∈ w.support := by
  induction w with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private lemma not_mem_edges_of_not_mem_support {V : Type} {G : SimpleGraph V}
    {a b x : V} (w : G.Walk a b) (hx : x ∉ w.support) (y : V) :
    s(x, y) ∉ w.edges := by
  induction w with
  | nil => simp
  | @cons a₁ v b₁ _ p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ih hx.2⟩
      rw [Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hx.1 rfl
      · exact hx.2 (walk_start_mem p)

private lemma start_incident_le_one {V : Type} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.support.Nodup) :
    ∃ z : V, ∀ y : V, s(a, y) ∈ w.edges → y = z := by
  cases w with
  | nil => exact ⟨a, fun y hy => by simp at hy⟩
  | @cons _ v _ hav p =>
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      refine ⟨v, fun y hy => ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
      rcases hy with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hav_eq, rfl⟩
        · rfl
        · exact False.elim (hav.ne hav_eq)
      · exact False.elim (not_mem_edges_of_not_mem_support p hw.1 y hmem)

private lemma end_incident_le_one {V : Type} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.support.Nodup) :
    ∃ z : V, ∀ y : V, s(b, y) ∈ w.edges → y = z := by
  induction w with
  | nil => exact ⟨a, fun y hy => by simp at hy⟩
  | @cons a₁ v b₁ _ p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      have hba : b₁ ≠ a₁ := fun h => hw.1 (h ▸ walk_end_mem p)
      cases p with
      | nil =>
          refine ⟨a₁, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_singleton, Sym2.eq_iff] at hy
          rcases hy with ⟨hb, _⟩ | ⟨_, rfl⟩
          · exact False.elim (hba hb)
          · rfl
      | @cons _ w₂ _ _ q =>
          have hbv : b₁ ≠ v := by
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
            exact fun h => hw.2.1 (h ▸ walk_end_mem q)
          obtain ⟨z, hz⟩ := ih hw.2
          refine ⟨z, fun y hy => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hb₁, _⟩ | ⟨hb₂, _⟩
            · exact False.elim (hba hb₁)
            · exact False.elim (hbv hb₂)
          · exact hz y hmem

private lemma nodup_walk_incident_le_two {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (hw : w.support.Nodup) (x : V) :
    ∃ z₁ z₂ : V, ∀ y : V, s(x, y) ∈ w.edges → y = z₁ ∨ y = z₂ := by
  induction w with
  | nil => exact ⟨x, x, fun y hy => by simp at hy⟩
  | @cons a₁ v b₁ hav p ih =>
      have hnodup_all : (SimpleGraph.Walk.cons hav p).support.Nodup := hw
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      by_cases hxa : x = a₁
      · subst hxa
        obtain ⟨z, hz⟩ := start_incident_le_one (SimpleGraph.Walk.cons hav p) hnodup_all
        exact ⟨z, z, fun y hy => Or.inl (hz y hy)⟩
      · by_cases hxv : x = v
        · subst hxv
          obtain ⟨z, hz⟩ := start_incident_le_one p hw.2
          refine ⟨a₁, z, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxa', _⟩ | ⟨_, rfl⟩
            · exact False.elim (hxa hxa')
            · exact Or.inl rfl
          · exact Or.inr (hz y hmem)
        · obtain ⟨z₁, z₂, hz⟩ := ih hw.2
          refine ⟨z₁, z₂, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxa', _⟩ | ⟨hxv', _⟩
            · exact False.elim (hxa hxa')
            · exact False.elim (hxv hxv')
          · exact hz y hmem

private lemma cycle_incident_le_two {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (x : V) :
    ∃ z₁ z₂ : V, ∀ y : V, s(x, y) ∈ c.edges → y = z₁ ∨ y = z₂ := by
  have hne_nil : c ≠ .nil := hc.ne_nil
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  cases c with
  | nil => exact False.elim (hne_nil rfl)
  | @cons _ v _ huv p =>
      have hp_nodup : p.support.Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using htail_nodup
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨z, hz⟩ := end_incident_le_one p hp_nodup
        refine ⟨v, z, fun y hy => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
        rcases hy with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨huv_eq, _⟩
          · exact Or.inl rfl
          · exact False.elim (huv.ne huv_eq)
        · exact Or.inr (hz y hmem)
      · by_cases hxv : x = v
        · subst hxv
          obtain ⟨z, hz⟩ := start_incident_le_one p hp_nodup
          refine ⟨u, z, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxu', _⟩ | ⟨_, rfl⟩
            · exact False.elim (hxu hxu')
            · exact Or.inl rfl
          · exact Or.inr (hz y hmem)
        · obtain ⟨z₁, z₂, hz⟩ := nodup_walk_incident_le_two p hp_nodup x
          refine ⟨z₁, z₂, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxu', _⟩ | ⟨hxv', _⟩
            · exact False.elim (hxu hxu')
            · exact False.elim (hxv hxv')
          · exact hz y hmem

private lemma three_le_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hk : IsKConnected G 3) (x : V) :
    3 ≤ (Finset.univ.filter (fun y : V => G.Adj x y)).card := by
  let S : Finset V := Finset.univ.filter (fun y : V => G.Adj x y)
  change 3 ≤ S.card
  by_contra hlt
  have hlt3 : S.card < 3 := Nat.lt_of_not_ge hlt
  have hxS : x ∉ S := fun hx => G.loopless.irrefl x (Finset.mem_filter.mp hx).2
  have hins_le : (insert x S).card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hxS]
    omega
  have hlt_univ : (insert x S).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt hins_le hk.1
  have hex_z : ∃ z : V, z ∉ insert x S := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ insert x S := fun z _ => hall z
    exact (not_le_of_gt hlt_univ) (Finset.card_le_card hsub)
  obtain ⟨z, hz_not⟩ := hex_z
  have hzx : z ≠ x := fun h => hz_not (h ▸ Finset.mem_insert_self x S)
  have hzS : z ∉ S := fun h => hz_not (Finset.mem_insert_of_mem h)
  have hconn := hk.2 S hlt3
  have hx_compl : x ∈ ((S : Set V))ᶜ := fun hx_mem => hxS (Finset.mem_coe.mp hx_mem)
  have hz_compl : z ∈ ((S : Set V))ᶜ := fun hz_mem => hzS (Finset.mem_coe.mp hz_mem)
  obtain ⟨w_ind⟩ := hconn.preconnected ⟨x, hx_compl⟩ ⟨z, hz_compl⟩
  cases w_ind with
  | nil => exact hzx rfl
  | @cons _ b _ hab _ =>
      have hxb : G.Adj x b.1 := hab
      exact b.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hxb⟩))

private lemma internal_vertex_hasChord {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk : IsKConnected G 3) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    {x : V} (hx_mem : x ∈ c.support) (hx_int : ∀ y : V, G.Adj x y → y ∈ c.support) :
    HasChord c := by
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  let Nx : Finset V := Finset.univ.filter (fun y : V => G.Adj x y)
  have h3 : 3 ≤ Nx.card := three_le_neighbors G hk x
  obtain ⟨z₁, z₂, hz12⟩ := cycle_incident_le_two c hc x
  have hex_y : ∃ y ∈ Nx, y ∉ ({z₁, z₂} : Finset V) := by
    by_contra hall
    push Not at hall
    have hsub : Nx ⊆ ({z₁, z₂} : Finset V) := hall
    have hle := Finset.card_le_card hsub
    have hle2 : ({z₁, z₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨y, hyNx, hy_not⟩ := hex_y
  have hxy : G.Adj x y := (Finset.mem_filter.mp hyNx).2
  refine ⟨x, y, hxy, hx_mem, hx_int y hxy, ?_⟩
  intro hedge
  rcases hz12 y hedge with rfl | rfl
  · exact hy_not (Finset.mem_insert_self _ _)
  · exact hy_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Thomassen's theorem (1997): every longest cycle in a cubic `3`-connected non-Hamiltonian graph whose vertices all have neighbors outside the cycle has a chord. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 → ¬ G.IsHamiltonian → G.IsRegularOfDegree 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      (∀ x ∈ c.support, ∃ y : V, G.Adj x y ∧ y ∉ c.support) →
      HasChord c

/-- Thomassen's chord conjecture for non-cubic `3`-connected non-Hamiltonian graphs when every cycle vertex has a neighbor outside the cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 → ¬ G.IsHamiltonian → ¬ G.IsRegularOfDegree 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      (∀ x ∈ c.support, ∃ y : V, G.Adj x y ∧ y ∉ c.support) →
      HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R2.H2 := by
  intro h1 h2 V _ _ G hk hH u c hlong
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases hdom : ∀ x ∈ c.support, ∃ y : V, G.Adj x y ∧ y ∉ c.support
  · by_cases hreg : G.IsRegularOfDegree 3
    · exact h1 V G hk hH hreg u c hlong hdom
    · exact h2 V G hk hH hreg u c hlong hdom
  · have hex_int : ∃ x ∈ c.support, ∀ y : V, G.Adj x y → y ∈ c.support := by
      by_contra hnone
      refine hdom fun x hx => ?_
      by_contra hno_out
      exact hnone ⟨x, hx, fun y hxy => by by_contra hy; exact hno_out ⟨y, hxy, hy⟩⟩
    rcases hex_int with ⟨x, hx_mem, hx_int⟩
    exact internal_vertex_hasChord G hk c hlong.1 hx_mem hx_int

end OMA.R_opg_chords_of_longest_cycles_R2_H2_R1
