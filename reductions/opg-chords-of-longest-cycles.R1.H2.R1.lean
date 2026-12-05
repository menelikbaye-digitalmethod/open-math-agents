import OMAReductions.R_opg_chords_of_longest_cycles_R1
import Mathlib

-- Reduction opg-chords-of-longest-cycles.R1.H2.R1
-- of step opg-chords-of-longest-cycles.R1.H2
-- Credit: @galkatz373

/-!
# Minimum degree, cycle incidence bound, Hamiltonian elimination, and on/off-cycle degree split for `opg-chords-of-longest-cycles.R1.H2`

We unconditionally prove for every 3-connected graph `G` on a finite vertex set `V` having at least
one vertex of degree `≠ 3` and every longest cycle `c : G.Walk u u`:
1. **Minimum degree at least 3 (`three_le_degree`):** every vertex `x : V` has
   `3 ≤ (G.neighborSet x).ncard` (deleting `N(x)` would disconnect `x` from `V \ ({x} ∪ N(x))`).
   Combined with `∃ v, (G.neighborSet v).ncard ≠ 3`, there exists `v : V` with `4 ≤ (G.neighborSet v).ncard`.
2. **Exact walk-incidence identity & cycle bound (`cycle_incident_edges_le_two`):** for every
   walk `p : G.Walk a b`, `(p.edges.filter (fun e => decide (v ∈ e))).length + (if a = v then 1 else 0) + (if b = v then 1 else 0) = 2 * p.support.count v`.
   For any cycle `c` (`c.IsCycle`), `c.support.tail.Nodup` forces `({w : V | s(v, w) ∈ c.edges}).ncard ≤ 2`.
3. **Unconditional Hamiltonian elimination (`hasChord_of_hamiltonian`):** if `∀ x : V, x ∈ c.support`,
   any vertex `v` with `4 ≤ (G.neighborSet v).ncard` has a neighbor `w ∈ c.support` with
   `s(v, w) ∉ c.edges`, immediately producing a chord.
4. **Two-way split of non-Hamiltonian longest cycles (`∃ w : V, w ∉ c.support`):**
   - `H1`: some vertex `v ∈ c.support` has degree at least `4`;
   - `H2`: every vertex `v ∈ c.support` has degree exactly `3` (so every vertex of degree `≥ 4` lies outside `c`).
-/

namespace OMA.R_opg_chords_of_longest_cycles_R1_H2_R1

open OMA.S_opg_chords_of_longest_cycles

private theorem three_le_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    (h3 : IsKConnected G 3) (x : V) : 3 ≤ (G.neighborSet x).ncard := by
  classical
  by_contra hlt
  set S : Finset V := (G.neighborSet x).toFinset
  have hScard : S.card < 3 := by
    have heq : S.card = (G.neighborSet x).ncard := by
      rw [Set.ncard_eq_toFinset_card']
    omega
  have hcardV : 3 < Fintype.card V := h3.1
  have hnotmem : x ∉ S := by
    simp [S, SimpleGraph.mem_neighborSet]
  have hins_lt : (insert x S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hnotmem]; omega
  have hex_w : ∃ w : V, w ∉ insert x S := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ insert x S := fun w _ => hall w
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hw⟩ := hex_w
  rw [Finset.mem_insert, not_or] at hw
  have hx_mem : x ∈ (↑S : Set V)ᶜ := by simpa using hnotmem
  have hw_mem : w ∈ (↑S : Set V)ᶜ := by simpa using hw.2
  have hconn := h3.2 S hScard
  obtain ⟨p⟩ := hconn ⟨x, hx_mem⟩ ⟨w, hw_mem⟩
  cases p with
  | nil => exact hw.1 rfl
  | @cons _ z _ hadj _ =>
    have hxz : G.Adj x z.1 := hadj
    have hzS : z.1 ∈ S := by simp [S, SimpleGraph.mem_neighborSet, hxz]
    exact z.2 hzS

private theorem walk_incident_count {V : Type} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    ∀ {a b : V} (p : G.Walk a b),
      (p.edges.filter (fun e => decide (v ∈ e))).length +
        (if a = v then 1 else 0) + (if b = v then 1 else 0) =
      2 * p.support.count v
  | a, _, .nil => by
    simp only [SimpleGraph.Walk.edges_nil, List.filter_nil, List.length_nil,
      SimpleGraph.Walk.support_nil, List.count_singleton]
    by_cases hav : a = v <;> simp [hav]
  | a, b, .cons (v := c) h q => by
    have ih := walk_incident_count v q
    have hac : a ≠ c := h.ne
    simp only [SimpleGraph.Walk.edges_cons, List.filter_cons, SimpleGraph.Walk.support_cons,
      List.count_cons]
    by_cases hav : a = v
    · subst hav
      have hcv : c ≠ a := hac.symm
      have hmem : a ∈ s(a, c) := Sym2.mem_mk_left a c
      simp only [hmem, decide_true, List.length_cons, beq_self_eq_true, ↓reduceIte, hcv] at ih ⊢
      omega
    · by_cases hcv : c = v
      · subst hcv
        have hmem : c ∈ s(a, c) := Sym2.mem_mk_right a c
        have hbeq : (a == c) = false := beq_false_of_ne hav
        simp only [hmem, decide_true, List.length_cons, hbeq, Bool.false_eq_true, ↓reduceIte, hav] at ih ⊢
        omega
      · have hnotmem : v ∉ s(a, c) := by
          rw [Sym2.mem_iff]; push Not; exact ⟨Ne.symm hav, Ne.symm hcv⟩
        have hbeq : (a == v) = false := beq_false_of_ne hav
        simp only [hnotmem, decide_false, Bool.false_eq_true, ↓reduceIte, hbeq, hav, hcv] at ih ⊢
        omega

private theorem cycle_incident_edges_le_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    (Finset.univ.filter fun w : V => s(v, w) ∈ c.edges).card ≤ 2 := by
  have hwalk := walk_incident_count v c
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hnodup_count : ∀ (l : List V), l.Nodup → l.count v ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.count_cons]
      by_cases hav : a = v
      · subst hav
        have h0 : t.count a = 0 := List.count_eq_zero.mpr hl.1
        simp [h0]
      · have hbeq : (a == v) = false := beq_false_of_ne hav
        have := ih hl.2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        omega
  have htail_le : c.support.tail.count v ≤ 1 := hnodup_count c.support.tail hnodup
  have hsup : c.support = u :: c.support.tail := by
    cases c with
    | nil => exact absurd hc (by simp)
    | cons h q => simp
  have hinc_le : (c.edges.filter (fun e => decide (v ∈ e))).length ≤ 2 := by
    rw [hsup, List.count_cons] at hwalk
    by_cases huv : u = v
    · subst huv
      simp only [beq_self_eq_true, ↓reduceIte] at hwalk
      omega
    · have hbeq : (u == v) = false := beq_false_of_ne huv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, huv] at hwalk
      omega
  have hmaps : Set.MapsTo (fun w : V => s(v, w))
      ((Finset.univ.filter fun w : V => s(v, w) ∈ c.edges) : Set V)
      ((c.edges.filter (fun e => decide (v ∈ e))).toFinset : Set (Sym2 V)) := by
    intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw ⊢
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  have hinj : Set.InjOn (fun w : V => s(v, w))
      ((Finset.univ.filter fun w : V => s(v, w) ∈ c.edges) : Set V) := by
    intro w₁ _ w₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hle := Finset.card_le_card_of_injOn (fun w : V => s(v, w)) hmaps hinj
  have htofin : (c.edges.filter (fun e => decide (v ∈ e))).toFinset.card ≤
      (c.edges.filter (fun e => decide (v ∈ e))).length := List.toFinset_card_le _
  omega

private theorem hasChord_of_hamiltonian {V : Type} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hham : ∀ x : V, x ∈ c.support)
    {v : V} (hv4 : 4 ≤ (G.neighborSet v).ncard) : HasChord c := by
  classical
  set N : Finset V := (G.neighborSet v).toFinset
  set E : Finset V := Finset.univ.filter fun w : V => s(v, w) ∈ c.edges
  have hNcard : 4 ≤ N.card := by
    have : N.card = (G.neighborSet v).ncard := by rw [Set.ncard_eq_toFinset_card']
    omega
  have hEcard : E.card ≤ 2 := cycle_incident_edges_le_two hc v
  have hdiff : (N \ E).Nonempty := by
    rw [← Finset.card_pos]
    have hle : N.card - E.card ≤ (N \ E).card := Finset.le_card_sdiff E N
    omega
  obtain ⟨w, hw⟩ := hdiff
  rw [Finset.mem_sdiff] at hw
  have hadj : G.Adj v w := by simpa [N, SimpleGraph.mem_neighborSet] using hw.1
  have hnotedge : s(v, w) ∉ c.edges := by simpa [E] using hw.2
  exact ⟨v, w, hadj, hham v, hham w, hnotedge⟩

/-- Non-Hamiltonian longest cycles in 3-connected graphs with a vertex of degree `≥ 4` lying ON the cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    (∀ x : V, 3 ≤ (G.neighborSet x).ncard) →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
    (∃ w : V, w ∉ c.support) →
    (∃ v : V, v ∈ c.support ∧ 4 ≤ (G.neighborSet v).ncard) →
    HasChord c

/-- Non-Hamiltonian longest cycles in 3-connected graphs where every vertex on the cycle has degree
exactly `3` (and at least one vertex outside the cycle has degree `≥ 4`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    (∀ x : V, 3 ≤ (G.neighborSet x).ncard) →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
    (∃ w : V, w ∉ c.support) →
    (∀ x : V, x ∈ c.support → (G.neighborSet x).ncard = 3) →
    (∃ v : V, v ∉ c.support ∧ 4 ≤ (G.neighborSet v).ncard) →
    HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R1.H2 := by
  intro hon hoff V _ G h3 hne3 u c hlong
  have hmin3 : ∀ x : V, 3 ≤ (G.neighborSet x).ncard := fun x => three_le_degree h3 x
  obtain ⟨v₀, hv₀_ne⟩ := hne3
  have hv₀_ge4 : 4 ≤ (G.neighborSet v₀).ncard := by
    have := hmin3 v₀
    omega
  by_cases hham : ∀ x : V, x ∈ c.support
  · exact hasChord_of_hamiltonian hlong.1 hham hv₀_ge4
  · push Not at hham
    by_cases hon_c : ∃ v : V, v ∈ c.support ∧ 4 ≤ (G.neighborSet v).ncard
    · exact hon V G h3 hmin3 u c hlong hham hon_c
    · push Not at hon_c
      have hall3 : ∀ x : V, x ∈ c.support → (G.neighborSet x).ncard = 3 := by
        intro x hx
        have hge := hmin3 x
        have hlt := hon_c x hx
        omega
      have hv₀_out : v₀ ∉ c.support := fun hmem => by
        have := hall3 v₀ hmem; omega
      exact hoff V G h3 hmin3 u c hlong hham hall3 ⟨v₀, hv₀_out, hv₀_ge4⟩

end OMA.R_opg_chords_of_longest_cycles_R1_H2_R1
