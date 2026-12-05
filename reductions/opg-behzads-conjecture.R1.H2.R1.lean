import OMAReductions.R_opg_behzads_conjecture_R1
import Mathlib

-- Reduction opg-behzads-conjecture.R1.H2.R1
-- of step opg-behzads-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Degree elimination (`2 ≤ d`), total-coloring 2-SAT transfer, and Vizing Class-1 / Class-2 split for `opg-behzads-conjecture.R1.H2`

We unconditionally prove for every non-bipartite `d`-regular graph `G` on a finite nonempty vertex
set `V`:
1. **Minimum degree at least 2 (`two_le_d`):** `d = 0` (edgeless) and `d = 1` (disjoint union of
   isolated edges `K_2`, 2-colored via `Fintype.equivFin V`) are both bipartite (`G.Colorable 2`),
   contradicting `¬ G.IsBipartite`; hence `2 ≤ d` and `3 ≤ Fintype.card V`.
2. **Total-coloring to 2-SAT transfer (`of_total_coloring`):** any proper total `(d + 2)`-coloring
   `(cv, ce)` (`IsTotalColoring G cv ce`) yields the exact 2-SAT witness `(ce, a)` required by
   `opg-behzads-conjecture.R1.H2` by setting `a v false = cv v` and `a v true = other v` (the unique
   remaining spare color outside `cv v` and the `d` incident edge colors at `v`): because `cv` is a
   proper vertex coloring, the implication relation `forces` never transitions from `false` to `true`.
3. **Vizing Class-1 / Class-2 split:**
   - `H1`: Class 1 (`d`-edge-colorable) non-bipartite `d`-regular graphs (`2 ≤ d`);
   - `H2`: Class 2 (not `d`-edge-colorable) non-bipartite `d`-regular graphs (`2 ≤ d`).
-/

namespace OMA.R_opg_behzads_conjecture_R1_H2_R1

open OMA.S_opg_behzads_conjecture

private theorem two_le_d {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hnb : ¬ G.IsBipartite) : 2 ≤ d := by
  by_contra hlt
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro v w hvw
    exfalso
    have h0 : (G.neighborFinset v).card = 0 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hmem : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hvw
    exact Finset.notMem_empty w (Finset.card_eq_zero.mp h0 ▸ hmem)
  · apply hnb
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have huniq : ∀ v : V, ∃! w : V, G.Adj v w := by
      intro v
      have h1 : (G.neighborFinset v).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      refine ⟨w, (SimpleGraph.mem_neighborFinset G v w).mp (by rw [hw]; simp), fun y hy => ?_⟩
      have : y ∈ ({w} : Finset V) := hw ▸ (SimpleGraph.mem_neighborFinset G v y).mpr hy
      exact Finset.mem_singleton.mp this
    choose partner hpart_adj hpart_uniq using huniq
    refine ⟨SimpleGraph.Coloring.mk (fun v => if e v < e (partner v) then (0 : Fin 2) else 1) ?_⟩
    intro v w hvw
    have hw_eq : w = partner v := hpart_uniq v w hvw
    have hv_eq : v = partner w := hpart_uniq w v hvw.symm
    have hne : e v ≠ e w := fun h => hvw.ne (e.injective h)
    rw [← hw_eq, ← hv_eq]
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hnot : ¬ (e w < e v) := not_lt.mpr (le_of_lt hlt')
      simp [hlt', hnot]
    · have hnot : ¬ (e v < e w) := not_lt.mpr (le_of_lt hgt')
      simp [hgt', hnot]

private theorem forces_stays_false {V : Type} {G : SimpleGraph V} {d : ℕ}
    {a : V → Bool → Fin (d + 2)}
    (hproper : ∀ u v : V, G.Adj u v → a u false ≠ a v false) :
    ∀ {p q : V × Bool},
      Relation.ReflTransGen (fun x y : V × Bool => G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)) p q →
      p.2 = false → q.2 = false := by
  intro p q hrt
  induction hrt with
  | refl => exact id
  | @tail y z _ hstep ih =>
    intro hp
    have hy : y.2 = false := ih hp
    rcases hstep with ⟨hadj, heq⟩
    rw [hy] at heq
    cases hz : z.2 with
    | false => rfl
    | true =>
      rw [hz] at heq
      exact absurd heq (hproper y.1 z.1 hadj)

private theorem of_total_coloring {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    {cv : V → Fin (d + 2)} {ce : G.edgeSet → Fin (d + 2)}
    (htot : IsTotalColoring G cv ce) :
    ∃ (ce' : G.edgeSet → Fin (d + 2)) (a : V → Bool → Fin (d + 2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce' e ≠ ce' f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce' e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))) := by
  classical
  have hex_spare : ∀ v : V, ∃ c : Fin (d + 2),
      c ≠ cv v ∧ ∀ (e : G.edgeSet), v ∈ (e : Sym2 V) → c ≠ ce e := by
    intro v
    let incCols : Finset (Fin (d + 2)) :=
      (G.neighborFinset v).attach.image fun w =>
        ce ⟨s(v, w.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v w.1).mp w.2)⟩
    let used : Finset (Fin (d + 2)) := insert (cv v) incCols
    have hcard : used.card ≤ d + 1 := by
      calc used.card ≤ incCols.card + 1 := Finset.card_insert_le _ _
        _ ≤ (G.neighborFinset v).attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.neighborFinset v).card + 1 := by rw [Finset.card_attach]
        _ = d + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hnonempty : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : Finset.univ.card - used.card ≤ (Finset.univ \ used).card :=
        Finset.le_card_sdiff used Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      omega
    obtain ⟨c, hc⟩ := hnonempty
    rw [Finset.mem_sdiff] at hc
    refine ⟨c, ?_, ?_⟩
    · intro hcv; exact hc.2 (by simp [used, hcv])
    · intro e hve hce
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
      have hvw : G.Adj v w := by
        have := e.2
        rw [hw] at this
        exact G.mem_edgeSet.mp this
      have he_eq : e = ⟨s(v, w), hvw⟩ := Subtype.ext hw
      apply hc.2
      simp only [used, Finset.mem_insert, incCols, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      right
      refine ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw, ?_⟩
      rw [← he_eq, hce]
  choose spare hspare_v hspare_e using hex_spare
  let a : V → Bool → Fin (d + 2) := fun v b => match b with
    | false => cv v
    | true => spare v
  refine ⟨ce, a, htot.2.1, ?_, ?_, ?_⟩
  · intro v; exact (hspare_v v).symm
  · intro e v hv b
    cases b with
    | false => exact htot.2.2 e v hv
    | true => exact (hspare_e v e hv).symm
  · dsimp only
    intro v ⟨hft, _⟩
    have hfalse := forces_stays_false (a := a) (fun u w hadj => htot.1 u w hadj) hft rfl
    exact Bool.noConfusion hfalse

/-- Class 1 (`d`-edge-colorable) non-bipartite `d`-regular graphs (`2 ≤ d`) admit a proper total
`(d + 2)`-coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → 3 ≤ Fintype.card V → G.IsRegularOfDegree d → ¬ G.IsBipartite →
    Nonempty (G.lineGraph.Coloring (Fin d)) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

/-- Class 2 (not `d`-edge-colorable) non-bipartite `d`-regular graphs (`2 ≤ d`) admit a proper
total `(d + 2)`-coloring. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → 3 ≤ Fintype.card V → G.IsRegularOfDegree d → ¬ G.IsBipartite →
    ¬ Nonempty (G.lineGraph.Coloring (Fin d)) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1.H2 := by
  intro hclass1 hclass2 V _ hne G _ d hreg hnb
  have hd2 : 2 ≤ d := two_le_d G hreg hnb
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨v⟩ := hne
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    rw [hreg v] at hlt
    omega
  by_cases h1 : Nonempty (G.lineGraph.Coloring (Fin d))
  · obtain ⟨cv, ce, htot⟩ := hclass1 V G d hd2 hcard3 hreg hnb h1
    exact of_total_coloring G hreg htot
  · obtain ⟨cv, ce, htot⟩ := hclass2 V G d hd2 hcard3 hreg hnb h1
    exact of_total_coloring G hreg htot

end OMA.R_opg_behzads_conjecture_R1_H2_R1
