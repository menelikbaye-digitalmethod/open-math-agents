import OMAStatements.S_arxiv_2509_18788
import Mathlib

/-!
# Reduction of arxiv-2509.18788 (arboreal-gas bunkbed inequality) to its post-conditioned form

The target is Conjecture 1.7 of Ayyer, Linusson and Ravichandran: for the arboreal gas on the
bunkbed graph of `G`, with every edge (posts included) of fugacity `lam`, the weight of the forests
joining `u₁` to `v₂` is at most the weight of the forests joining `u₁` to `v₁`.

Call `x` a post of the forest `F` when the vertical edge `s((x, 0), (x, 1))` belongs to `F`. Both
hypotheses are about the forests whose set of posts is exactly a given set `T`.

* `H1`: the inequality restricted to the forests with post set exactly `T`, where `T` is nonempty,
  `u ≠ v`, and neither `u` nor `v` is in `T`. This is the bunkbed inequality with a prescribed set
  of posts (Problem 2.5 of the paper, for the arboreal gas). Open.
* `H2`: the weight of the forests with post set exactly `T` joining `u₂` to `v₂` equals the weight
  of those joining `u₁` to `v₁`. This is the symmetry of the bunkbed graph under the exchange of
  the two levels, which fixes every post.

Proved here:

* `forestWeight_fiber`: the weight of any event is the sum over `T` of the weight of the event
  intersected with `post set = T` (conditioning on the posts).
* `level_eq_of_reachable`: a forest of the bunkbed graph without posts joins only vertices of the
  same level, so the left side vanishes for `T = ∅`.
* `conn_post_right`, `conn_post_left`: a post at `v` (at `u`) lets one move the endpoint between
  the levels. For `v ∈ T` the two sides are equal; for `u ∈ T` they are equal by `H2`.
* `forestWeight_mono`: monotonicity in the event, which also settles `u = v`.
-/

namespace OMA.R_arxiv_2509_18788_R1

open OMA.S_arxiv_2509_18788

/-- The bunkbed inequality for forests whose post set is exactly `T`, with `T` nonempty, `u ≠ v`
and no post at `u` or at `v`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
    ∀ (T : Finset V) (u v : V), T.Nonempty → u ≠ v → u ∉ T → v ∉ T →
      forestWeight G lam (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧
          Conn F (u, 0) (v, 1)) ≤
        forestWeight G lam (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧
          Conn F (u, 0) (v, 0))

/-- Exchange of the two levels: among the forests with post set exactly `T`, the weight of
`u₂ ↔ v₂` equals the weight of `u₁ ↔ v₁`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
    ∀ (T : Finset V) (u v : V),
      forestWeight G lam (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧
          Conn F (u, 1) (v, 1)) =
        forestWeight G lam (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧
          Conn F (u, 0) (v, 0))

/-- The weight is monotone in the event. Only edge sets of the bunkbed graph matter. -/
lemma forestWeight_mono {V : Type} [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    {E E' : Finset (Sym2 (V × Fin 2)) → Prop}
    (h : ∀ F : Finset (Sym2 (V × Fin 2)), (∀ e ∈ F, e ∈ (bunkbed G).edgeSet) → E F → E' F) :
    forestWeight G lam E ≤ forestWeight G lam E' := by
  unfold forestWeight
  refine Finset.sum_le_sum fun F hF => ?_
  have hsub : ∀ e ∈ F, e ∈ (bunkbed G).edgeSet := by
    intro e he
    have hmem := Finset.mem_powerset.mp hF he
    unfold SimpleGraph.edgeFinset Set.toFinset at hmem
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hmem
    exact a.property
  by_cases hE : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧ E F
  · have hE' : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧ E' F :=
      ⟨hE.1, h F hsub hE.2⟩
    rw [if_pos hE, if_pos hE']
  · rw [if_neg hE]
    by_cases hE' : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧ E' F
    · rw [if_pos hE']
      exact pow_nonneg hlam _
    · rw [if_neg hE']

/-- Events that agree on the edge sets of the bunkbed graph have the same weight. -/
lemma forestWeight_congr {V : Type} [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    {E E' : Finset (Sym2 (V × Fin 2)) → Prop}
    (h : ∀ F : Finset (Sym2 (V × Fin 2)), (∀ e ∈ F, e ∈ (bunkbed G).edgeSet) → (E F ↔ E' F)) :
    forestWeight G lam E = forestWeight G lam E' :=
  le_antisymm (forestWeight_mono G hlam fun F hF => (h F hF).mp)
    (forestWeight_mono G hlam fun F hF => (h F hF).mpr)

/-- Conditioning on the posts: the weight of an event is the sum, over all sets `T` of vertices,
of the weight of the event restricted to the forests whose post set is exactly `T`. -/
lemma forestWeight_fiber {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) (E : Finset (Sym2 (V × Fin 2)) → Prop) :
    forestWeight G lam E = ∑ T : Finset V, forestWeight G lam
      (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧ E F) := by
  unfold forestWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  have key : ∀ T : Finset V, (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ↔
      T = Finset.univ.filter (fun x : V => s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F) := by
    intro T
    constructor
    · intro h
      ext x
      exact ⟨fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mpr hx⟩,
        fun hx => (h x).mp (Finset.mem_filter.mp hx).2⟩
    · rintro rfl x
      exact ⟨fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        fun hx => (Finset.mem_filter.mp hx).2⟩
  rw [Finset.sum_eq_single
    (Finset.univ.filter (fun x : V => s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F))]
  · by_cases hE : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧ E F
    · have hE' : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
          ((∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔
            x ∈ Finset.univ.filter (fun x : V => s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F)) ∧
            E F) := ⟨hE.1, (key _).mpr rfl, hE.2⟩
      rw [if_pos hE, if_pos hE']
    · have hE' : ¬ ((SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
          ((∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔
            x ∈ Finset.univ.filter (fun x : V => s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F)) ∧
            E F)) := fun h => hE ⟨h.1, h.2.2⟩
      rw [if_neg hE, if_neg hE']
  · intro T _ hT
    exact if_neg fun h => hT ((key T).mp h.2.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An edge of a forest of the bunkbed graph that has no posts joins two vertices of the same
level. -/
lemma level_eq_of_adj {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 (V × Fin 2))}
    (hF : ∀ e ∈ F, e ∈ (bunkbed G).edgeSet)
    (hno : ∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∉ F) {a b : V × Fin 2}
    (hab : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj a b) : a.2 = b.2 := by
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  obtain ⟨hmem, -⟩ := hab
  have hmemF : s(a, b) ∈ F := Finset.mem_coe.mp hmem
  have hadj : (bunkbed G).Adj a b := by
    simpa only [SimpleGraph.mem_edgeSet] using hF _ hmemF
  by_contra hlev
  have h1 : a.1 = b.1 := by
    unfold bunkbed at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨-, (⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩)⟩
    · exact h
    · exact absurd h hlev
    · exact h.symm
    · exact absurd h.symm hlev
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  dsimp only at h1 hlev
  subst h1
  have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) :=
    (by decide : ∀ i j : Fin 2, ¬ i = j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j hlev
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hno x hmemF
  · refine hno x ?_
    rw [Sym2.eq_swap]
    exact hmemF

/-- A forest of the bunkbed graph that has no posts joins only vertices of the same level. -/
lemma level_eq_of_reachable {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 (V × Fin 2))}
    (hF : ∀ e ∈ F, e ∈ (bunkbed G).edgeSet)
    (hno : ∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∉ F) {a b : V × Fin 2}
    (h : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Reachable a b) : a.2 = b.2 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (level_eq_of_adj hF hno hadj).trans ih

/-- A post at `v` in `F` lets the right endpoint change level. -/
lemma conn_post_right {V : Type} {F : Finset (Sym2 (V × Fin 2))} {v : V}
    (hv : s((v, (0 : Fin 2)), (v, (1 : Fin 2))) ∈ F) (x : V × Fin 2) :
    Conn F x (v, 1) ↔ Conn F x (v, 0) := by
  have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj (v, 0) (v, 1) := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr hv, fun h => (by decide : ¬ ((0 : Fin 2) = 1)) (congrArg Prod.snd h)⟩
  unfold Conn
  exact ⟨fun h => h.trans hadj.reachable.symm, fun h => h.trans hadj.reachable⟩

/-- A post at `u` in `F` lets the left endpoint change level. -/
lemma conn_post_left {V : Type} {F : Finset (Sym2 (V × Fin 2))} {u : V}
    (hu : s((u, (0 : Fin 2)), (u, (1 : Fin 2))) ∈ F) (y : V × Fin 2) :
    Conn F (u, 0) y ↔ Conn F (u, 1) y := by
  have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj (u, 0) (u, 1) := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr hu, fun h => (by decide : ¬ ((0 : Fin 2) = 1)) (congrArg Prod.snd h)⟩
  unfold Conn
  exact ⟨fun h => hadj.reachable.symm.trans h, fun h => hadj.reachable.trans h⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_18788.main := by
  intro h1 h2 V _ _ G lam hlam u v
  rw [forestWeight_fiber G lam (fun F => Conn F (u, 0) (v, 1)),
    forestWeight_fiber G lam (fun F => Conn F (u, 0) (v, 0))]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases huv : u = v
  · subst huv
    exact forestWeight_mono G hlam.le fun F _ h => ⟨h.1, SimpleGraph.Reachable.refl _⟩
  by_cases hv : v ∈ T
  · exact le_of_eq (forestWeight_congr G hlam.le fun F _ =>
      and_congr_right fun hP => conn_post_right ((hP v).mpr hv) (u, 0))
  by_cases hu : u ∈ T
  · rw [← h2 V G lam hlam T u v]
    exact le_of_eq (forestWeight_congr G hlam.le fun F _ =>
      and_congr_right fun hP => conn_post_left ((hP u).mpr hu) (v, 1))
  by_cases hT : T.Nonempty
  · exact h1 V G lam hlam T u v hT huv hu hv
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    refine forestWeight_mono G hlam.le fun F hF h =>
      absurd ?_ (by decide : ¬ ((0 : Fin 2) = 1))
    exact level_eq_of_reachable hF (fun x hx => by simpa using (h.1 x).mp hx) h.2

end OMA.R_arxiv_2509_18788_R1
