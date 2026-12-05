import OMAStatements.S_opg_strong_edge_colouring_conjecture
import Mathlib

/-!
# Strong edge colouring: components with a vertex of degree at most two, cubic graphs, the rest

Credit: @mht77

The target (Erdős–Nešetřil) says that a finite graph of maximum degree `Δ` has a strong
edge-colouring with at most `5Δ²/4` colours (`Δ` even) or `(5Δ² - 2Δ + 1)/4` colours (`Δ` odd).
For `Δ = 0, 1, 2, 3` the bounds are `0, 1, 5, 10`. This file splits the target into three parts.

* `H1` (known, elementary): the target for graphs of maximum degree at most `3` in which every
  connected component contains a vertex of degree at most `2`. This includes every graph of
  maximum degree at most `2`.
* `H2` (known theorem): a graph in which every vertex has degree `0` or `3` has a strong
  edge-colouring with `10` colours. This is the cubic case of the theorem of Andersen and of
  Horák, Qing and Trotter.
* `H3` (open): the target for graphs of maximum degree at least `4`.

`main` glues them: for maximum degree `3`, the vertices that reach a vertex of degree at most
`2` span a union of components, coloured by `H1`; the other components are `3`-regular and are
coloured by `H2`; edges in different components are never in conflict.

Literature. `H1` together with `H2` is the theorem that every graph of maximum degree at most
`3` has strong chromatic index at most `10`, proved independently by L. D. Andersen, The strong
chromatic index of a cubic graph is at most 10, Discrete Math. 108 (1992), and by P. Horák,
H. Qing, W. T. Trotter, Induced matchings in cubic graphs, J. Graph Theory 17 (1993). The
second paper was consulted: there `H1` for maximum degree `3` is Lemma 1, and `H2` is the main
part of the proof (a shortest cycle and a case analysis on the girth). Andersen's paper was not
opened and is cited as in Horák, Qing and Trotter. `H3` is open already for `Δ = 4`; nothing
about it is claimed here.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R2

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Maximum degree at most three, and every vertex is joined by a walk to a vertex of degree at
most two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 3 → (∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≤ 2) →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- Andersen; Horák, Qing, Trotter: a graph whose vertices all have degree zero or three has a
strong edge-colouring with ten colours. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 0 ∨ G.degree v = 3) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- The open remainder: maximum degree at least four. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.maxDegree →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- The bounds of the target for maximum degree at most three allow at most ten colours. -/
lemma le_ten (d m : ℕ) (hd : d ≤ 3) (he : Even d → 4 * m ≤ 5 * d ^ 2)
    (ho : Odd d → 4 * m + 2 * d ≤ 5 * d ^ 2 + 1) : m ≤ 10 := by
  interval_cases d
  · have := he (by decide); omega
  · have := ho (by decide); omega
  · have := he (by decide); omega
  · have := ho (by decide); omega

/-- If the edges of `G` are split by a property `P` of vertices that is constant along edges,
strong colourings of the two parts combine to a strong colouring of `G`. -/
lemma glue {V : Type} (G G₁ G₂ : SimpleGraph V) (P : V → Prop)
    (h₁ : ∀ a b, G₁.Adj a b ↔ G.Adj a b ∧ P a) (h₂ : ∀ a b, G₂.Adj a b ↔ G.Adj a b ∧ ¬ P a)
    (hP : ∀ a b, G.Adj a b → (P a ↔ P b))
    (c₁ : G₁.edgeSet → Fin 10) (hc₁ : IsStrongEdgeColouring G₁ c₁)
    (c₂ : G₂.edgeSet → Fin 10) (hc₂ : IsStrongEdgeColouring G₂ c₂) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  have hA : ∀ e : Sym2 V, e ∈ G₁.edgeSet → ∀ x ∈ e, P x := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h x hx
      have hab := (h₁ a b).1 h
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hab.2
      · exact (hP _ _ hab.1).1 hab.2
  have hB : ∀ e : Sym2 V, e ∈ G.edgeSet → e ∉ G₁.edgeSet →
      e ∈ G₂.edgeSet ∧ ∀ x ∈ e, ¬ P x := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h hn
      have hab : G.Adj a b := h
      have hPa : ¬ P a := fun hp => hn ((h₁ a b).2 ⟨hab, hp⟩)
      refine ⟨(h₂ a b).2 ⟨hab, hPa⟩, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hPa
      · exact fun hp => hPa ((hP _ _ hab).2 hp)
  refine ⟨fun e => if h : (e : Sym2 V) ∈ G₁.edgeSet then c₁ ⟨e, h⟩
    else if h' : (e : Sym2 V) ∈ G₂.edgeSet then c₂ ⟨e, h'⟩ else 0, ?_⟩
  intro e f hef hc x hx y hy
  by_cases he : (e : Sym2 V) ∈ G₁.edgeSet <;> by_cases hf : (f : Sym2 V) ∈ G₁.edgeSet
  · simp only [he, hf, dif_pos] at hc
    have h := hc₁ ⟨e, he⟩ ⟨f, hf⟩ (fun h => hef (Subtype.ext (Subtype.mk.inj h))) hc
      x hx y hy
    exact ⟨h.1, fun hxy => h.2 ((h₁ x y).2 ⟨hxy, hA _ he x hx⟩)⟩
  · have hPx := hA _ he x hx
    have hPy := (hB _ f.2 hf).2 y hy
    exact ⟨fun hxy => hPy (hxy ▸ hPx), fun hxy => hPy ((hP _ _ hxy).1 hPx)⟩
  · have hPx := (hB _ e.2 he).2 x hx
    have hPy := hA _ hf y hy
    exact ⟨fun hxy => hPx (hxy ▸ hPy), fun hxy => hPx ((hP _ _ hxy).2 hPy)⟩
  · have he' := (hB _ e.2 he).1
    have hf' := (hB _ f.2 hf).1
    simp only [he, hf, he', hf', dif_pos, dif_neg, not_false_eq_true] at hc
    have h := hc₂ ⟨e, he'⟩ ⟨f, hf'⟩ (fun h => hef (Subtype.ext (Subtype.mk.inj h))) hc
      x hx y hy
    exact ⟨h.1, fun hxy => h.2 ((h₂ x y).2 ⟨hxy, (hB _ e.2 he).2 x hx⟩)⟩

/-- Maximum degree three: ten colours suffice, given `H1` and `H2`. -/
lemma ten_colours (h1 : H1) (h2 : H2) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  let P : V → Prop := fun v => ∃ w : V, G.Reachable v w ∧ G.degree w ≤ 2
  have hP : ∀ a b, G.Adj a b → (P a ↔ P b) := by
    intro a b hab
    constructor
    · rintro ⟨w, hw, hd⟩
      exact ⟨w, hab.symm.reachable.trans hw, hd⟩
    · rintro ⟨w, hw, hd⟩
      exact ⟨w, hab.reachable.trans hw, hd⟩
  let G₁ : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ P a
      symm := ⟨fun a b h => ⟨h.1.symm, (hP a b h.1).1 h.2⟩⟩
      loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
  let G₂ : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ ¬ P a
      symm := ⟨fun a b h => ⟨h.1.symm, fun hb => h.2 ((hP a b h.1).2 hb)⟩⟩
      loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
  have h₁ : ∀ a b, G₁.Adj a b ↔ G.Adj a b ∧ P a := fun a b => Iff.rfl
  have h₂ : ∀ a b, G₂.Adj a b ↔ G.Adj a b ∧ ¬ P a := fun a b => Iff.rfl
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => (G.degree_le_maxDegree v).trans hΔ
  have hsub₁ : ∀ v, G₁.neighborFinset v ⊆ G.neighborFinset v := by
    intro v x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx.1
  have hd₁ : ∀ v, G₁.degree v ≤ G.degree v := fun v => Finset.card_le_card (hsub₁ v)
  have hiso₁ : ∀ v, ¬ P v → G₁.degree v = 0 := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    exact fun h => hv h.2
  have hreach : ∀ v w, G.Reachable v w → P v → G₁.Reachable v w := by
    rintro v w ⟨p⟩
    induction p with
    | nil => exact fun _ => SimpleGraph.Reachable.refl _
    | cons h q ih =>
      intro hp
      exact (SimpleGraph.Adj.reachable ((h₁ _ _).2 ⟨h, hp⟩)).trans (ih ((hP _ _ h).1 hp))
  obtain ⟨m, c₁, hc₁, hev, hod⟩ := h1 V G₁
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => (hd₁ v).trans (hdeg v))
    (by
      intro v
      by_cases hv : P v
      · obtain ⟨w, hw, hd⟩ := hv
        exact ⟨w, hreach v w hw ⟨w, hw, hd⟩, (hd₁ w).trans hd⟩
      · exact ⟨v, SimpleGraph.Reachable.refl _, by rw [hiso₁ v hv]; omega⟩)
  have hm : m ≤ 10 := le_ten _ m
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => (hd₁ v).trans (hdeg v)) hev hod
  obtain ⟨c₂, hc₂⟩ := h2 V G₂ (by
    intro v
    by_cases hv : P v
    · left
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun h => h.2 hv
    · right
      have heq : G₂.neighborFinset v = G.neighborFinset v := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
      have h3 : G₂.degree v = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
          SimpleGraph.card_neighborFinset_eq_degree]
      have hge : ¬ G.degree v ≤ 2 := fun h => hv ⟨v, SimpleGraph.Reachable.refl _, h⟩
      have := hdeg v
      omega)
  refine glue G G₁ G₂ P h₁ h₂ hP (fun e => Fin.castLE hm (c₁ e)) ?_ c₂ hc₂
  intro e f hef hc
  exact hc₁ e f hef (Fin.castLE_injective hm hc)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_strong_edge_colouring_conjecture.main := by
  intro h1 h2 h3 V _ G _
  rcases Nat.lt_or_ge G.maxDegree 4 with hlt | hge
  · by_cases hle : G.maxDegree ≤ 2
    · exact h1 V G (by omega)
        (fun v => ⟨v, SimpleGraph.Reachable.refl _, (G.degree_le_maxDegree v).trans hle⟩)
    · have h3' : G.maxDegree = 3 := by omega
      obtain ⟨c, hc⟩ := ten_colours h1 h2 G (by omega)
      refine ⟨10, c, hc, fun _ => ?_, fun _ => ?_⟩ <;> rw [h3'] <;> norm_num
  · exact h3 V G hge

end OMA.R_opg_strong_edge_colouring_conjecture_R2
