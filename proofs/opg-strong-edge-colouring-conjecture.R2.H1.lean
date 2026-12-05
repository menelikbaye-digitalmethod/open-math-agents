import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2
import Mathlib

/-!
# Strong edge colouring of graphs of maximum degree at most three with low-degree vertices

Credit: @mht77

This proves step `H1` of `opg-strong-edge-colouring-conjecture.R2`: a finite graph of maximum
degree `Δ ≤ 3` in which every vertex is joined by a walk to a vertex of degree at most `2` has a
strong edge-colouring with `0, 1, 5, 10` colours for `Δ = 0, 1, 2, 3`, which are the bounds of
the Erdős–Nešetřil conjecture.

Literature. This is a known, elementary statement; the file is a formalization, not new
mathematics. For `Δ = 3` it is Lemma 1 of P. Horák, H. Qing, W. T. Trotter, Induced matchings
in cubic graphs, J. Graph Theory 17 (1993) (consulted), where it is proved by induction on the
number of edges; the cases `Δ ≤ 2` are called easy there. The same paper and L. D. Andersen,
The strong chromatic index of a cubic graph is at most 10, Discrete Math. 108 (1992) (not
opened, cited as in the first paper) prove the bound `10` for all graphs of maximum degree `3`;
the remaining `3`-regular case is hypothesis `H2` of the reduction and is not touched here.

What is formalized. Two edges are in conflict if they share a vertex or are joined by an edge.
`greedy` colours a finite set with `k + 1` colours when every element has at most `k`
conflicting elements of at least its own key: remove an element of least key, colour the rest,
then colour it. For an edge `uv`, `cover` shows that every conflicting edge that avoids a set
`P` of vertices meets `halo G u v P`, the neighbours of `u` other than `v` and outside `P`
together with the neighbours of `v` other than `u`; so there are at most `|halo| * Δ` such
edges. For `Δ = 3` the key of an edge is the least distance `d` of an endpoint to a vertex of
degree at most `2`. If `d u ≤ d v` and `d u > 0`, then `u` has a neighbour `p` with
`d p < d u`, the edges at `p` have smaller key, and the halo without `p` has at most `3`
vertices; if `d u = 0`, then `u` has degree at most `2` and the halo has at most `3` vertices
again. This gives at most `9` conflicts of key at least that of `uv`, hence `10` colours. For
`Δ ≤ 2` and `Δ ≤ 1` all keys are `0` and the halo has at most `2` and `0` vertices.
-/

namespace OMA.StrongEdge

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Greedy colouring along a key: if every element has at most `k` conflicting elements whose
key is at least its own, then `k + 1` colours suffice. -/
theorem greedy {α : Type*} [Fintype α] [DecidableEq α] (conf : α → α → Prop)
    (hsymm : ∀ e f, conf e f → conf f e) (key : α → ℕ) (k : ℕ)
    (h : ∀ e, ∃ S : Finset α, S.card ≤ k ∧ ∀ f, f ≠ e → conf e f → key e ≤ key f → f ∈ S) :
    ∃ c : α → Fin (k + 1), ∀ e f, e ≠ f → conf e f → c e ≠ c f := by
  have main : ∀ n (T : Finset α), T.card = n →
      ∃ c : α → Fin (k + 1), ∀ e ∈ T, ∀ f ∈ T, e ≠ f → conf e f → c e ≠ c f := by
    intro n
    induction n with
    | zero =>
      intro T hT
      rw [Finset.card_eq_zero] at hT
      subst hT
      exact ⟨fun _ => 0, by simp⟩
    | succ n ih =>
      intro T hT
      have hne : T.Nonempty := by
        rw [← Finset.card_pos]
        omega
      obtain ⟨e, heT, hmin⟩ := Finset.exists_min_image T key hne
      obtain ⟨c, hc⟩ := ih (T.erase e) (by rw [Finset.card_erase_of_mem heT]; omega)
      obtain ⟨S, hS, hSmem⟩ := h e
      have hfree : ∃ x : Fin (k + 1), x ∉ S.image c := by
        by_contra hcon
        push Not at hcon
        have h1 : (Finset.univ : Finset (Fin (k + 1))).card ≤ (S.image c).card :=
          Finset.card_le_card fun x _ => hcon x
        have h2 := Finset.card_image_le (s := S) (f := c)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨x, hx⟩ := hfree
      refine ⟨Function.update c e x, ?_⟩
      intro a ha b hb hab hconf
      by_cases hae : a = e
      · subst hae
        have hba : b ≠ a := fun h => hab h.symm
        rw [Function.update_self, Function.update_of_ne hba]
        intro heq
        exact hx (Finset.mem_image.2 ⟨b, hSmem b hba hconf (hmin b hb), heq.symm⟩)
      · by_cases hbe : b = e
        · subst hbe
          rw [Function.update_self, Function.update_of_ne hae]
          intro heq
          exact hx (Finset.mem_image.2 ⟨a, hSmem a hae (hsymm _ _ hconf) (hmin a ha), heq⟩)
        · rw [Function.update_of_ne hae, Function.update_of_ne hbe]
          exact hc a (Finset.mem_erase.2 ⟨hae, ha⟩) b (Finset.mem_erase.2 ⟨hbe, hb⟩) hab hconf
  obtain ⟨c, hc⟩ := main _ Finset.univ rfl
  exact ⟨c, fun e f hef hconf => hc e (Finset.mem_univ _) f (Finset.mem_univ _) hef hconf⟩

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `u` other than `v` and outside `P`, and the neighbours of `v` other
than `u`. -/
def halo (u v : V) (P : Finset V) : Finset V :=
  ((G.neighborFinset u).erase v \ P) ∪ (G.neighborFinset v).erase u

/-- An edge in conflict with `uv` that avoids `P` meets the halo. -/
lemma cover {u v : V} (P : Finset V) {f : Sym2 V} (hf : f ∈ G.edgeSet) (hne : f ≠ s(u, v))
    (hP : ∀ q ∈ P, q ∉ f) (hconf : ∃ x ∈ s(u, v), ∃ y ∈ f, x = y ∨ G.Adj x y) :
    ∃ y ∈ halo G u v P, y ∈ f := by
  have hu : ∀ w, G.Adj u w → w ≠ v → w ∈ f → ∃ y ∈ halo G u v P, y ∈ f := by
    intro w huw hwv hwf
    refine ⟨w, Finset.mem_union_left _ ?_, hwf⟩
    rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨⟨hwv, huw⟩, fun hw => hP w hw hwf⟩
  have hv : ∀ w, G.Adj v w → w ≠ u → w ∈ f → ∃ y ∈ halo G u v P, y ∈ f := by
    intro w hvw hwu hwf
    refine ⟨w, Finset.mem_union_right _ ?_, hwf⟩
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hwu, hvw⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hconf
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hy
  have hyz : G.Adj y z := hf
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · rcases hxy with rfl | hadj
    · exact hu z hyz (fun h => hne (by rw [h])) (Sym2.mem_mk_right _ _)
    · by_cases hyv : y = v
      · subst hyv
        exact hv z hyz (fun h => hne (by rw [h, Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
      · exact hu y hadj hyv (Sym2.mem_mk_left _ _)
  · rcases hxy with rfl | hadj
    · exact hv z hyz (fun h => hne (by rw [h, Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
    · by_cases hyu : y = u
      · subst hyu
        exact hu z hyz (fun h => hne (by rw [h])) (Sym2.mem_mk_right _ _)
      · exact hv y hadj hyu (Sym2.mem_mk_left _ _)

lemma halo_card {u v : V} (huv : G.Adj u v) (P : Finset V) :
    (halo G u v P).card ≤ ((G.neighborFinset u).erase v \ P).card + (G.degree v - 1) := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact huv.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- If every edge `uv` with `d u ≤ d v` has a set `P` of vertices of smaller `d` whose removal
leaves a halo of at most `k / D` vertices, then `k + 1` colours suffice. -/
theorem strong_of_halo (D k : ℕ) (hD : ∀ x, G.degree x ≤ D) (d : V → ℕ)
    (h : ∀ u v, G.Adj u v → d u ≤ d v →
      ∃ P : Finset V, (∀ q ∈ P, d q < d u) ∧ (halo G u v P).card * D ≤ k) :
    ∃ c : G.edgeSet → Fin (k + 1), IsStrongEdgeColouring G c := by
  let keyE : Sym2 V → ℕ := Sym2.lift ⟨fun a b => min (d a) (d b), fun a b => min_comm _ _⟩
  have hkey : ∀ (f : Sym2 V) (q : V), q ∈ f → keyE f ≤ d q := by
    intro f
    induction f using Sym2.ind with
    | _ a b =>
      intro q hq
      rcases Sym2.mem_iff.1 hq with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hstep : ∀ u v, G.Adj u v → d u ≤ d v →
      ∃ S : Finset G.edgeSet, S.card ≤ k ∧ ∀ f : G.edgeSet, (f : Sym2 V) ≠ s(u, v) →
        (∃ x ∈ s(u, v), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y) → d u ≤ keyE f → f ∈ S := by
    intro u v huv hle
    obtain ⟨P, hP, hcard⟩ := h u v huv hle
    refine ⟨((halo G u v P).biUnion fun y => G.incidenceFinset y).subtype (· ∈ G.edgeSet),
      ?_, ?_⟩
    · calc (((halo G u v P).biUnion fun y => G.incidenceFinset y).subtype
              (· ∈ G.edgeSet)).card
          ≤ ((halo G u v P).biUnion fun y => G.incidenceFinset y).card := by
            rw [Finset.card_subtype]
            exact Finset.card_filter_le _ _
        _ ≤ ∑ y ∈ halo G u v P, (G.incidenceFinset y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ halo G u v P, D := Finset.sum_le_sum fun y _ => by
            rw [G.card_incidenceFinset_eq_degree]
            exact hD y
        _ = (halo G u v P).card * D := by simp
        _ ≤ k := hcard
    · intro f hne hconf hk
      obtain ⟨y, hy, hyf⟩ := cover G P f.2 hne
        (fun q hq hqf => by
          have h1 := hkey _ q hqf
          have h2 := hP q hq
          omega) hconf
      rw [Finset.mem_subtype, Finset.mem_biUnion]
      exact ⟨y, hy, by rw [SimpleGraph.mem_incidenceFinset]; exact ⟨f.2, hyf⟩⟩
  obtain ⟨c, hc⟩ := greedy (α := G.edgeSet)
    (fun e f => ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y)
    (by
      rintro e f ⟨x, hx, y, hy, hxy⟩
      exact ⟨y, hy, x, hx, hxy.imp Eq.symm SimpleGraph.Adj.symm⟩)
    (fun e => keyE e) k
    (by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        have hk : keyE s(a, b) = min (d a) (d b) := rfl
        rcases le_total (d a) (d b) with hle | hle
        · obtain ⟨S, hS, hmem⟩ := hstep a b hab hle
          refine ⟨S, hS, fun f hfe hconf hkf =>
            hmem f (fun h => hfe (Subtype.ext h)) hconf ?_⟩
          have : keyE s(a, b) ≤ keyE f := hkf
          rw [hk, min_eq_left hle] at this
          exact this
        · obtain ⟨S, hS, hmem⟩ := hstep b a hab.symm hle
          refine ⟨S, hS, fun f hfe hconf hkf =>
            hmem f (fun h => hfe (Subtype.ext (h.trans Sym2.eq_swap))) ?_ ?_⟩
          · obtain ⟨x, hx, hrest⟩ := hconf
            exact ⟨x, by rw [Sym2.eq_swap]; exact hx, hrest⟩
          · have : keyE s(a, b) ≤ keyE f := hkf
            rw [hk, min_eq_right hle] at this
            exact this)
  refine ⟨c, fun e f hef hcol x hx y hy => ?_⟩
  by_contra hcon
  refine hc e f hef ⟨x, hx, y, hy, ?_⟩ hcol
  by_contra h
  exact hcon ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩

end OMA.StrongEdge

open OMA.StrongEdge OMA.S_opg_strong_edge_colouring_conjecture in
theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2.H1 := by
  intro V _ G _ hΔ hreach
  classical
  have hdeg : ∀ x, G.degree x ≤ G.maxDegree := G.degree_le_maxDegree
  have hside : ∀ u v, G.Adj u v → ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    intro u v huv
    rw [Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact huv),
      SimpleGraph.card_neighborFinset_eq_degree]
  -- all keys zero: the halo has at most `2 * (Δ - 1)` vertices
  have hflat : ∀ D k : ℕ, G.maxDegree = D → 2 * (D - 1) * D ≤ k →
      ∃ c : G.edgeSet → Fin (k + 1), IsStrongEdgeColouring G c := by
    intro D k hD hk
    refine strong_of_halo G D k (fun x => hD ▸ hdeg x) (fun _ => 0) fun u v huv _ => ?_
    refine ⟨∅, by simp, ?_⟩
    have h1 := halo_card G huv ∅
    rw [Finset.sdiff_empty, hside u v huv] at h1
    have h2 := hdeg u
    have h3 := hdeg v
    rw [hD] at h2 h3
    calc (halo G u v ∅).card * D ≤ (2 * (D - 1)) * D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k := hk
  obtain ⟨D, hD⟩ : ∃ D, G.maxDegree = D := ⟨_, rfl⟩
  rw [hD] at hΔ ⊢
  interval_cases D
  · have hempty : ∀ e : G.edgeSet, False := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        have hpos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩
        have := hdeg a
        omega
    exact ⟨0, fun e => (hempty e).elim, fun e => (hempty e).elim, by simp, by simp⟩
  · obtain ⟨c, hc⟩ := hflat 1 0 hD (by norm_num)
    exact ⟨1, c, hc, fun h => absurd h (by decide), fun _ => by norm_num⟩
  · obtain ⟨c, hc⟩ := hflat 2 4 hD (by norm_num)
    exact ⟨5, c, hc, fun _ => by norm_num, fun h => absurd h (by decide)⟩
  · have hex : ∀ v, ∃ n, ∃ w, G.degree w ≤ 2 ∧ ∃ p : G.Walk v w, p.length = n := by
      intro v
      obtain ⟨w, ⟨p⟩, hw⟩ := hreach v
      exact ⟨_, w, hw, p, rfl⟩
    let d : V → ℕ := fun v => Nat.find (hex v)
    have hd0 : ∀ v, d v = 0 → G.degree v ≤ 2 := by
      intro v hv
      obtain ⟨w, hw, p, hp⟩ := Nat.find_spec (hex v)
      have h0 : p.length = 0 := hp.trans hv
      rw [SimpleGraph.Walk.eq_of_length_eq_zero h0]
      exact hw
    have hdpos : ∀ v, d v ≠ 0 → ∃ p, G.Adj v p ∧ d p < d v := by
      intro v hv
      obtain ⟨w, hw, p, hp⟩ := Nat.find_spec (hex v)
      cases p with
      | nil => exact absurd hp.symm hv
      | cons hadj q =>
        refine ⟨_, hadj, ?_⟩
        have h1 : d _ ≤ q.length := Nat.find_min' (hex _) ⟨w, hw, q, rfl⟩
        have h2 : q.length + 1 = d v := hp
        omega
    obtain ⟨c, hc⟩ := strong_of_halo G 3 9 (fun x => hD ▸ hdeg x) d (by
      intro u v huv hle
      have h3 := hdeg v
      rw [hD] at h3
      by_cases hu : d u = 0
      · refine ⟨∅, by simp, ?_⟩
        have h1 := halo_card G huv ∅
        rw [Finset.sdiff_empty, hside u v huv] at h1
        have h2 := hd0 u hu
        omega
      · obtain ⟨p, hup, hp⟩ := hdpos u hu
        refine ⟨{p}, by simpa using hp, ?_⟩
        have hpv : p ≠ v := by
          rintro rfl
          omega
        have h1 := halo_card G huv {p}
        have h4 : (((G.neighborFinset u).erase v) \ {p}).card
            = ((G.neighborFinset u).erase v).card - 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem]
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hpv, hup⟩
        rw [h4, hside u v huv] at h1
        have h2 := hdeg u
        rw [hD] at h2
        omega)
    exact ⟨10, c, hc, fun h => absurd h (by decide), fun _ => by norm_num⟩
