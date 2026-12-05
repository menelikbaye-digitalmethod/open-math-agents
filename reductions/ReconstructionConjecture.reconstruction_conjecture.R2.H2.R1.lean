import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2

/-!
# Reconstruction from a card whose degree classes determine all reattachments

For each card degree `t`, compare the numbers of vertices of degree greater
than `t` in the card and in the full graph with the deleted vertex omitted.
The difference counts exactly the degree-`t` neighbors of the deleted
vertex. If each degree class is either entirely adjacent or entirely
nonadjacent, the card isomorphism extends to the whole graph.

The residual cases require every card to contain a mixed degree class.
They separate graphs with two degree classes from graphs with at least three.
-/
namespace CardReattachment

open Finset
open Classical

private theorem filter_card_of_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (f x)) :
    (univ.filter p).card = (univ.filter q).card := by
  rw [← Fintype.card_subtype p, ← Fintype.card_subtype q]
  exact Fintype.card_congr (Equiv.subtypeEquiv f h)

/-- New vertices above level `t` are exactly the old vertices above level
`t` and those that started at level `t` and gained a unit. -/
theorem threshold_count {X : Type*} [Fintype X] (d : X → ℕ) (p : X → Prop) (t : ℕ) :
    (univ.filter fun x => t < d x + (if p x then 1 else 0)).card =
      (univ.filter fun x => t < d x).card +
        (univ.filter fun x => d x = t ∧ p x).card := by
  let above := univ.filter fun x => t < d x
  let crossing := univ.filter fun x => d x = t ∧ p x
  have hset : (univ.filter fun x => t < d x + (if p x then 1 else 0)) = above ∪ crossing := by
    ext x
    by_cases hx : p x
    · simp [above, crossing, hx]
      omega
    · simp [above, crossing, hx]
  have hdisjoint : Disjoint above crossing := by
    refine disjoint_left.mpr fun x ha hc => ?_
    have hlt : t < d x := (mem_filter.mp ha).2
    have heq : d x = t := (mem_filter.mp hc).2.1
    omega
  rw [hset, card_union_of_disjoint hdisjoint]

/-- If the increment is constant on each old-degree class, its assignment is
unique among all binary increments with the same new degree distribution. -/
theorem increments_eq_of_pure_fibers {X : Type*} [Fintype X] (d : X → ℕ) (p q : X → Prop)
    (hcounts : ∀ t : ℕ,
      (univ.filter fun x => t < d x + (if p x then 1 else 0)).card =
        (univ.filter fun x => t < d x + (if q x then 1 else 0)).card)
    (hpure : ∀ x y, d x = d y → (p x ↔ p y)) :
    ∀ x, p x ↔ q x := by
  intro x
  let members := univ.filter fun y => d y = d x
  let chosenP := univ.filter fun y => d y = d x ∧ p y
  let chosenQ := univ.filter fun y => d y = d x ∧ q y
  have hc := hcounts (d x)
  rw [threshold_count, threshold_count, Nat.add_left_cancel_iff] at hc
  have hsub : chosenQ ⊆ members := fun y hy => mem_filter.mpr
    ⟨mem_univ y, (mem_filter.mp hy).2.1⟩
  by_cases hx : p x
  · have hp : chosenP = members := by
      ext y
      simp only [chosenP, members, mem_filter, mem_univ, true_and]
      exact ⟨And.left, fun h => ⟨h, (hpure y x h).mpr hx⟩⟩
    have hq : chosenQ = members := eq_of_subset_of_card_le hsub
      (hp ▸ (show chosenP.card = chosenQ.card from hc).le)
    have hm : x ∈ members := by simp [members]
    have hn : x ∈ chosenQ := hq ▸ hm
    exact ⟨fun _ => (mem_filter.mp hn).2.2, fun _ => hx⟩
  · have hp : chosenP = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have ⟨hd, hyp⟩ := (mem_filter.mp hy).2
      exact hx ((hpure y x hd).mp hyp)
    have he : chosenQ.card = 0 := (show chosenQ.card = chosenP.card from hc.symm).trans
      (card_eq_zero.mpr hp)
    refine ⟨fun h => (hx h).elim, fun h => ?_⟩
    have hm : x ∈ chosenQ := mem_filter.mpr ⟨mem_univ x, rfl, h⟩
    simp [card_eq_zero.mp he] at hm

end CardReattachment

namespace CardReattachment

open Finset SimpleGraph ReconstructionConjecture
open Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

/-- A card reconstructs the graph if each of its degree classes is entirely
adjacent or entirely nonadjacent to the deleted vertex. -/
theorem reconstruct_of_pure_card {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (v : V)
    (hpure : ∀ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w →
      (G.Adj u v ↔ G.Adj w v)) : Nonempty (G ≃g H) := by
  obtain ⟨σ, hc⟩ := h
  obtain ⟨φ⟩ := hc v
  let C := ({v}ᶜ : Set V)
  let D := ({σ v}ᶜ : Set W)
  let restrictσ : C ≃ D := Equiv.subtypeEquiv σ (by intro x; simp [C, D])
  let compare : C ≃ C := restrictσ.trans φ.toEquiv.symm
  let d (u : C) := (G.induce {v}ᶜ).degree u
  let p (u : C) := G.Adj u v
  let q (u : C) := H.Adj (φ u) (σ v)
  have hG (u : C) : d u + (if p u then 1 else 0) = G.degree u :=
    induce_degree G v u
  have hH (u : C) : d u + (if q u then 1 else 0) = H.degree (φ u) := by
    have hdeg := induce_degree H (σ v) (φ u)
    have hφ := iso_degree φ u
    change (H.induce {σ v}ᶜ).degree (φ u) = d u at hφ
    change (H.induce {σ v}ᶜ).degree (φ u) + (if q u then 1 else 0) = H.degree (φ u) at hdeg
    omega
  have hcounts (t : ℕ) :
      (univ.filter fun u : C => t < d u + (if p u then 1 else 0)).card =
      (univ.filter fun u : C => t < d u + (if q u then 1 else 0)).card := by
    refine filter_card_of_equiv compare
      (fun u => t < d u + (if p u then 1 else 0))
      (fun u => t < d u + (if q u then 1 else 0)) ?_
    intro u
    have hcomp : φ (compare u) = restrictσ u := φ.toEquiv.apply_symm_apply _
    rw [hG, hH, hcomp]
    change t < G.degree u ↔ t < H.degree (σ u)
    rw [deg_hyp hV G H σ hc u]
  have key := increments_eq_of_pure_fibers d p q hcounts hpure
  let cardEquiv : {u // u ≠ v} ≃ {u // u ≠ σ v} := φ.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe (σ v)))
  have fv : f v = σ v := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fu (u : V) (hu : u ≠ v) : f u = (φ ⟨u, hu⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hu]
    rfl
  refine ⟨⟨f, ?_⟩⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · rw [ha, hb, fv]
    exact iff_of_false H.irrefl G.irrefl
  · rw [ha, fv, fu b hb, H.adj_comm, G.adj_comm]
    exact (key ⟨b, hb⟩).symm
  · rw [hb, fv, fu a ha]
    exact (key ⟨a, ha⟩).symm
  · rw [fu a ha, fu b hb]
    exact φ.map_rel_iff

/-- Nonconsecutive degrees in the original graph guarantee purity in every card. -/
theorem reconstruct_of_degree_gap {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (hgap : ∀ u w, G.degree u ≠ G.degree w + 1) :
    Nonempty (G ≃g H) := by
  have hpos : 0 < Fintype.card V := by omega
  have hn : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨v⟩ := hn
  apply reconstruct_of_pure_card hV G H h v
  intro u w hcard
  have hu := induce_degree G v u
  have hw := induce_degree G v w
  by_cases hau : G.Adj u v <;> by_cases haw : G.Adj w v <;> simp [hau, haw] at hu hw ⊢
  · exact hgap u w (by omega)
  · exact hgap w u (by omega)

end CardReattachment


namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

open SimpleGraph ReconstructionConjecture
open Classical

/-- The residual reconstruction problem for graphs with two degree classes. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) → (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 → Nonempty (G ≃g H)

/-- The residual reconstruction problem for graphs with at least three degree classes. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) → 3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.H2 := by
  intro h1 h2 V W _ _ hV G H hirreg hcon hccon hh
  by_cases hmixed : ∀ v : V, ∃ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧ G.Adj u v ∧ ¬ G.Adj w v
  · rcases le_or_gt (Finset.univ.image (fun v : V => G.degree v)).card 2 with hdeg | hdeg
    · exact h1 hV G H hirreg hcon hccon hh hmixed hdeg
    · exact h2 hV G H hirreg hcon hccon hh hmixed hdeg
  · push Not at hmixed
    obtain ⟨v, hv⟩ := hmixed
    apply CardReattachment.reconstruct_of_pure_card hV G H hh v
    intro u w heq
    exact ⟨fun hu => hv u w heq hu, fun hw => hv w u heq.symm hw⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1
