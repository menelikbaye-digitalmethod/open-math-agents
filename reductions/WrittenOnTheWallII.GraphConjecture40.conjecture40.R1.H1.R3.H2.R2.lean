import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3
import Mathlib

/-!
# Reduction of the bipartite core step `R1.H1.R3.H2` of Written on the Wall II - Conjecture 40

Reduces `OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3.H2` (the `|Y| ≤ |X| - 1`
case of the Lavrov–Vandenbussche path cover conjecture, which by `R1.H1.R3` implies Conjecture 40
for every connected bipartite graph) to degree-excess descent on rainbow spanning trees.

Completely proved here without hypotheses:
1. **Cardinality bound and padding**: under `HP`, `|T| + 1 ≤ |B|` (for nonempty `B`), and padding
   `(A t)` with copies of `Finset.univ` preserves `HP` and reduces `R1.H1.R3.H2` to the spanning
   tree regime `|T| + 1 = |B|`.
2. **Rado's graphic-matroid transversal theorem under `HP`**: using submodularity of the graphic
   matroid rank `r(E) = |B| - c(E)` and shrinking induction on `∑ |A t|` (Rado 1942), every `HP`
   family admits a rainbow forest `e : T → B × B` (hence a rainbow spanning tree when `|T|+1 = |B|`).
3. **Backward-closure obstruction theorem (`W*(T)` under `HP`)**: for every rainbow spanning tree
   `e` of `A` with degree excess `Φ_v(e) ≥ 1` and canonical over-capacity root `r`, there is no
   subset `S ⊆ B` containing `{r, v}` and disjoint from free leaves `{x ≠ v | deg x ≤ 1}` such that
   every color `t` whose tree-parent endpoint (the endpoint reachable from `r` after deleting `e t`)
   lies in `S` has `|(A t) \ S| ≤ 1` (equivalently, `r` belongs to the backward closure `W*(e)`).
4. **Excess descent**: combining `H1` (`Φ_v = 1 → 0`) and `H2` (`Φ_v ≥ 2 → Φ_v' < Φ_v`) by strong
   induction on `Φ_v(e)` produces a rainbow spanning tree with `Φ_v = 0`, solving `R1.H1.R3.H2`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R2

open SimpleGraph

/-- Degree-excess escape from `Φ_v = 1` to `Φ_v = 0` for a rainbow spanning tree of an `HP` family
with `|T| + 1 = |B|`, equipped with the proved backward-closure witness property at every `Φ_v ≥ 1`
rainbow spanning tree. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B) (v : B),
    Fintype.card T + 1 = Fintype.card B →
    (∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    (∀ (e : T → B × B),
      let G := SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) →
      Function.Injective (fun t => s((e t).1, (e t).2)) → G.IsAcyclic →
      ∀ r : B, ((r = v ∧ 2 ≤ G.degree v) ∨ (r ≠ v ∧ G.degree v ≤ 1 ∧ 3 ≤ G.degree r)) →
      ∀ S : Finset B, r ∈ S → v ∈ S → (∀ x ∈ S, x ≠ v → 2 ≤ G.degree x) →
        ∃ t : T, (if (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (e t).1
          then (e t).1 else (e t).2) ∈ S ∧ 2 ≤ ((A t) \ S).card) →
    ∀ (e : T → B × B),
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) →
      Function.Injective (fun t => s((e t).1, (e t).2)) →
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic →
      (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree x -
        if x = v then 1 else 2)) = 1 →
      ∃ e' : T → B × B,
        (∀ t, (e' t).1 ∈ A t ∧ (e' t).2 ∈ A t ∧ (e' t).1 ≠ (e' t).2) ∧
        Function.Injective (fun t => s((e' t).1, (e' t).2)) ∧
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e' t = (x, y))).IsAcyclic ∧
        (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e' t = (x, y))).degree x -
          if x = v then 1 else 2)) = 0

/-- Degree-excess descent from `Φ_v ≥ 2` to a strictly smaller excess for a rainbow spanning tree of
an `HP` family with `|T| + 1 = |B|`. -/
def H2 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B) (v : B),
    Fintype.card T + 1 = Fintype.card B →
    (∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    ∀ (e : T → B × B),
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) →
      Function.Injective (fun t => s((e t).1, (e t).2)) →
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic →
      2 ≤ (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree x -
        if x = v then 1 else 2)) →
      ∃ e' : T → B × B,
        (∀ t, (e' t).1 ∈ A t ∧ (e' t).2 ∈ A t ∧ (e' t).1 ≠ (e' t).2) ∧
        Function.Injective (fun t => s((e' t).1, (e' t).2)) ∧
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e' t = (x, y))).IsAcyclic ∧
        (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e' t = (x, y))).degree x -
          if x = v then 1 else 2)) <
        (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree x -
          if x = v then 1 else 2))

section

variable {B : Type} [Fintype B] [DecidableEq B]

private lemma graph_cc_card_le (H : SimpleGraph B) :
    Nat.card H.ConnectedComponent ≤ Fintype.card B := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective H.connectedComponentMk (fun c => Quot.exists_rep c)

omit [Fintype B] [DecidableEq B] in
private lemma acyclic_mono {H₁ H₂ : SimpleGraph B} (hle : H₁ ≤ H₂) (h₂ : H₂.IsAcyclic) :
    H₁.IsAcyclic := by
  intro u c hc
  exact h₂ (c.map (SimpleGraph.Hom.ofLE hle)) (hc.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h))

omit [Fintype B] [DecidableEq B] in
private lemma walk_in_deleteEdges_of_not_mem {H : SimpleGraph B} {e : Sym2 B}
    {u w : B} (p : H.Walk u w) (hnot : e ∉ p.edges) :
    (H.deleteEdges {e}).Reachable u w := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hadj' : (H.deleteEdges {e}).Adj a b := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hadj, fun h => hnot.1 (Set.mem_singleton_iff.mp h).symm⟩
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj') (ih hnot.2)

omit [Fintype B] in
private lemma reachable_iff_deleteEdges_or_bridge {H : SimpleGraph B} {a b u w : B}
    (hadj : H.Adj a b) :
    H.Reachable u w ↔
      (H.deleteEdges {s(a, b)}).Reachable u w ∨
      ((H.deleteEdges {s(a, b)}).Reachable u a ∧ (H.deleteEdges {s(a, b)}).Reachable b w) ∨
      ((H.deleteEdges {s(a, b)}).Reachable u b ∧ (H.deleteEdges {s(a, b)}).Reachable a w) := by
  constructor
  · intro hreach
    obtain ⟨p⟩ := hreach
    let q := p.toPath.val
    have hqp : q.IsPath := p.toPath.prop
    by_cases hmem : s(a, b) ∈ q.edges
    · -- Split simple path `q` at its unique traversal of `s(a, b)`.
      have hsplit : ∀ {x y : B} (w0 : H.Walk x y), w0.IsPath → s(a, b) ∈ w0.edges →
          ((H.deleteEdges {s(a, b)}).Reachable x a ∧ (H.deleteEdges {s(a, b)}).Reachable b y) ∨
          ((H.deleteEdges {s(a, b)}).Reachable x b ∧ (H.deleteEdges {s(a, b)}).Reachable a y) := by
        intro x y w0 hw0 hm
        induction w0 with
        | nil => simp at hm
        | @cons x1 x2 y1 h12 w1 ih =>
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
          have hnodup : (SimpleGraph.Walk.cons h12 w1).edges.Nodup := hw0.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          rcases hm with heq | hm1
          · have hnot1 : s(a, b) ∉ w1.edges := by rw [heq]; exact hnodup.1
            have hr1 : (H.deleteEdges {s(a, b)}).Reachable x2 y1 := walk_in_deleteEdges_of_not_mem w1 hnot1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr1⟩
            · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hr1⟩
          · have hne : s(x1, x2) ≠ s(a, b) := fun h => hnodup.1 (h ▸ hm1)
            have h12' : (H.deleteEdges {s(a, b)}).Adj x1 x2 := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨h12, fun h => hne (Set.mem_singleton_iff.mp h)⟩
            rcases ih hw0.of_cons hm1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · exact Or.inl ⟨(SimpleGraph.Adj.reachable h12').trans hl, hr⟩
            · exact Or.inr ⟨(SimpleGraph.Adj.reachable h12').trans hl, hr⟩
      exact Or.inr (hsplit q hqp hmem)
    · exact Or.inl (walk_in_deleteEdges_of_not_mem q hmem)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono (SimpleGraph.deleteEdges_le _)
    · exact (h1.mono (SimpleGraph.deleteEdges_le _)).trans
        ((SimpleGraph.Adj.reachable hadj).trans (h2.mono (SimpleGraph.deleteEdges_le _)))
    · exact (h1.mono (SimpleGraph.deleteEdges_le _)).trans
        ((SimpleGraph.Adj.reachable hadj.symm).trans (h2.mono (SimpleGraph.deleteEdges_le _)))

omit [Fintype B] in
private lemma acyclic_not_reachable_deleteEdges {H : SimpleGraph B} (hH : H.IsAcyclic)
    {a b : B} (hadj : H.Adj a b) : ¬ (H.deleteEdges {s(a, b)}).Reachable a b := by
  intro hreach
  obtain ⟨p⟩ := hreach
  let q := p.toPath.val
  have hqp : q.IsPath := p.toPath.prop
  let qH : H.Walk a b := q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hqHp : qH.IsPath := hqp.map (f := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)) (fun _ _ h => h)
  have hnot : s(a, b) ∉ qH.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    rcases hmem with ⟨e, he, heq⟩
    have he' : e ∈ (H.deleteEdges {s(a, b)}).edgeSet := q.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at he'
    have he_eq : e = s(a, b) := by
      cases e using Sym2.ind with
      | _ x y => simpa using heq
    exact he'.2 (Set.mem_singleton_iff.mpr he_eq)
  have hcyc : (SimpleGraph.Walk.cons hadj.symm qH).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff qH hadj.symm).mpr ⟨hqHp, by simpa [Sym2.eq_swap] using hnot⟩
  exact hH _ hcyc

private lemma cc_card_deleteEdges_of_acyclic {H : SimpleGraph B} (hH : H.IsAcyclic)
    {a b : B} (hadj : H.Adj a b) :
    Nat.card (H.deleteEdges {s(a, b)}).ConnectedComponent = Nat.card H.ConnectedComponent + 1 := by
  classical
  let H' := H.deleteEdges {s(a, b)}
  have hnab : ¬ H'.Reachable a b := acyclic_not_reachable_deleteEdges hH hadj
  have hne_cc : H'.connectedComponentMk a ≠ H'.connectedComponentMk b := by
    intro h; exact hnab (SimpleGraph.ConnectedComponent.exact h)
  let f : H'.ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hf_surj : Function.Surjective f := by
    intro c
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    exact ⟨H'.connectedComponentMk v, rfl⟩
  have hf_ab : f (H'.connectedComponentMk a) = f (H'.connectedComponentMk b) :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
  have hf_inj_on : ∀ c1 c2 : H'.ConnectedComponent,
      c1 ≠ H'.connectedComponentMk b → c2 ≠ H'.connectedComponentMk b →
      f c1 = f c2 → c1 = c2 := by
    intro c1 c2 h1b h2b hfeq
    obtain ⟨u, rfl⟩ := Quot.exists_rep c1
    obtain ⟨w, rfl⟩ := Quot.exists_rep c2
    have hreach : H.Reachable u w := SimpleGraph.ConnectedComponent.exact hfeq
    rw [reachable_iff_deleteEdges_or_bridge hadj] at hreach
    rcases hreach with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact SimpleGraph.ConnectedComponent.sound h
    · exact False.elim (h2b (SimpleGraph.ConnectedComponent.sound h2.symm))
    · exact False.elim (h1b (SimpleGraph.ConnectedComponent.sound h1))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard_erase : (Finset.univ.erase (H'.connectedComponentMk b)).card =
      Fintype.card H.ConnectedComponent := by
    apply Finset.card_bij (fun c _ => f c)
    · intro _ _; exact Finset.mem_univ _
    · intro c1 hc1 c2 hc2 hfeq
      exact hf_inj_on c1 c2 (Finset.mem_erase.mp hc1).1 (Finset.mem_erase.mp hc2).1 hfeq
    · intro c _
      obtain ⟨c', rfl⟩ := hf_surj c
      by_cases hcb : c' = H'.connectedComponentMk b
      · exact ⟨H'.connectedComponentMk a, Finset.mem_erase.mpr ⟨hne_cc, Finset.mem_univ _⟩,
          hcb ▸ hf_ab⟩
      · exact ⟨c', Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ _⟩, rfl⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_erase
  have hpos : 1 ≤ Fintype.card H'.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨H'.connectedComponentMk a⟩
  change Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent + 1
  omega

/-- Forest edge-component identity: `|E(H)| + c(H) = |B|` for every acyclic graph `H`. -/
private lemma acyclic_edge_add_cc (H : SimpleGraph B) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card + Nat.card H.ConnectedComponent = Fintype.card B := by
  classical
  induction hn : H.edgeFinset.card generalizing H with
  | zero =>
    have hempty : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hn
    have hbot : ∀ u w : B, ¬ H.Adj u w := by
      intro u w hadj
      have hm : s(u, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [hempty] at hm; exact Finset.notMem_empty _ hm
    have hcc : Nat.card H.ConnectedComponent = Fintype.card B := by
      rw [Nat.card_eq_fintype_card]
      symm
      apply Fintype.card_of_bijective (f := H.connectedComponentMk)
      refine ⟨?_, fun c => Quot.exists_rep c⟩
      intro u w heq
      have hr : H.Reachable u w := SimpleGraph.ConnectedComponent.exact heq
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | @cons _ x _ hadj _ => exact False.elim (hbot _ _ hadj)
    omega
  | succ k ih =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      let H' := H.deleteEdges {s(a, b)}
      have hH' : H'.IsAcyclic := acyclic_mono (SimpleGraph.deleteEdges_le _) hH
      have hedges : H'.edgeFinset = H.edgeFinset.erase s(a, b) := by
        ext e'
        simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase]
        tauto
      have hcard' : H'.edgeFinset.card = k := by
        rw [hedges, Finset.card_erase_of_mem he]; omega
      have hcc : Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent + 1 :=
        cc_card_deleteEdges_of_acyclic hH hadj
      have hih := ih H' hH' hcard'
      omega

/-- Graphic matroid rank of a finite edge set `E : Finset (Sym2 B)`. -/
private noncomputable def rankE (E : Finset (Sym2 B)) : ℕ :=
  Fintype.card B - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 B))).ConnectedComponent

private lemma rankE_eq_of_same_reachable {E₁ E₂ : Finset (Sym2 B)}
    (h : ∀ u w : B, (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 B))).Reachable u w ↔
      (SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 B))).Reachable u w) :
    rankE E₁ = rankE E₂ := by
  classical
  unfold rankE
  congr 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let H₁ := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 B))
  let H₂ := SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 B))
  refine Fintype.card_congr
    { toFun := Quot.lift H₂.connectedComponentMk (fun u w hr =>
        SimpleGraph.ConnectedComponent.sound ((h u w).mp hr))
      invFun := Quot.lift H₁.connectedComponentMk (fun u w hr =>
        SimpleGraph.ConnectedComponent.sound ((h u w).mpr hr))
      left_inv := fun c => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; rfl
      right_inv := fun c => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; rfl }

private lemma exists_spanning_forest_extending (E F₀ : Finset (Sym2 B))
    (hsub : F₀ ⊆ E) (hF₀_loopless : ∀ e ∈ F₀, ¬ e.IsDiag)
    (hF₀_acyc : (SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 B))).IsAcyclic) :
    ∃ F : Finset (Sym2 B), F₀ ⊆ F ∧ F ⊆ E ∧
      (∀ e ∈ F, ¬ e.IsDiag) ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).IsAcyclic ∧
      F.card = rankE E ∧
      (∀ u w : B, (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).Reachable u w ↔
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 B))).Reachable u w) := by
  classical
  let valid : Finset (Finset (Sym2 B)) :=
    E.powerset.filter (fun F => F₀ ⊆ F ∧ (∀ e ∈ F, ¬ e.IsDiag) ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).IsAcyclic)
  have hne : valid.Nonempty :=
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.refl _, hF₀_loopless, hF₀_acyc⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image valid Finset.card hne
  have hFspec := Finset.mem_filter.mp hFmem
  have hFE : F ⊆ E := Finset.mem_powerset.mp hFspec.1
  have hF0F : F₀ ⊆ F := hFspec.2.1
  have hFnd : ∀ e ∈ F, ¬ e.IsDiag := hFspec.2.2.1
  have hFacyc : (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).IsAcyclic := hFspec.2.2.2
  have hreach_eq : ∀ u w : B,
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).Reachable u w ↔
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 B))).Reachable u w := by
    intro u w
    constructor
    · exact fun hr => hr.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hFE))
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        have hmemE : s(a, b) ∈ E := hadj.1
        have hnab : a ≠ b := hadj.2
        have hrab : (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).Reachable a b := by
          by_cases hmemF : s(a, b) ∈ F
          · exact SimpleGraph.Adj.reachable ⟨hmemF, hnab⟩
          · let F' := insert s(a, b) F
            have hnotacyc : ¬ (SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).IsAcyclic := by
              intro hacyc'
              have hF'mem : F' ∈ valid := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hmemE hFE),
                  hF0F.trans (Finset.subset_insert _ _), ?_, hacyc'⟩
                intro e he
                rcases Finset.mem_insert.mp he with rfl | heF
                · simpa [Sym2.mk_isDiag_iff] using hnab
                · exact hFnd e heF
              have hle := hFmax F' hF'mem
              rw [Finset.card_insert_of_notMem hmemF] at hle
              omega
            unfold SimpleGraph.IsAcyclic at hnotacyc
            push Not at hnotacyc
            obtain ⟨z, cyc, hcyc⟩ := hnotacyc
            have hdel : (SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)} =
                SimpleGraph.fromEdgeSet (F : Set (Sym2 B)) := by
              ext x y
              simp only [F', SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
                Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨heq | hFxy, hxy⟩, hne⟩
                · exact False.elim (hne heq)
                · exact ⟨hFxy, hxy⟩
              · rintro ⟨hFxy, hxy⟩
                exact ⟨⟨Or.inr hFxy, hxy⟩, fun h => hmemF (h ▸ hFxy)⟩
            have hmem_cyc : s(a, b) ∈ cyc.edges := by
              by_contra hnot
              have hsubcyc : ∀ e ∈ cyc.edges, e ∈ (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).edgeSet := by
                intro e he
                have he' := cyc.edges_subset_edgeSet he
                have hne : e ≠ s(a, b) := fun h => hnot (h ▸ he)
                rw [← hdel, SimpleGraph.edgeSet_deleteEdges]
                exact ⟨he', hne⟩
              let cyc' := cyc.transfer (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))) (fun e he => hsubcyc e he)
              exact hFacyc cyc' (hcyc.transfer _)
            have hextract : ∀ {x y : B} (w0 : (SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).Walk x y),
                w0.edges.Nodup → s(a, b) ∈ w0.edges →
                ((SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)}).Reachable x a ∧
                  ((SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)}).Reachable b y ∨
                ((SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)}).Reachable x b ∧
                  ((SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)}).Reachable a y := by
              intro x y w0 hnod hm
              induction w0 with
              | nil => simp at hm
              | @cons x1 x2 y1 h12 w1 ihw =>
                rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnod
                simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
                rcases hm with heq | hm1
                · have hnotw1 : s(a, b) ∉ w1.edges := by rw [heq]; exact hnod.1
                  have hr1 := walk_in_deleteEdges_of_not_mem w1 hnotw1
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr1⟩
                  · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hr1⟩
                · have hne : s(x1, x2) ≠ s(a, b) := fun h => hnod.1 (h ▸ hm1)
                  have h12' : ((SimpleGraph.fromEdgeSet (F' : Set (Sym2 B))).deleteEdges {s(a, b)}).Adj x1 x2 :=
                    SimpleGraph.deleteEdges_adj.mpr ⟨h12, fun h => hne (Set.mem_singleton_iff.mp h)⟩
                  rcases ihw hnod.2 hm1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
                  · exact Or.inl ⟨(SimpleGraph.Adj.reachable h12').trans hl, hr⟩
                  · exact Or.inr ⟨(SimpleGraph.Adj.reachable h12').trans hl, hr⟩
            rcases hextract cyc hcyc.edges_nodup hmem_cyc with ⟨hza, hbz⟩ | ⟨hzb, haz⟩
            · rw [hdel] at hza hbz; exact hza.symm.trans hbz.symm
            · rw [hdel] at hzb haz; exact haz.trans hzb
        exact hrab.trans ih
  have hsum := acyclic_edge_add_cc (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))) hFacyc
  have hsum' : F.card + Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).ConnectedComponent =
      Fintype.card B := by
    convert hsum using 2
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h => ⟨h, hFnd e h⟩, fun h => h.1⟩
  have hr_eq : rankE F = rankE E := rankE_eq_of_same_reachable hreach_eq
  refine ⟨F, hF0F, hFE, hFnd, hFacyc, ?_, hreach_eq⟩
  rw [← hr_eq]
  unfold rankE
  omega

omit [Fintype B] [DecidableEq B] in
private lemma empty_fromEdgeSet_acyclic :
    (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 B)) : Set (Sym2 B))).IsAcyclic := by
  have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 B)) : Set (Sym2 B)) = ⊥ := by
    ext u v; simp
  rw [hbot]
  intro u c hc
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | cons h _ => exact h

private lemma rankE_mono {E₁ E₂ : Finset (Sym2 B)} (h : E₁ ⊆ E₂) : rankE E₁ ≤ rankE E₂ := by
  classical
  unfold rankE
  have hle : SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 B)) ≤ SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 B)) :=
    SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)
  have hcc : Nat.card (SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 B))).ConnectedComponent ≤
      Nat.card (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 B))).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective
      (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))
      (fun c => by
        obtain ⟨v, rfl⟩ := Quot.exists_rep c
        exact ⟨(SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 B))).connectedComponentMk v, rfl⟩)
  omega

/-- Submodularity of the graphic matroid rank function `rankE`. -/
private lemma rankE_submodular (E₁ E₂ : Finset (Sym2 B)) :
    rankE (E₁ ∪ E₂) + rankE (E₁ ∩ E₂) ≤ rankE E₁ + rankE E₂ := by
  classical
  obtain ⟨F₀, _, hF₀_sub, hF₀_nd, hF₀_acyc, hF₀_card, _⟩ :=
    exists_spanning_forest_extending (E₁ ∩ E₂) ∅ (Finset.empty_subset _) (by simp)
      empty_fromEdgeSet_acyclic
  obtain ⟨F₁, hF₀F₁, hF₁E₁, _, _, hF₁_card, hreach₁⟩ :=
    exists_spanning_forest_extending E₁ F₀ (hF₀_sub.trans Finset.inter_subset_left) hF₀_nd hF₀_acyc
  obtain ⟨F₂, hF₀F₂, hF₂E₂, _, _, hF₂_card, hreach₂⟩ :=
    exists_spanning_forest_extending E₂ F₀ (hF₀_sub.trans Finset.inter_subset_right) hF₀_nd hF₀_acyc
  have hreach_u : ∀ u w : B,
      (SimpleGraph.fromEdgeSet ((F₁ ∪ F₂ : Finset (Sym2 B)) : Set (Sym2 B))).Reachable u w ↔
      (SimpleGraph.fromEdgeSet ((E₁ ∪ E₂ : Finset (Sym2 B)) : Set (Sym2 B))).Reachable u w := by
    intro u w
    constructor
    · exact fun hr => hr.mono (SimpleGraph.fromEdgeSet_mono
        (Finset.coe_subset.mpr (Finset.union_subset_union hF₁E₁ hF₂E₂)))
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        have hmem : s(a, b) ∈ E₁ ∪ E₂ := hadj.1
        have hrab : (SimpleGraph.fromEdgeSet ((F₁ ∪ F₂ : Finset (Sym2 B)) : Set (Sym2 B))).Reachable a b := by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact ((hreach₁ a b).mpr (SimpleGraph.Adj.reachable ⟨h1, hadj.2⟩)).mono
              (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))
          · exact ((hreach₂ a b).mpr (SimpleGraph.Adj.reachable ⟨h2, hadj.2⟩)).mono
              (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_right))
        exact hrab.trans ih
  obtain ⟨F₃, _, hF₃sub, _, _, hF₃_card, _⟩ :=
    exists_spanning_forest_extending (F₁ ∪ F₂) ∅ (Finset.empty_subset _) (by simp)
      empty_fromEdgeSet_acyclic
  have hr_u : rankE (E₁ ∪ E₂) = F₃.card := by
    rw [hF₃_card]; exact (rankE_eq_of_same_reachable hreach_u).symm
  have hle3 : F₃.card ≤ (F₁ ∪ F₂).card := Finset.card_le_card hF₃sub
  have hcard_u := Finset.card_union_add_card_inter F₁ F₂
  have hF0_inter : F₀.card ≤ (F₁ ∩ F₂).card :=
    Finset.card_le_card (Finset.subset_inter hF₀F₁ hF₀F₂)
  omega

/-- All non-diagonal edges inside a vertex set `S`. -/
private def edgesOfSet (S : Finset B) : Finset (Sym2 B) :=
  S.offDiag.image (fun p => s(p.1, p.2))

omit [Fintype B] in
private lemma mem_edgesOfSet_of_ne {S : Finset B} {x y : B} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    s(x, y) ∈ edgesOfSet S :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩

omit [Fintype B] in
private lemma edgesOfSet_pair {x y : B} (hne : x ≠ y) :
    edgesOfSet ({x, y} : Finset B) = {s(x, y)} := by
  ext e
  simp only [edgesOfSet, Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  · rintro rfl
    exact ⟨x, y, ⟨Or.inl rfl, Or.inr rfl, hne⟩, rfl⟩

omit [Fintype B] in
private lemma edgesOfSet_mono {S₁ S₂ : Finset B} (h : S₁ ⊆ S₂) : edgesOfSet S₁ ⊆ edgesOfSet S₂ := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
  have hxy' := Finset.mem_offDiag.mp hxy
  exact mem_edgesOfSet_of_ne (h hxy'.1) (h hxy'.2.1) hxy'.2.2

/-- Under `HP`, every subfamily `X ⊆ T` satisfies Rado's rank condition `|X| ≤ rankE(E(X))`. -/
private lemma hp_implies_rado {T : Type} [Fintype T] [DecidableEq T]
    (A : T → Finset B)
    (hHP : ∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card)
    (X : Finset T) :
    X.card ≤ rankE (X.biUnion (fun t => edgesOfSet (A t))) := by
  classical
  let E := X.biUnion (fun t => edgesOfSet (A t))
  let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 B))
  let R : Finset B := Finset.univ.image (fun c : H.ConnectedComponent => Quot.out c)
  let S : Finset B := Finset.univ \ R
  have hRcard : R.card = Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro c1 c2 heq
      have h1 : H.connectedComponentMk (Quot.out c1) = c1 := Quot.out_eq c1
      have h2 : H.connectedComponentMk (Quot.out c2) = c2 := Quot.out_eq c2
      exact h1.symm.trans ((congrArg H.connectedComponentMk heq).trans h2)
  have hScard : S.card = rankE E := by
    unfold rankE
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, hRcard]
  have hsub : X ⊆ Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    by_cases hAt : (A t).Nonempty
    · obtain ⟨u0, hu0⟩ := hAt
      let c0 := H.connectedComponentMk u0
      have hdiff_sub : (A t) \ S ⊆ {Quot.out c0} := by
        intro w hw
        have hwA := (Finset.mem_sdiff.mp hw).1
        have hwS := (Finset.mem_sdiff.mp hw).2
        have hwR : w ∈ R := by
          by_contra hnot
          exact hwS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
        rcases Finset.mem_image.mp hwR with ⟨c, _, rfl⟩
        have hc_eq : c = c0 := by
          rw [← Quot.out_eq c]
          by_cases hwu : Quot.out c = u0
          · exact congrArg H.connectedComponentMk hwu
          · have hadj : H.Adj (Quot.out c) u0 := by
              refine ⟨?_, hwu⟩
              exact Finset.mem_biUnion.mpr ⟨t, ht, mem_edgesOfSet_of_ne hwA hu0 hwu⟩
            exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
        rw [hc_eq, Finset.mem_singleton]
      exact (Finset.card_le_card hdiff_sub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hAt
      simp [hAt]
  exact (Finset.card_le_card hsub).trans ((hHP S).trans (le_of_eq hScard))

/-- Rado's 1942 shrinking proof for graphic matroids: if every set has size ≥ 2 and every subfamily
satisfies `|X| ≤ rankE(E(X))`, there exists a rainbow forest `e : T → B × B`. -/
private lemma rado_rainbow_forest {T : Type} [Fintype T] [DecidableEq T] :
    ∀ (N : ℕ) (A : T → Finset B),
      (∑ t : T, (A t).card) = N →
      (∀ t : T, 2 ≤ (A t).card) →
      (∀ X : Finset T, X.card ≤ rankE (X.biUnion (fun t => edgesOfSet (A t)))) →
      ∃ e : T → B × B,
        (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
        Function.Injective (fun t => s((e t).1, (e t).2)) ∧
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN hge2 hrado
    by_cases hall2 : ∀ t : T, (A t).card = 2
    · -- Base case: every set `A t` is a single pair `{a_t, b_t}`.
      have hpair : ∀ t : T, ∃ p : B × B, p.1 ∈ A t ∧ p.2 ∈ A t ∧ p.1 ≠ p.2 ∧ A t = {p.1, p.2} := by
        intro t
        obtain ⟨a, b, hab, hAt⟩ := Finset.card_eq_two.mp (hall2 t)
        exact ⟨(a, b), hAt ▸ Finset.mem_insert_self a {b},
          hAt ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, hAt⟩
      choose e he1 he2 hne hAeq using hpair
      have hinj : Function.Injective (fun t => s((e t).1, (e t).2)) := by
        intro t1 t2 heq
        by_contra hnt
        let X : Finset T := {t1, t2}
        have hEX : X.biUnion (fun t => edgesOfSet (A t)) = {s((e t1).1, (e t1).2)} := by
          ext ee
          simp only [X, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨t, ht1 | ht2, hee⟩
            · rw [ht1, hAeq t1, edgesOfSet_pair (hne t1), Finset.mem_singleton] at hee; exact hee
            · rw [ht2, hAeq t2, edgesOfSet_pair (hne t2), Finset.mem_singleton] at hee; exact hee.trans heq.symm
          · rintro rfl
            exact ⟨t1, Or.inl rfl, by rw [hAeq t1, edgesOfSet_pair (hne t1)]; simp⟩
        have hle := hrado X
        rw [Finset.card_pair hnt, hEX] at hle
        obtain ⟨F, _, hFsub, _, _, hFcard, _⟩ :=
          exists_spanning_forest_extending ({s((e t1).1, (e t1).2)} : Finset (Sym2 B)) ∅
            (Finset.empty_subset _) (by simp) empty_fromEdgeSet_acyclic
        have hF1 : F.card ≤ 1 := (Finset.card_le_card hFsub).trans (by simp)
        omega
      let Eall : Finset (Sym2 B) := Finset.univ.biUnion (fun t => edgesOfSet (A t))
      have hEall : Eall = Finset.univ.image (fun t => s((e t).1, (e t).2)) := by
        ext ee
        simp only [Eall, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨t, ht⟩
          rw [hAeq t, edgesOfSet_pair (hne t), Finset.mem_singleton] at ht
          exact ⟨t, ht.symm⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t, by rw [hAeq t, edgesOfSet_pair (hne t)]; simp⟩
      have hEcard : Eall.card = Fintype.card T := by
        rw [hEall, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      obtain ⟨F, _, hFsub, _, hFacyc, hFcard, _⟩ :=
        exists_spanning_forest_extending Eall ∅ (Finset.empty_subset _) (by simp)
          empty_fromEdgeSet_acyclic
      have hrall : Fintype.card T ≤ rankE Eall := by
        simpa [Eall] using hrado Finset.univ
      have hFE : F = Eall := Finset.eq_of_subset_of_card_le hFsub (by omega)
      have hGeq : SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y)) =
          SimpleGraph.fromEdgeSet (Eall : Set (Sym2 B)) := by
        ext x y
        simp only [SimpleGraph.fromRel_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, hEall,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne', ⟨t, ht⟩ | ⟨t, ht⟩⟩
          · exact ⟨⟨t, by rw [ht]⟩, hne'⟩
          · exact ⟨⟨t, by rw [ht]; exact Sym2.eq_swap⟩, hne'⟩
        · rintro ⟨⟨t, ht⟩, hne'⟩
          rw [Sym2.eq_iff] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hne', Or.inl ⟨t, Prod.ext h1 h2⟩⟩
          · exact ⟨hne', Or.inr ⟨t, Prod.ext h1 h2⟩⟩
      refine ⟨e, fun t => ⟨he1 t, he2 t, hne t⟩, hinj, ?_⟩
      rw [hGeq, ← hFE]
      exact hFacyc
    · -- Inductive step: some set `A t₀` has size ≥ 3; shrink by deleting `x` or `y` using submodularity.
      push Not at hall2
      obtain ⟨t0, ht0_ne⟩ := hall2
      have ht0_ge3 : 3 ≤ (A t0).card := by have := hge2 t0; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A t0).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((A t0).erase x).card)
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyA : y ∈ A t0 := (Finset.mem_erase.mp hy).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
        0 < (((A t0).erase x).erase y).card)
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzA : z ∈ A t0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      let A1 : T → Finset B := Function.update A t0 ((A t0).erase x)
      let A2 : T → Finset B := Function.update A t0 ((A t0).erase y)
      have hsub1 : ∀ t, A1 t ⊆ A t := fun t => by
        by_cases h : t = t0
        · subst h; simp [A1, Finset.erase_subset]
        · simp [A1, h]
      have hsub2 : ∀ t, A2 t ⊆ A t := fun t => by
        by_cases h : t = t0
        · subst h; simp [A2, Finset.erase_subset]
        · simp [A2, h]
      have hge2_1 : ∀ t, 2 ≤ (A1 t).card := fun t => by
        by_cases h : t = t0
        · subst h; simp [A1, Finset.card_erase_of_mem hx]; omega
        · simp [A1, h, hge2 t]
      have hge2_2 : ∀ t, 2 ≤ (A2 t).card := fun t => by
        by_cases h : t = t0
        · subst h; simp [A2, Finset.card_erase_of_mem hyA]; omega
        · simp [A2, h, hge2 t]
      have hsum1 : (∑ t : T, (A1 t).card) = N - 1 := by
        have h1 := Finset.sum_erase_add (Finset.univ : Finset T) (fun t => (A1 t).card) (Finset.mem_univ t0)
        have h0 := Finset.sum_erase_add (Finset.univ : Finset T) (fun t => (A t).card) (Finset.mem_univ t0)
        have heq : ∑ t ∈ Finset.univ.erase t0, (A1 t).card = ∑ t ∈ Finset.univ.erase t0, (A t).card :=
          Finset.sum_congr rfl (fun t ht => by simp [A1, (Finset.mem_erase.mp ht).1])
        have ht0c : (A1 t0).card = (A t0).card - 1 := by simp [A1, Finset.card_erase_of_mem hx]
        omega
      have hsum2 : (∑ t : T, (A2 t).card) = N - 1 := by
        have h2 := Finset.sum_erase_add (Finset.univ : Finset T) (fun t => (A2 t).card) (Finset.mem_univ t0)
        have h0 := Finset.sum_erase_add (Finset.univ : Finset T) (fun t => (A t).card) (Finset.mem_univ t0)
        have heq : ∑ t ∈ Finset.univ.erase t0, (A2 t).card = ∑ t ∈ Finset.univ.erase t0, (A t).card :=
          Finset.sum_congr rfl (fun t ht => by simp [A2, (Finset.mem_erase.mp ht).1])
        have ht0c : (A2 t0).card = (A t0).card - 1 := by simp [A2, Finset.card_erase_of_mem hyA]
        omega
      have hNpos : N - 1 < N := by
        have hle := Finset.single_le_sum (f := fun t => (A t).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
        omega
      by_cases hr1 : ∀ X : Finset T, X.card ≤ rankE (X.biUnion (fun t => edgesOfSet (A1 t)))
      · obtain ⟨e, he, hinj, hacyc⟩ := ih (N - 1) hNpos A1 hsum1 hge2_1 hr1
        exact ⟨e, fun t => ⟨hsub1 t (he t).1, hsub1 t (he t).2.1, (he t).2.2⟩, hinj, hacyc⟩
      · by_cases hr2 : ∀ X : Finset T, X.card ≤ rankE (X.biUnion (fun t => edgesOfSet (A2 t)))
        · obtain ⟨e, he, hinj, hacyc⟩ := ih (N - 1) hNpos A2 hsum2 hge2_2 hr2
          exact ⟨e, fun t => ⟨hsub2 t (he t).1, hsub2 t (he t).2.1, (he t).2.2⟩, hinj, hacyc⟩
        · push Not at hr1 hr2
          obtain ⟨X1, hX1⟩ := hr1
          obtain ⟨X2, hX2⟩ := hr2
          have ht0_1 : t0 ∈ X1 := by
            by_contra hnot
            have heq : X1.biUnion (fun t => edgesOfSet (A1 t)) = X1.biUnion (fun t => edgesOfSet (A t)) :=
              Finset.biUnion_congr rfl (fun t ht => by simp [A1, show t ≠ t0 from fun h => hnot (h ▸ ht)])
            rw [heq] at hX1
            have := hrado X1
            omega
          have ht0_2 : t0 ∈ X2 := by
            by_contra hnot
            have heq : X2.biUnion (fun t => edgesOfSet (A2 t)) = X2.biUnion (fun t => edgesOfSet (A t)) :=
              Finset.biUnion_congr rfl (fun t ht => by simp [A2, show t ≠ t0 from fun h => hnot (h ▸ ht)])
            rw [heq] at hX2
            have := hrado X2
            omega
          let E1 := X1.biUnion (fun t => edgesOfSet (A1 t))
          let E2 := X2.biUnion (fun t => edgesOfSet (A2 t))
          have hsubmod := rankE_submodular E1 E2
          -- Lower bound `rankE (E1 ∩ E2)` via `(X1 ∩ X2) \ {t0}`:
          let Y := (X1 ∩ X2).erase t0
          have hEY : Y.biUnion (fun t => edgesOfSet (A t)) ⊆ E1 ∩ E2 := by
            intro ee hee
            rcases Finset.mem_biUnion.mp hee with ⟨t, ht, hmem⟩
            have hnt := (Finset.mem_erase.mp ht).1
            have h12 := Finset.mem_inter.mp (Finset.mem_erase.mp ht).2
            refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, h12.1, ?_⟩,
              Finset.mem_biUnion.mpr ⟨t, h12.2, ?_⟩⟩
            · simpa [A1, hnt] using hmem
            · simpa [A2, hnt] using hmem
          have hY_le : Y.card ≤ rankE (E1 ∩ E2) := (hrado Y).trans (rankE_mono hEY)
          -- Lower bound `rankE (E1 ∪ E2)` via `X1 ∪ X2` (using the 3rd point `z ∈ A t0 \ {x, y}`!):
          have hreach_u : ∀ u w : B,
              (SimpleGraph.fromEdgeSet (((X1 ∪ X2).biUnion (fun t => edgesOfSet (A t)) : Finset (Sym2 B)) : Set (Sym2 B))).Reachable u w →
              (SimpleGraph.fromEdgeSet ((E1 ∪ E2 : Finset (Sym2 B)) : Set (Sym2 B))).Reachable u w := by
            intro u w hr
            obtain ⟨p⟩ := hr
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b c hadj _ ihp =>
              have hmem := Finset.mem_biUnion.mp hadj.1
              rcases hmem with ⟨t, ht, hab⟩
              have hrab : (SimpleGraph.fromEdgeSet ((E1 ∪ E2 : Finset (Sym2 B)) : Set (Sym2 B))).Reachable a b := by
                by_cases htt0 : t = t0
                · rw [htt0] at hab
                  rcases Finset.mem_image.mp hab with ⟨⟨a', b'⟩, hab', heq⟩
                  have h' := Finset.mem_offDiag.mp hab'
                  have haA : a ∈ A t0 := by
                    rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                  have hbA : b ∈ A t0 := by
                    rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                  by_cases hax : a ≠ x ∧ b ≠ x
                  · have hm1 : s(a, b) ∈ edgesOfSet (A1 t0) := by
                      simpa [A1] using mem_edgesOfSet_of_ne (Finset.mem_erase.mpr ⟨hax.1, haA⟩)
                        (Finset.mem_erase.mpr ⟨hax.2, hbA⟩) hadj.2
                    exact SimpleGraph.Adj.reachable ⟨Finset.mem_union_left E2
                      (Finset.mem_biUnion.mpr ⟨t0, ht0_1, hm1⟩), hadj.2⟩
                  · by_cases hay : a ≠ y ∧ b ≠ y
                    · have hm2 : s(a, b) ∈ edgesOfSet (A2 t0) := by
                        simpa [A2] using mem_edgesOfSet_of_ne (Finset.mem_erase.mpr ⟨hay.1, haA⟩)
                          (Finset.mem_erase.mpr ⟨hay.2, hbA⟩) hadj.2
                      exact SimpleGraph.Adj.reachable ⟨Finset.mem_union_right E1
                        (Finset.mem_biUnion.mpr ⟨t0, ht0_2, hm2⟩), hadj.2⟩
                    · -- `{a, b} = {x, y}`: connect through `z` (`x - z` in `A2`, `z - y` in `A1`)!
                      have hmxz : s(x, z) ∈ edgesOfSet (A2 t0) := by
                        simpa [A2] using mem_edgesOfSet_of_ne (Finset.mem_erase.mpr ⟨hxy.symm, hx⟩)
                          (Finset.mem_erase.mpr ⟨hzy, hzA⟩) hzx.symm
                      have hxz : (SimpleGraph.fromEdgeSet ((E1 ∪ E2 : Finset (Sym2 B)) : Set (Sym2 B))).Reachable x z :=
                        SimpleGraph.Adj.reachable ⟨Finset.mem_union_right E1
                          (Finset.mem_biUnion.mpr ⟨t0, ht0_2, hmxz⟩), hzx.symm⟩
                      have hmzy : s(z, y) ∈ edgesOfSet (A1 t0) := by
                        simpa [A1] using mem_edgesOfSet_of_ne (Finset.mem_erase.mpr ⟨hzx, hzA⟩)
                          (Finset.mem_erase.mpr ⟨hxy, hyA⟩) hzy
                      have hzy_r : (SimpleGraph.fromEdgeSet ((E1 ∪ E2 : Finset (Sym2 B)) : Set (Sym2 B))).Reachable z y :=
                        SimpleGraph.Adj.reachable ⟨Finset.mem_union_left E2
                          (Finset.mem_biUnion.mpr ⟨t0, ht0_1, hmzy⟩), hzy⟩
                      by_cases hax' : a = x
                      · have hby' : b = y := by
                          by_contra hby; exact hay ⟨hax' ▸ hxy.symm, hby⟩
                        rw [hax', hby']; exact hxz.trans hzy_r
                      · have hbx' : b = x := by
                          by_contra hbx; exact hax ⟨hax', hbx⟩
                        have hay' : a = y := by
                          by_contra hay1; exact hay ⟨hay1, hbx' ▸ hxy.symm⟩
                        rw [hay', hbx']; exact (hxz.trans hzy_r).symm
                · rcases Finset.mem_union.mp ht with h1 | h2
                  · exact SimpleGraph.Adj.reachable ⟨Finset.mem_union_left E2 (Finset.mem_biUnion.mpr
                      ⟨t, h1, by simpa [A1, htt0] using hab⟩), hadj.2⟩
                  · exact SimpleGraph.Adj.reachable ⟨Finset.mem_union_right E1 (Finset.mem_biUnion.mpr
                      ⟨t, h2, by simpa [A2, htt0] using hab⟩), hadj.2⟩
              exact hrab.trans ihp
          have hEU_sub : E1 ∪ E2 ⊆ (X1 ∪ X2).biUnion (fun t => edgesOfSet (A t)) := by
            intro ee hee
            rcases Finset.mem_union.mp hee with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, hmem⟩
              exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_union_left X2 ht, edgesOfSet_mono (hsub1 t) hmem⟩
            · rcases Finset.mem_biUnion.mp h2 with ⟨t, ht, hmem⟩
              exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_union_right X1 ht, edgesOfSet_mono (hsub2 t) hmem⟩
          have hr_eq_u : rankE (E1 ∪ E2) = rankE ((X1 ∪ X2).biUnion (fun t => edgesOfSet (A t))) := by
            apply rankE_eq_of_same_reachable
            intro u w
            exact ⟨fun h => h.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hEU_sub)),
              hreach_u u w⟩
          have hU_le : (X1 ∪ X2).card ≤ rankE (E1 ∪ E2) := by
            rw [hr_eq_u]; exact hrado (X1 ∪ X2)
          have hYcard : Y.card + 1 = (X1 ∩ X2).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ht0_1, ht0_2⟩)]
            have hpos : 1 ≤ (X1 ∩ X2).card := Finset.one_le_card.mpr ⟨t0, Finset.mem_inter.mpr ⟨ht0_1, ht0_2⟩⟩
            omega
          have hX1' : rankE E1 < X1.card := hX1
          have hX2' : rankE E2 < X2.card := hX2
          have hcard_sum := Finset.card_union_add_card_inter X1 X2
          omega

omit [Fintype B] [DecidableEq B] in
/-- Simple path uniqueness of the edge incident to the endpoint `u`. -/
private lemma path_unique_edge_at_end {H : SimpleGraph B} {r u : B} (p : H.Walk r u)
    (hp : p.IsPath) {e1 e2 : Sym2 B} (h1 : e1 ∈ p.edges) (h2 : e2 ∈ p.edges)
    (hu1 : u ∈ e1) (hu2 : u ∈ e2) : e1 = e2 := by
  induction p with
  | nil => simp at h1
  | @cons a b c hadj p' ih =>
    have hnod : (SimpleGraph.Walk.cons hadj p').support.Nodup := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
    have hac : a ≠ c := fun h => hnod.1 (h ▸ SimpleGraph.Walk.end_mem_support p')
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · rfl
    · simp only [Sym2.mem_iff] at hu1
      rcases hu1 with hca | rfl
      · exact absurd hca.symm hac
      · -- `b = c`, so `p'` is a path from `c` to `c`, hence `p' = nil`, contradicting `h2' ∈ p'.edges`.
        have hp'nil : p' = SimpleGraph.Walk.nil := by
          cases p' with
          | nil => rfl
          | @cons _ d _ hbd p'' =>
            have hnd' := hp.of_cons.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
            exact False.elim (hnd'.1 (SimpleGraph.Walk.end_mem_support p''))
        rw [hp'nil] at h2'; simp at h2'
    · simp only [Sym2.mem_iff] at hu2
      rcases hu2 with hca | rfl
      · exact absurd hca.symm hac
      · have hp'nil : p' = SimpleGraph.Walk.nil := by
          cases p' with
          | nil => rfl
          | @cons _ d _ hbd p'' =>
            have hnd' := hp.of_cons.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
            exact False.elim (hnd'.1 (SimpleGraph.Walk.end_mem_support p''))
        rw [hp'nil] at h1'; simp at h1'
    · exact ih hp.of_cons h1' h2' hu1 hu2

/-- Backward-closure obstruction theorem: under `HP`, at every rainbow spanning tree `e` with
canonical over-capacity root `r`, no set `S ⊇ {r, v}` avoiding free leaves can trap all its
tree-parent colors `t` into `|(A t) \ S| ≤ 1`. -/
private lemma backward_closure_obstruction {T : Type} [Fintype T] [DecidableEq T]
    (A : T → Finset B) (v : B)
    (hcard : Fintype.card T + 1 = Fintype.card B)
    (hHP : ∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card)
    (e : T → B × B)
    (he_valid : ∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2)
    (he_inj : Function.Injective (fun t => s((e t).1, (e t).2)))
    (hacyc : (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic)
    (r : B)
    (hr : (r = v ∧ 2 ≤ (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree v) ∨
      (r ≠ v ∧ (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree v ≤ 1 ∧
        3 ≤ (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree r))
    (S : Finset B) (hrS : r ∈ S) (hvS : v ∈ S)
    (hno_leaf : ∀ x ∈ S, x ≠ v →
      2 ≤ (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).degree x) :
    ∃ t : T, (if ((SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).deleteEdges
        {s((e t).1, (e t).2)}).Reachable r (e t).1 then (e t).1 else (e t).2) ∈ S ∧
      2 ≤ ((A t) \ S).card := by
  classical
  let G := SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))
  have hedges : G.edgeFinset = Finset.univ.image (fun t : T => s((e t).1, (e t).2)) := by
    ext ee
    induction ee using Sym2.ind with
    | _ x y =>
      simp only [G, SimpleGraph.mem_edgeFinset, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨t, ht⟩ | ⟨t, ht⟩⟩
        · exact ⟨t, by rw [ht]⟩
        · exact ⟨t, by rw [ht]; exact Sym2.eq_swap⟩
      · rintro ⟨t, ht⟩
        rw [Sym2.eq_iff] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ h2 ▸ (he_valid t).2.2, Or.inl ⟨t, Prod.ext h1 h2⟩⟩
        · exact ⟨h1 ▸ h2 ▸ (he_valid t).2.2.symm, Or.inr ⟨t, Prod.ext h1 h2⟩⟩
  have hEcard : G.edgeFinset.card = Fintype.card T := by
    rw [hedges, Finset.card_image_of_injective _ he_inj, Finset.card_univ]
  have hcc1 : Nat.card G.ConnectedComponent = 1 := by
    have hsum := acyclic_edge_add_cc G hacyc
    omega
  have hconn : G.Connected := by
    have hpre : G.Preconnected := by
      intro x y
      rw [Nat.card_eq_fintype_card] at hcc1
      have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
    exact @SimpleGraph.Connected.mk _ G hpre ⟨r⟩
  let par : T → B := fun t =>
    if (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (e t).1 then (e t).1 else (e t).2
  let ch : T → B := fun t =>
    if (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (e t).1 then (e t).2 else (e t).1
  have hadj_t : ∀ t : T, G.Adj (e t).1 (e t).2 := fun t =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(he_valid t).2.2, Or.inl ⟨t, rfl⟩⟩
  have hpar_reach : ∀ t : T, (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (par t) ∧
      ¬ (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (ch t) := by
    intro t
    have hnab := acyclic_not_reachable_deleteEdges hacyc (hadj_t t)
    have hrr := hconn r (e t).1
    rw [reachable_iff_deleteEdges_or_bridge (hadj_t t)] at hrr
    by_cases h1 : (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (e t).1
    · simp only [par, ch, if_pos h1]
      exact ⟨h1, fun h2 => hnab (h1.symm.trans h2)⟩
    · simp only [par, ch, if_neg h1]
      have h2 : (G.deleteEdges {s((e t).1, (e t).2)}).Reachable r (e t).2 := by
        rcases hrr with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · exact absurd h h1
        · exact h
      exact ⟨h2, h1⟩
  have hch_ne_r : ∀ t : T, ch t ≠ r := by
    intro t heq
    have hnr := (hpar_reach t).2
    rw [heq] at hnr
    exact hnr (SimpleGraph.Reachable.refl r)
  have hch_inj : Function.Injective ch := by
    intro t1 t2 heq
    let u := ch t1
    obtain ⟨p0⟩ := hconn r u
    let p := p0.toPath.val
    have hp : p.IsPath := p0.toPath.prop
    have hm1 : s((e t1).1, (e t1).2) ∈ p.edges := by
      by_contra hnot
      exact (hpar_reach t1).2 (walk_in_deleteEdges_of_not_mem p hnot)
    have hm2 : s((e t2).1, (e t2).2) ∈ p.edges := by
      by_contra hnot
      have hnr := (hpar_reach t2).2
      have hr2 : (G.deleteEdges {s((e t2).1, (e t2).2)}).Reachable r (ch t2) := by
        rw [← heq]; exact walk_in_deleteEdges_of_not_mem p hnot
      exact hnr hr2
    have hu1 : u ∈ s((e t1).1, (e t1).2) := by
      simp only [u, ch]; split_ifs <;> simp
    have hu2 : u ∈ s((e t2).1, (e t2).2) := by
      change ch t1 ∈ s((e t2).1, (e t2).2)
      rw [heq]; simp only [ch]; split_ifs <;> simp
    exact he_inj (path_unique_edge_at_end p hp hm1 hm2 hu1 hu2)
  have hch_surj : ∀ u : B, u ≠ r → ∃ t : T, ch t = u := by
    have himg : Finset.univ.image ch = Finset.univ.erase r := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hch_ne_r t, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hch_inj, Finset.card_univ,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        omega
    intro u hur
    have hu : u ∈ Finset.univ.image ch := himg ▸ Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩
    rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  -- For any vertex `u`, every incident edge `t` has either `par t = u` or `ch t = u` (disjointly).
  have hinc_card : ∀ u : B,
      (Finset.univ.filter (fun t : T => par t = u)).card +
      (Finset.univ.filter (fun t : T => ch t = u)).card = G.degree u := by
    intro u
    have hdisj : Disjoint (Finset.univ.filter (fun t : T => par t = u))
        (Finset.univ.filter (fun t : T => ch t = u)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have hp := (Finset.mem_filter.mp h1).2
      have hc := (Finset.mem_filter.mp h2).2
      have hne : par t ≠ ch t := by
        simp only [par, ch]; split_ifs
        · exact (he_valid t).2.2
        · exact (he_valid t).2.2.symm
      exact hne (hp.trans hc.symm)
    rw [← Finset.card_union_of_disjoint hdisj, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun t _ => if par t = u then ch t else par t)
    · intro t ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp ht with h1 | h2
      · have hp := (Finset.mem_filter.mp h1).2
        rw [if_pos hp, ← hp]
        simp only [par, ch]; split_ifs
        · exact hadj_t t
        · exact (hadj_t t).symm
      · have hc := (Finset.mem_filter.mp h2).2
        have hnp : par t ≠ u := fun hp => Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hp⟩) h2
        rw [if_neg hnp, ← hc]
        simp only [par, ch]; split_ifs
        · exact (hadj_t t).symm
        · exact hadj_t t
    · intro t1 ht1 t2 ht2 heq
      have hsym1 : s(u, if par t1 = u then ch t1 else par t1) = s((e t1).1, (e t1).2) := by
        rcases Finset.mem_union.mp ht1 with h1 | h2
        · have hp := (Finset.mem_filter.mp h1).2
          rw [if_pos hp, ← hp]; simp only [par, ch]; split_ifs; rfl; exact Sym2.eq_swap
        · have hc := (Finset.mem_filter.mp h2).2
          have hnp : par t1 ≠ u := fun hp => Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t1, hp⟩) h2
          rw [if_neg hnp, ← hc]; simp only [par, ch]; split_ifs; exact Sym2.eq_swap; rfl
      have hsym2 : s(u, if par t2 = u then ch t2 else par t2) = s((e t2).1, (e t2).2) := by
        rcases Finset.mem_union.mp ht2 with h1 | h2
        · have hp := (Finset.mem_filter.mp h1).2
          rw [if_pos hp, ← hp]; simp only [par, ch]; split_ifs; rfl; exact Sym2.eq_swap
        · have hc := (Finset.mem_filter.mp h2).2
          have hnp : par t2 ≠ u := fun hp => Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t2, hp⟩) h2
          rw [if_neg hnp, ← hc]; simp only [par, ch]; split_ifs; exact Sym2.eq_swap; rfl
      exact he_inj (hsym1.symm.trans ((congrArg (s(u, ·)) heq).trans hsym2))
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hmem : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hw
      rw [hedges] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      have hpair : (par t = u ∧ ch t = w) ∨ (ch t = u ∧ par t = w) := by
        rw [Sym2.eq_iff] at ht
        simp only [par, ch]; split_ifs <;> tauto
      rcases hpair with ⟨hp, hc⟩ | ⟨hc, hp⟩
      · exact ⟨t, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hp⟩),
          by rw [if_pos hp, hc]⟩
      · have hnp : par t ≠ u := by rw [hp]; exact hw.ne.symm
        exact ⟨t, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hc⟩),
          by rw [if_neg hnp, hp]⟩
  have hpar_r : (Finset.univ.filter (fun t : T => par t = r)).card = G.degree r := by
    have hc0 : (Finset.univ.filter (fun t : T => ch t = r)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; exact hch_ne_r t
    have := hinc_card r
    omega
  have hpar_ne : ∀ u : B, u ≠ r → (Finset.univ.filter (fun t : T => par t = u)).card + 1 = G.degree u := by
    intro u hur
    obtain ⟨tu, htu⟩ := hch_surj u hur
    have hc1 : (Finset.univ.filter (fun t : T => ch t = u)) = {tu} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hch_inj (h.trans htu.symm), fun h => h ▸ htu⟩
    have := hinc_card u
    rw [hc1, Finset.card_singleton] at this
    exact this
  -- Count `|{t : T | par t ∈ S}| = ∑ u ∈ S, |{t | par t = u}| ≥ S.card + 1`.
  have hsum_par : (Finset.univ.filter (fun t : T => par t ∈ S)).card =
      ∑ u ∈ S, (Finset.univ.filter (fun t : T => par t = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hge_S : S.card + 1 ≤ (Finset.univ.filter (fun t : T => par t ∈ S)).card := by
    rw [hsum_par]
    rcases hr with ⟨rfl, hdegv⟩ | ⟨hnev, _, hdegr⟩
    · change 2 ≤ G.degree r at hdegv
      have hsplit := Finset.add_sum_erase S (fun u => (Finset.univ.filter (fun t : T => par t = u)).card) hrS
      have hrest : (S.erase r).card ≤ ∑ u ∈ S.erase r, (Finset.univ.filter (fun t : T => par t = u)).card := by
        calc (S.erase r).card = ∑ _u ∈ S.erase r, 1 := by simp
          _ ≤ ∑ u ∈ S.erase r, (Finset.univ.filter (fun t : T => par t = u)).card := by
            apply Finset.sum_le_sum
            intro u hu
            have hur := (Finset.mem_erase.mp hu).1
            have huS := (Finset.mem_erase.mp hu).2
            have hd : 2 ≤ G.degree u := hno_leaf u huS hur
            have hp := hpar_ne u hur
            omega
      rw [Finset.card_erase_of_mem hrS] at hrest
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨r, hrS⟩
      omega
    · change 3 ≤ G.degree r at hdegr
      have hvSe : v ∈ S.erase r := Finset.mem_erase.mpr ⟨hnev.symm, hvS⟩
      have hs1 := Finset.add_sum_erase S (fun u => (Finset.univ.filter (fun t : T => par t = u)).card) hrS
      have hs2 := Finset.add_sum_erase (S.erase r) (fun u => (Finset.univ.filter (fun t : T => par t = u)).card) hvSe
      have hrest : ((S.erase r).erase v).card ≤
          ∑ u ∈ (S.erase r).erase v, (Finset.univ.filter (fun t : T => par t = u)).card := by
        calc ((S.erase r).erase v).card = ∑ _u ∈ (S.erase r).erase v, 1 := by simp
          _ ≤ ∑ u ∈ (S.erase r).erase v, (Finset.univ.filter (fun t : T => par t = u)).card := by
            apply Finset.sum_le_sum
            intro u hu
            have huv := (Finset.mem_erase.mp hu).1
            have hur := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have huS := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
            have hd : 2 ≤ G.degree u := hno_leaf u huS huv
            have hp := hpar_ne u hur
            omega
      rw [Finset.card_erase_of_mem hvSe, Finset.card_erase_of_mem hrS] at hrest
      have h2le : 2 ≤ S.card := by
        have hsub : ({r, v} : Finset B) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc 2 = ({r, v} : Finset B).card := (Finset.card_pair hnev).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (fun t : T => par t ∈ S) ⊆
      Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    have := hno t (Finset.mem_filter.mp ht).2
    omega
  have hle := (Finset.card_le_card hsub).trans (hHP S)
  omega

/-- Excess `0` yields the exact degree conditions of `R1.H1.R3.H2`. -/
private lemma degree_bounds_of_excess_zero {G : SimpleGraph B} [DecidableRel G.Adj] (v : B)
    (h0 : (∑ x : B, (G.degree x - if x = v then 1 else 2)) = 0) :
    (∀ x a b c : B, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) ∧
    (∀ a b : B, G.Adj v a → G.Adj v b → a = b) := by
  have hall : ∀ x : B, G.degree x ≤ if x = v then 1 else 2 := by
    intro x
    have hx0 : G.degree x - (if x = v then 1 else 2) = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x)
    omega
  constructor
  · intro x a b c ha hb hc
    by_contra hne
    push Not at hne
    have hsub : ({a, b, c} : Finset B) ⊆ G.neighborFinset x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c} : Finset B).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]), Finset.card_pair hne.2.2]
    have hle := (Finset.card_le_card hsub).trans (le_of_eq (SimpleGraph.card_neighborFinset_eq_degree G x))
    have hx := hall x
    split_ifs at hx <;> omega
  · intro a b ha hb
    by_contra hne
    have hsub : ({a, b} : Finset B) ⊆ G.neighborFinset v := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl <;> assumption
    have hle := (Finset.card_le_card hsub).trans (le_of_eq (SimpleGraph.card_neighborFinset_eq_degree G v))
    rw [Finset.card_pair hne] at hle
    have hv := hall v
    simp at hv
    omega

end

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3.H2 := by
  intro h1 h2 T B _ _ _ _ A hHP v
  classical
  -- Step 1: Under `HP`, `Fintype.card T + 1 ≤ Fintype.card B`.
  have hTle : Fintype.card T + 1 ≤ Fintype.card B := by
    have hS := hHP (Finset.univ.erase v)
    have hall : Finset.univ.filter (fun t : T => ((A t) \ (Finset.univ.erase v)).card ≤ 1) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hsub : (A t) \ (Finset.univ.erase v) ⊆ {v} := by
        intro x hx
        have hnot := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hnot
        exact Finset.mem_singleton.mpr hnot
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [hall, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hS
    have hpos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  -- Step 2: Pad `T` to `T' = T ⊕ Fin k` with `|T'| + 1 = |B|`, preserving `HP`.
  let k : ℕ := Fintype.card B - 1 - Fintype.card T
  let T' : Type := T ⊕ Fin k
  let A' : T' → Finset B := fun t' => Sum.elim A (fun _ => Finset.univ) t'
  have hcard' : Fintype.card T' + 1 = Fintype.card B := by
    simp only [T', Fintype.card_sum, Fintype.card_fin, k]
    omega
  have hHP' : ∀ S : Finset B, (Finset.univ.filter (fun t' : T' => ((A' t') \ S).card ≤ 1)).card ≤ S.card := by
    intro S
    by_cases hbig : Fintype.card B ≤ S.card + 1
    · calc (Finset.univ.filter (fun t' : T' => ((A' t') \ S).card ≤ 1)).card
          ≤ (Finset.univ : Finset T').card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card T' := Finset.card_univ
        _ ≤ S.card := by omega
    · have hmap : (Finset.univ.filter (fun t' : T' => ((A' t') \ S).card ≤ 1)).card =
          (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card := by
        apply Finset.card_bij (fun t' ht' =>
          match t' with
          | Sum.inl t => t
          | Sum.inr i =>
            False.elim (by
              have hle := (Finset.mem_filter.mp ht').2
              simp only [A', Sum.elim_inr, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
              omega))
        · intro t' ht'
          cases t' with
          | inl t => exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht').2⟩
          | inr i =>
            have hle := (Finset.mem_filter.mp ht').2
            simp only [A', Sum.elim_inr, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
            omega
        · intro t1 ht1 t2 ht2 heq
          cases t1 with
          | inl a =>
            cases t2 with
            | inl b => exact congrArg Sum.inl heq
            | inr i =>
              have hle := (Finset.mem_filter.mp ht2).2
              simp only [A', Sum.elim_inr, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
              omega
          | inr i =>
            have hle := (Finset.mem_filter.mp ht1).2
            simp only [A', Sum.elim_inr, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
            omega
        · intro t ht
          exact ⟨Sum.inl t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
      rw [hmap]
      exact hHP S
  -- Step 3: Obtain an initial rainbow spanning tree `e₀` via Rado's theorem under `HP'`.
  have hge2' : ∀ t' : T', 2 ≤ (A' t').card := by
    intro t'
    by_contra hlt
    have h0 := hHP' ∅
    have hmem : t' ∈ Finset.univ.filter (fun s : T' => ((A' s) \ ∅).card ≤ 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t', ?_⟩
      simp only [Finset.sdiff_empty]; omega
    have hpos : 1 ≤ (Finset.univ.filter (fun s : T' => ((A' s) \ ∅).card ≤ 1)).card :=
      Finset.one_le_card.mpr ⟨t', hmem⟩
    have h0card : (Finset.univ.filter (fun s : T' => ((A' s) \ ∅).card ≤ 1)).card ≤ 0 := by
      simpa using h0
    omega
  obtain ⟨e0, he0_valid, he0_inj, he0_acyc⟩ :=
    rado_rainbow_forest (∑ t' : T', (A' t').card) A' rfl hge2' (hp_implies_rado A' hHP')
  -- Step 4: Strong induction on degree excess `Φ_v(e)` using `H1`, `H2`, and backward-closure obstruction.
  have hex_zero : ∀ (m : ℕ) (e : T' → B × B),
      (∀ t', (e t').1 ∈ A' t' ∧ (e t').2 ∈ A' t' ∧ (e t').1 ≠ (e t').2) →
      Function.Injective (fun t' => s((e t').1, (e t').2)) →
      (SimpleGraph.fromRel (fun x y : B => ∃ t' : T', e t' = (x, y))).IsAcyclic →
      (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t' : T', e t' = (x, y))).degree x -
        if x = v then 1 else 2)) = m →
      ∃ e' : T' → B × B,
        (∀ t', (e' t').1 ∈ A' t' ∧ (e' t').2 ∈ A' t' ∧ (e' t').1 ≠ (e' t').2) ∧
        Function.Injective (fun t' => s((e' t').1, (e' t').2)) ∧
        (SimpleGraph.fromRel (fun x y : B => ∃ t' : T', e' t' = (x, y))).IsAcyclic ∧
        (∑ x : B, ((SimpleGraph.fromRel (fun x y : B => ∃ t' : T', e' t' = (x, y))).degree x -
          if x = v then 1 else 2)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro e hev hei hea hm
      by_cases hm0 : m = 0
      · exact ⟨e, hev, hei, hea, hm0 ▸ hm⟩
      · by_cases hm1 : m = 1
        · exact h1 T' B A' v hcard' hHP'
            (fun e1 h1v h1i h1a r hr S hrS hvS hnl =>
              backward_closure_obstruction A' v hcard' hHP' e1 h1v h1i h1a r hr S hrS hvS hnl)
            e hev hei hea (hm1 ▸ hm)
        · obtain ⟨e1, h1v, h1i, h1a, h1lt⟩ := h2 T' B A' v hcard' hHP' e hev hei hea (by omega)
          exact ihm _ (hm ▸ h1lt) e1 h1v h1i h1a rfl
  obtain ⟨e', he'v, he'i, he'a, he'0⟩ := hex_zero _ e0 he0_valid he0_inj he0_acyc rfl
  -- Step 5: Restrict `e'` from `T' = T ⊕ Fin k` back to `T`.
  let e : T → B × B := fun t => e' (Sum.inl t)
  have hleG : SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y)) ≤
      SimpleGraph.fromRel (fun x y : B => ∃ t' : T', e' t' = (x, y)) := by
    intro x y hxy
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hxy with ⟨hne, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨Sum.inl t, ht⟩⟩
    · exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inr ⟨Sum.inl t, ht⟩⟩
  have hdeg := degree_bounds_of_excess_zero v he'0
  refine ⟨e, fun t => he'v (Sum.inl t), fun t1 t2 h => Sum.inl_injective (he'i h),
    acyclic_mono hleG he'a,
    fun x a b c ha hb hc => hdeg.1 x a b c (hleG ha) (hleG hb) (hleG hc),
    fun a b ha hb => hdeg.2 a b (hleG ha) (hleG hb)⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R2
