import FormalConjectures.Wikipedia.GracefulLabeling

/-!
# A reduction of the Graceful Tree Conjecture by tree class

Credit: @mht77

Rosa (1967) proved that every caterpillar is graceful. A tree is a caterpillar exactly
when no vertex has three distinct neighbours that each have a further neighbour, that is,
when it contains no spider with three legs of length two; equivalently, deleting its leaves
leaves a path. The first step is this known class. The second step is the open remainder,
posed as an inductive step: a tree containing such a spider is graceful once every tree
with fewer vertices is. The main theorem runs a strong induction on the number of
vertices and moves the result to every universe.

The universe transfer `graceful_of_small_bounded` is reused verbatim from reduction R1
of this problem by @ysanatomic.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3

open SimpleGraph

/-- Rosa (1967): caterpillars are graceful. Here a caterpillar is a tree in which no
vertex has three distinct neighbours that each have a neighbour other than it. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- The open remainder as an inductive step: a tree with a vertex having three distinct
neighbours that each have a further neighbour is graceful, provided every tree with
fewer vertices is graceful. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- Strong induction on the number of vertices, splitting on whether the spider occurs. -/
lemma graceful_of_card (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W = n →
      ∃ f : W → ℕ, Function.Injective f ∧ (∀ v, f v ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ S _ hS hn
    by_cases hc : ∀ v a b c a' b' c' : W, S.Adj v a → S.Adj v b → S.Adj v c →
        S.Adj a a' → S.Adj b b' → S.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
        a = b ∨ a = c ∨ b = c
    · exact h₁ S hS hc
    · have hsp : ∃ v a b c a' b' c' : W, S.Adj v a ∧ S.Adj v b ∧ S.Adj v c ∧
          S.Adj a a' ∧ S.Adj b b' ∧ S.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
          a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        by_contra hne
        apply hc
        intro v a b c a' b' c' h1 h2 h3 h4 h5 h6 h7 h8 h9
        by_contra hor
        exact hne ⟨v, a, b, c, a', b', c', h1, h2, h3, h4, h5, h6, h7, h8, h9,
          fun e => hor (Or.inl e), fun e => hor (Or.inr (Or.inl e)),
          fun e => hor (Or.inr (Or.inr e))⟩
      exact h₂ S hS hsp fun S' _ hS' hlt => ih _ (hn ▸ hlt) S' hS' rfl

/-- A result for all finite graphs on small types applies in every universe. -/
lemma graceful_of_small_bounded
    (hsmall : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (S : SimpleGraph W) [DecidableRel S.Adj], S.IsTree →
      let m := S.edgeFinset.card
      ∃ f : W → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, S.Adj x y ∧ Nat.dist (f x) (f y) = d)
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) :
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m := by
  intro m
  classical
  let e := Fintype.equivFin V
  let S := T.comap e.symm
  let i : S ≃g T := SimpleGraph.Iso.comap e.symm T
  have hS := i.isTree_iff.mpr hT
  have hcard : S.edgeFinset.card = m := i.card_edgeFinset_eq
  obtain ⟨f, hf, hb, hd⟩ := hsmall S hS
  refine ⟨f ∘ i.symm, hf.comp i.symm.injective, fun v => (hb _).trans_eq hcard,
    Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro d hm
    obtain ⟨x, y, hxy, heq⟩ := hd d (by simpa [hcard] using hm)
    refine Finset.mem_image.mpr ⟨s(i x, i y), mem_edgeFinset.mpr (i.map_rel_iff.mpr hxy), ?_⟩
    change ((f (i.symm (i x)) : ℤ) - f (i.symm (i y))).natAbs = d
    simp only [RelIso.symm_apply_apply]
    dsimp [Nat.dist] at heq
    omega
  · simpa [m] using Finset.card_image_le (s := T.edgeFinset) (f := _)

theorem main : H1 → H2 → type_of% @GracefulLabeling.graceful_tree_conjecture := by
  intro h₁ h₂ V _ _ T _ hT
  apply graceful_of_small_bounded _ T hT
  intro W _ _ S _ hS
  exact graceful_of_card h₁ h₂ _ S hS rfl

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3
