import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R1.H1.R1.H1.R1: cutting the tree along an in-closed set, for nearly reducible tournaments.
Credit: @Stefano299. `embeds_induced_forest_of_ih` comes from R4.

R4.H2.R1.H2.R1.H1.R1.H1 is the open core of Sumner's conjecture with the induction hypothesis,
for tournaments with an out-degree above `n + 1` and trees with at least 7 leaves, where the
leaf matching of R4.H2.R1.H2.R1 and the class-aware embedding of R4.H2.R1.H2.R1.H1.R1 do not apply.

**Theorem (proved here, `cut_embed`).** Let `P` be a nonempty proper set of tree vertices closed
under in-neighbours (no arc enters `P` from outside) and `Q` its complement. Let `X`, `Y` be sets of
tournament vertices such that every vertex of `X` beats every vertex of `Y`. Write `P₀` (resp. `Q₀`)
for the vertices of `P` (resp. `Q`) with a tree neighbour in `P` (resp. `Q`). If `|X| ≥ |P|`,
`|X| + 2 ≥ 2|P₀|`, `|Y| ≥ |Q|` and `|Y| + 2 ≥ 2|Q₀|`, then the tree embeds.
Proof (`part_embed`): embed the forest on `P₀` in `X` by the induction hypothesis
(`embeds_induced_forest_of_ih`) and the isolated vertices of `P` injectively in the rest of `X`;
the same for `Q` in `Y`. Arcs inside `P` or inside `Q` are respected, and every other arc goes from
`P` to `Q`, hence from `X` to `Y`.
For a reducible tournament (`X` beats `Y` and they cover everything) this is the classical
induction. The gain is that a vertex isolated on its side (typically a leaf whose parent is on the
other side) costs one vertex instead of two, which leaves room to delete the endpoints of the few
backward arcs of a nearly reducible tournament.

**Coverage (brute force over score sets, not part of the proof).** If the `j` lowest scores sum to
`j(j - 1)/2 + β`, the `j` weakest vertices send exactly `β` arcs back to the others; deleting `a`
heads and then the remaining tails of those arcs gives `X`, `Y` with `|X| ≥ 2n - 2 - j - a` and
`|Y| ≥ j - β + a`. At `n = 13` the class-aware embedding leaves 600 bimodal cases with at least 7 leaves (out-degrees 6 and 17 only); the cut covers all of them. What remains at `n = 13` (with every formalised tool) is 33 cases with exactly 7 leaves and out-degrees in `[10, 15]`; nothing is left with at least 8 leaves at `n ≤ 13`.

**H1**: the same with this cut not applicable and exactly 7 leaves (so `n ≤ 17`). **H2**: the same with at least 8 leaves.
The class-aware exclusion is dropped from H1 and H2 to stay within the size limit; it can be
recovered by case analysis with `cad_embed` and `cad_embed_dual` from R4.H2.R1.H2.R1.H1.R1.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

def H1 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
  (∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = m → IsOrientedTree D →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = n → IsOrientedTree D →
  ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) →
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → L.card = 7 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (¬ ∃ P : Finset W, ∃ X Y : Finset V, P.Nonempty ∧ Pᶜ.Nonempty ∧ (∀ a b, D.Adj a b → b ∈ P → a ∈ P) ∧
  (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∧ P.card ≤ X.card ∧ Pᶜ.card ≤ Y.card ∧
  2 * #{v ∈ P | ∃ u ∈ P, D.Adj u v ∨ D.Adj v u} ≤ X.card + 2 ∧
  2 * #{v ∈ Pᶜ | ∃ u ∈ Pᶜ, D.Adj u v ∨ D.Adj v u} ≤ Y.card + 2) →
  (∃ x : V, n + 1 < #{u | G.Adj x u}) →
  Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
  (∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = m → IsOrientedTree D →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = n → IsOrientedTree D →
  ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) →
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → 8 ≤ L.card →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (¬ ∃ P : Finset W, ∃ X Y : Finset V, P.Nonempty ∧ Pᶜ.Nonempty ∧ (∀ a b, D.Adj a b → b ∈ P → a ∈ P) ∧
  (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∧ P.card ≤ X.card ∧ Pᶜ.card ≤ Y.card ∧
  2 * #{v ∈ P | ∃ u ∈ P, D.Adj u v ∨ D.Adj v u} ≤ X.card + 2 ∧
  2 * #{v ∈ Pᶜ | ∃ u ∈ Pᶜ, D.Adj u v ∨ D.Adj v u} ≤ Y.card + 2) →
  (∃ x : V, n + 1 < #{u | G.Adj x u}) →
  Embeds D G

/-- The part of the tree on `A` embeds in `U` (injectively, inside `U`) when `U` has room for the
vertices of `A` and twice the non-isolated ones, minus 2. -/
lemma part_embed {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hD : IsOrientedTree D) {A : Finset W} (hA_lt : A.card < n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsTournament)
    {U : Finset V} (h1 : A.card ≤ U.card)
    (h2 : 2 * #{v ∈ A | ∃ u ∈ A, D.Adj u v ∨ D.Adj v u} ≤ U.card + 2) :
    ∃ g : A → U, Function.Injective g ∧ ∀ a b : A, D.Adj a.1 b.1 → G.Adj (g a).1 (g b).1 := by
  classical
  obtain ⟨A0, hA0⟩ : ∃ A0 : Finset W, A0 = A.filter (fun v => ∃ u ∈ A, D.Adj u v ∨ D.Adj v u) :=
    ⟨_, rfl⟩
  rw [← hA0] at h2
  have hA0A : A0 ⊆ A := by rw [hA0]; exact filter_subset _ _
  have hle : A0.card ≤ A.card := card_le_card hA0A
  obtain ⟨f0, hf0inj, hf0adj⟩ : ∃ f0 : A0 → U, Function.Injective f0 ∧
      ∀ a b : A0, D.Adj a.1 b.1 → G.Adj (f0 a).1 (f0 b).1 := by
    by_cases hA0e : A0.card = 0
    · have : IsEmpty A0 := by rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hA0e
      exact ⟨isEmptyElim, fun a => isEmptyElim a, fun a => isEmptyElim a⟩
    · obtain ⟨e, he⟩ := embeds_induced_forest_of_ih ih hD (A := A0) (by omega) (by omega) hG
        (U := U) (by omega) (by omega)
      exact ⟨fun a => e a, he, fun a b h => e.map_adj' h⟩
  obtain ⟨Im, hIm⟩ : ∃ Im : Finset V, Im = (univ : Finset A0).image (fun a => (f0 a).1) := ⟨_, rfl⟩
  have hImc : Im.card = A0.card := by
    rw [hIm, card_image_of_injective _ (fun a b h => hf0inj (Subtype.ext h)), card_univ,
      Fintype.card_coe]
  have hImU : Im ⊆ U := by
    intro y hy; rw [hIm, mem_image] at hy; obtain ⟨a, _, rfl⟩ := hy; exact (f0 a).2
  have hfIm : ∀ a : A0, (f0 a).1 ∈ Im := fun a => by rw [hIm]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hR : (U \ Im).card = U.card - A0.card := by rw [card_sdiff_of_subset hImU, hImc]
  have hA1 : (A \ A0).card = A.card - A0.card := card_sdiff_of_subset hA0A
  obtain ⟨e1⟩ : Nonempty (↥(A \ A0) ↪ ↥(U \ Im)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
  let g : A → U := fun a => if h : a.1 ∈ A0 then f0 ⟨a.1, h⟩ else
    ⟨(e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, h⟩⟩).1, (mem_sdiff.mp (e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, h⟩⟩).2).1⟩
  have hnotIm : ∀ a : A, ∀ h : a.1 ∉ A0, (e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, h⟩⟩).1 ∉ Im :=
    fun a h => (mem_sdiff.mp (e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, h⟩⟩).2).2
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 ∈ A0 <;> by_cases hb : b.1 ∈ A0
    · have h' : f0 ⟨a.1, ha⟩ = f0 ⟨b.1, hb⟩ := by simpa [g, ha, hb] using hab
      exact Subtype.ext (Subtype.mk.inj (hf0inj h'))
    · have h' : (f0 ⟨a.1, ha⟩).1 = (e1 ⟨b.1, mem_sdiff.mpr ⟨b.2, hb⟩⟩).1 := by
        simpa [g, ha, hb] using congrArg Subtype.val hab
      exact absurd (h' ▸ hfIm ⟨a.1, ha⟩) (hnotIm b hb)
    · have h' : (e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).1 = (f0 ⟨b.1, hb⟩).1 := by
        simpa [g, ha, hb] using congrArg Subtype.val hab
      exact absurd (h' ▸ hfIm ⟨b.1, hb⟩) (hnotIm a ha)
    · have h' : e1 ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩ = e1 ⟨b.1, mem_sdiff.mpr ⟨b.2, hb⟩⟩ :=
        Subtype.ext (by simpa [g, ha, hb] using congrArg Subtype.val hab)
      exact Subtype.ext (Subtype.mk.inj (e1.injective h'))
  · intro a b hab
    have ha : a.1 ∈ A0 := by rw [hA0, mem_filter]; exact ⟨a.2, b.1, b.2, Or.inr hab⟩
    have hb : b.1 ∈ A0 := by rw [hA0, mem_filter]; exact ⟨b.2, a.1, a.2, Or.inl hab⟩
    simpa [g, ha, hb] using hf0adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab

/-- **Cut embedding.** If `P` is closed under in-neighbours (no arc enters `P` from outside), every
vertex of `X` beats every vertex of `Y`, and `X`, `Y` have room for `P`, `Pᶜ` as in `part_embed`,
then the tree embeds. -/
theorem cut_embed {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) (P : Finset W) (X Y : Finset V) (hP1 : P.Nonempty) (hP2 : Pᶜ.Nonempty)
    (hP : ∀ a b, D.Adj a b → b ∈ P → a ∈ P) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hX1 : P.card ≤ X.card) (hY1 : Pᶜ.card ≤ Y.card)
    (hX2 : 2 * #{v ∈ P | ∃ u ∈ P, D.Adj u v ∨ D.Adj v u} ≤ X.card + 2)
    (hY2 : 2 * #{v ∈ Pᶜ | ∃ u ∈ Pᶜ, D.Adj u v ∨ D.Adj v u} ≤ Y.card + 2) : Embeds D G := by
  classical
  have hc := card_compl P
  have hcu := card_le_univ P
  rw [hW] at hc hcu
  have h1 := hP1.card_pos
  have h2 := hP2.card_pos
  obtain ⟨gP, hgPi, hgPa⟩ := part_embed ih hD (A := P) (by omega) hG (U := X) hX1 hX2
  obtain ⟨gQ, hgQi, hgQa⟩ := part_embed ih hD (A := Pᶜ) (by omega) hG (U := Y) hY1 hY2
  let f : W → V := fun w => if h : w ∈ P then (gP ⟨w, h⟩).1 else (gQ ⟨w, mem_compl.mpr h⟩).1
  have hfP : ∀ w (h : w ∈ P), f w = (gP ⟨w, h⟩).1 := fun w h => by simp [f, h]
  have hfQ : ∀ w (h : w ∉ P), f w = (gQ ⟨w, mem_compl.mpr h⟩).1 := fun w h => by simp [f, h]
  have hXY' : ∀ w w', w ∈ P → w' ∉ P → G.Adj (f w) (f w') := fun w w' h h' => by
    rw [hfP w h, hfQ w' h']; exact hXY _ (gP _).2 _ (gQ _).2
  refine ⟨⟨f, fun {a b} hab => ?_⟩, ?_⟩
  · by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
    · rw [hfP a ha, hfP b hb]; exact hgPa ⟨a, ha⟩ ⟨b, hb⟩ hab
    · exact hXY' a b ha hb
    · exact absurd (hP a b hab hb) ha
    · rw [hfQ a ha, hfQ b hb]; exact hgQa ⟨a, mem_compl.mpr ha⟩ ⟨b, mem_compl.mpr hb⟩ hab
  · intro a b hab
    change f a = f b at hab
    by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
    · rw [hfP a ha, hfP b hb] at hab
      exact congrArg Subtype.val (hgPi (Subtype.ext hab))
    · have := hXY' a b ha hb; rw [hab] at this; exact absurd this (hG.1 _)
    · have := hXY' b a hb ha; rw [hab] at this; exact absurd this (hG.1 _)
    · rw [hfQ a ha, hfQ b hb] at hab
      exact congrArg Subtype.val (hgQi (Subtype.ext hab))

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD L hL hk hk3 hint hkk V _ _ G _ hV hG h2S hlh _ hhi
  classical
  by_cases hc : ∃ P : Finset W, ∃ X Y : Finset V, P.Nonempty ∧ Pᶜ.Nonempty ∧
      (∀ a b, D.Adj a b → b ∈ P → a ∈ P) ∧
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∧ P.card ≤ X.card ∧ Pᶜ.card ≤ Y.card ∧
      2 * #{v ∈ P | ∃ u ∈ P, D.Adj u v ∨ D.Adj v u} ≤ X.card + 2 ∧
      2 * #{v ∈ Pᶜ | ∃ u ∈ Pᶜ, D.Adj u v ∨ D.Adj v u} ≤ Y.card + 2
  · obtain ⟨P, X, Y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    exact cut_embed ih D hW hD G hG P X Y h1 h2 h3 h4 h5 h6 h7 h8
  · by_cases h0 : L.card = 7
    · exact hH1 n hn ih D hW hD L hL hk hk3 hint h0 G hV hG h2S hlh hc hhi
    · exact hH2 n hn ih D hW hD L hL hk hk3 hint (by omega) G hV hG h2S hlh hc hhi

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1_H1_R1
