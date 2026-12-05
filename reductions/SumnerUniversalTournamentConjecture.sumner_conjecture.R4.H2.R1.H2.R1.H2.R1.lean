import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R1.H2.R1: class-aware
induction with a domination count, for unbalanced tournaments. Credit: @Stefano299.
`leaf_nbr_not_leaf` and the small tournament lemmas are copied from R4.H2.R1.H2.R1 (and the merged
proof of R1.H2); `embeds_induced_forest_of_ih` and `embeds_rev` come from R4.

R4.H2.R1.H2.R1.H2 is the open core of Sumner's conjecture with the induction hypothesis, for
tournaments where every out-degree is at most `n + 1` and one is below `n - 4`, where neither the vertex split nor the leaf matching of
R4.H2.R1.H2.R1 applies.

**Theorem (proved here, `cad_embed`, dual `cad_embed_dual`).** Let the tree have `k` leaves (`k⁺`
out-leaves, `k⁻` in-leaves, at most `j⁺` out-leaves and `j⁻` in-leaves per vertex), and let `U` be
the set of tournament vertices with in-degree at least `n - 1 - a`. Suppose `|U| ≥ 2(n - k) - 2`,
every out-degree is at least `n - 1 - b`, and for every `F < k - μ`
`min(k⁺, j⁺(2(F + b - k) + 1)) + min(k⁻, j⁻(2(F + a - k) + 1)) ≤ F` (a term is `0` when
`F + b < k`, resp. `F + a < k`), where `μ = 1` is allowed when some vertex has both an out-leaf
and an in-leaf. Then the tree embeds.
Proof: delete the leaves and embed the rest inside `U` by the induction hypothesis. If Hall's
condition fails for a set `S` of leaves with `F < |S|` free neighbours, then no parent has both an
out-leaf and an in-leaf in `S` (it would see every free vertex), so `|S| ≤ k - μ`. Each image of a
parent of an out-leaf of `S` has at most `F + b - k` in-neighbours among the images, so at most
`2(F + b - k) + 1` such parents exist (`dom_count`); likewise for in-leaves with `a`. Counting the
leaves of `S` contradicts the displayed inequality. With `a = 0` and `b = k⁻` this contains the
plain class-aware embedding (all free in-neighbours suffice).

**Coverage (brute force over score sets, not part of the proof).** With the vertex split and the
leaf matching of R4.H2.R1.H2.R1 this covers every unbalanced core orientation at `n ≤ 12`. At
`n = 13`, of 14886 unbalanced cases left by the vertex split, all but 1862 are covered; 1590 of
those have out-degrees in {6, 17} only (bimodal tournaments).

**H1**: the same with this embedding not applicable (in either orientation) and at least 7
leaves. **H2**: the same with at most 6 leaves (so `n ≤ 14`).
The vertex-split exclusion is dropped from H1 and H2 to stay within the size limit; it can be
recovered by case analysis with `embeds_of_split` from R4.H2.R1. The near-regular hypothesis is
implied by the degree condition and is dropped; the heart-4 condition stays dropped.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1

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
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → 7 ≤ L.card →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (¬ ∃ a b jp jm μ : ℕ, μ ≤ 1 ∧ (μ = 1 → ∃ w, ∃ l ∈ L, ∃ l' ∈ L, D.Adj w l ∧ D.Adj l' w) ∧
  (∀ w, #{l ∈ L | D.Adj w l} ≤ jp ∧ #{l ∈ L | D.Adj l w} ≤ jm) ∧
  ((2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + b) ∧
  ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + b + 1 - L.card) - 1)) +
  min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + a + 1 - L.card) - 1)) ≤ F) ∨
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj u x} + 1 + b) ∧
  ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + a + 1 - L.card) - 1)) +
  min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + b + 1 - L.card) - 1)) ≤ F))) →
  (∀ x : V, #{u | G.Adj x u} ≤ n + 1) → (∃ x : V, #{u | G.Adj x u} + 4 < n) →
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
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → L.card ≤ 6 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (¬ ∃ a b jp jm μ : ℕ, μ ≤ 1 ∧ (μ = 1 → ∃ w, ∃ l ∈ L, ∃ l' ∈ L, D.Adj w l ∧ D.Adj l' w) ∧
  (∀ w, #{l ∈ L | D.Adj w l} ≤ jp ∧ #{l ∈ L | D.Adj l w} ≤ jm) ∧
  ((2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + b) ∧
  ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + b + 1 - L.card) - 1)) +
  min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + a + 1 - L.card) - 1)) ≤ F) ∨
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj u x} + 1 + b) ∧
  ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + a + 1 - L.card) - 1)) +
  min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + b + 1 - L.card) - 1)) ≤ F))) →
  (∀ x : V, #{u | G.Adj x u} ≤ n + 1) → (∃ x : V, #{u | G.Adj x u} + 4 < n) →
  Embeds D G

lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma leaf_nbr_not_leaf {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : IsOrientedTree D) (hn : 3 ≤ Fintype.card W) (l p : W)
    (hl : #{z | D.Adj l z ∨ D.Adj z l} = 1) (hlp : D.Adj l p ∨ D.Adj p l) :
    #{z | D.Adj p z ∨ D.Adj z p} ≠ 1 := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  intro hp
  have hTadj : ∀ u v, T.Adj u v → (D.Adj u v ∨ D.Adj v u) := by
    intro u v h
    by_cases h' : D.Adj u v
    · exact Or.inl h'
    · exact Or.inr (not_not.mp ((hO.2 u v h).not.mp h'))
  have huniq : ∀ a b, #{z | D.Adj a z ∨ D.Adj z a} = 1 → (D.Adj a b ∨ D.Adj b a) →
      ∀ z, (D.Adj a z ∨ D.Adj z a) → z = b := by
    intro a b ha hab z hz
    obtain ⟨c, hc⟩ := card_eq_one.mp ha
    have h1 : z ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    have h2 : b ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hab⟩
    rw [mem_singleton] at h1 h2; rw [h1, h2]
  have hclosed : ∀ u v (w : T.Walk u v), (u = l ∨ u = p) → (v = l ∨ v = p) := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro hu; apply ih
      rcases hu with rfl | rfl
      · exact Or.inr (huniq a p hl hlp b (hTadj _ _ h))
      · exact Or.inl (huniq a l hp hlp.symm b (hTadj _ _ h))
  have hne : ((univ : Finset W) \ {l, p}).Nonempty := by
    rw [← card_pos]
    have := card_le_two (a := l) (b := p)
    have h3 := le_card_sdiff ({l, p} : Finset W) (univ : Finset W)
    rw [card_univ] at h3
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hT.connected.preconnected l w
  have := hclosed l w wk (Or.inl rfl)
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and] at hw
  exact hw this


lemma dom_count {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (X : Finset V) (r : ℕ)
    (h : (∀ y ∈ X, #{u ∈ X | G.Adj u y} ≤ r) ∨ (∀ y ∈ X, #{u ∈ X | G.Adj y u} ≤ r)) :
    X.card ≤ 2 * r + 1 := by
  classical
  have htot : ∀ y ∈ X, #{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u} = X.card - 1 := by
    intro y hy
    have hdisj : Disjoint (X.filter (fun u => G.Adj u y)) (X.filter (fun u => G.Adj y u)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact not_adj_rev_tourn hG (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : X.filter (fun u => G.Adj u y) ∪ X.filter (fun u => G.Adj y u) = X.erase y := by
      ext u; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨ne_of_adj_tourn hG h, hu⟩
        · exact ⟨(ne_of_adj_tourn hG h).symm, hu⟩
      · rintro ⟨hne, hu⟩
        rcases adj_or_rev_tourn hG hne with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem hy]
  have hsum : ∑ y ∈ X, #{u ∈ X | G.Adj u y} = ∑ y ∈ X, #{u ∈ X | G.Adj y u} := by
    simp only [card_filter]; exact Finset.sum_comm
  have hS : ∑ y ∈ X, (#{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u}) = X.card * (X.card - 1) := by
    rw [sum_congr rfl htot, sum_const, smul_eq_mul]
  rw [sum_add_distrib] at hS
  have hle : ∑ y ∈ X, #{u ∈ X | G.Adj u y} ≤ X.card * r := by
    rcases h with h | h
    · calc _ ≤ ∑ _y ∈ X, r := sum_le_sum h
        _ = X.card * r := by rw [sum_const, smul_eq_mul]
    · rw [hsum]
      calc _ ≤ ∑ _y ∈ X, r := sum_le_sum h
        _ = X.card * r := by rw [sum_const, smul_eq_mul]
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : 0 < X.card := card_pos.mpr hne
  have h2 : X.card * (X.card - 1) ≤ X.card * (2 * r) := by
    rw [← hsum] at hS
    have : X.card * (2 * r) = 2 * (X.card * r) := by ring
    rw [this]; omega
  have := Nat.le_of_mul_le_mul_left h2 hpos
  omega

theorem cad_embed {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1)
    (hk1 : 1 ≤ L.card) (hk2 : L.card + 2 ≤ n)
    (a b jp jm μ : ℕ) (hLo : 2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1 + a} + 2)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 1 + b)
    (hj : ∀ w, #{l ∈ L | D.Adj w l} ≤ jp ∧ #{l ∈ L | D.Adj l w} ≤ jm)
    (hμ1 : μ ≤ 1) (hμ : μ = 1 → ∃ w, ∃ l ∈ L, ∃ l' ∈ L, D.Adj w l ∧ D.Adj l' w)
    (hF : ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + b + 1 - L.card) - 1)) +
      min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + a + 1 - L.card) - 1)) ≤ F) :
    Embeds D G := by
  classical
  have hleaf : ∀ l ∈ L, ∃ p, (D.Adj l p ∨ D.Adj p l) ∧ p ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = p := by
    intro l hl
    have hl' := (hL l).mp hl
    obtain ⟨a, ha⟩ := card_eq_one.mp hl'
    have hamem : a ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := by rw [ha]; exact mem_singleton_self a
    have hadj : D.Adj l a ∨ D.Adj a l := (mem_filter.mp hamem).2
    refine ⟨a, hadj, fun haL => leaf_nbr_not_leaf D hD (by omega) l a hl' hadj ((hL a).mp haL), ?_⟩
    intro z hz
    have : z ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := mem_filter.mpr ⟨mem_univ _, hz⟩
    rw [ha, mem_singleton] at this; exact this
  choose! par hpar using hleaf
  obtain ⟨T, hT, hO⟩ := id hD
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = Lᶜ := ⟨_, rfl⟩
  have hmemA : ∀ w, w ∈ A ↔ w ∉ L := by intro w; rw [hAdef, mem_compl]
  have hAL : A.card + L.card = n := by
    rw [hAdef, card_compl, hW]; have := card_le_univ L; rw [hW] at this; omega
  obtain ⟨Lo, hLodef⟩ : ∃ Lo : Finset V, Lo = ({v | n ≤ #{u | G.Adj u v} + 1 + a} : Finset V) := ⟨_, rfl⟩
  have hmemLo : ∀ v ∈ Lo, n ≤ #{u | G.Adj u v} + 1 + a := by
    intro v hv; rw [hLodef, mem_filter] at hv; exact hv.2
  rw [← hLodef] at hLo
  obtain ⟨f0, hf0⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := Lo) (by omega) (by omega)
  let f : A → V := fun a => (f0 a).1
  have hfinj : Function.Injective f := fun a b h => hf0 (Subtype.ext h)
  have hfLo : ∀ a, f a ∈ Lo := fun a => (f0 a).2
  have fadj : ∀ a b : A, D.Adj a.1 b.1 → G.Adj (f a) (f b) := fun a b h => f0.map_adj' h
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = univ.filter (fun y => ∀ a : A, f a ≠ y) := ⟨_, rfl⟩
  obtain ⟨Im, hImdef⟩ : ∃ Im : Finset V, Im = univ.image (fun a : A => f a) := ⟨_, rfl⟩
  have hImc : Im.card = A.card := by
    rw [hImdef, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
  have hmemIm : ∀ a : A, f a ∈ Im := fun a => by rw [hImdef]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by intro y; rw [hPdef]; simp
  have hcover_out : ∀ a : A, ({y | G.Adj (f a) y} : Finset V) ⊆
      P.filter (fun y => G.Adj (f a) y) ∪ Im.erase (f a) := by
    intro a y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_cases hP : ∀ b : A, f b ≠ y
    · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
    · push Not at hP; obtain ⟨b, hb'⟩ := hP
      refine mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)
      · intro e; rw [e] at hy; exact hG.1 _ hy
      · rw [← hb']; exact hmemIm b
  have hcover_in : ∀ a : A, ({y | G.Adj y (f a)} : Finset V) ⊆
      P.filter (fun y => G.Adj y (f a)) ∪ Im.erase (f a) := by
    intro a y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_cases hP : ∀ b : A, f b ≠ y
    · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
    · push Not at hP; obtain ⟨b, hb'⟩ := hP
      refine mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)
      · intro e; rw [e] at hy; exact hG.1 _ hy
      · rw [← hb']; exact hmemIm b
  have hbound_out : ∀ a : A, #{y | G.Adj (f a) y} ≤ (P.filter (fun y => G.Adj (f a) y)).card + (A.card - 1) := by
    intro a
    have h1 := card_le_card (hcover_out a)
    have h2 := card_union_le (P.filter (fun y => G.Adj (f a) y)) (Im.erase (f a))
    rw [card_erase_of_mem (hmemIm a), hImc] at h2
    omega
  have hbound_in : ∀ a : A, #{y | G.Adj y (f a)} ≤ (P.filter (fun y => G.Adj y (f a))).card + (A.card - 1) := by
    intro a
    have h1 := card_le_card (hcover_in a)
    have h2 := card_union_le (P.filter (fun y => G.Adj y (f a))) (Im.erase (f a))
    rw [card_erase_of_mem (hmemIm a), hImc] at h2
    omega
  have hsplit_out : ∀ a : A, #{y | G.Adj (f a) y} ≤
      (P.filter (fun y => G.Adj (f a) y)).card + (Im.filter (fun y => G.Adj (f a) y)).card := by
    intro a
    have hsub : ({y | G.Adj (f a) y} : Finset V) ⊆
        P.filter (fun y => G.Adj (f a) y) ∪ Im.filter (fun y => G.Adj (f a) y) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases hP : ∀ b : A, f b ≠ y
      · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
      · push Not at hP; obtain ⟨b, hb'⟩ := hP
        exact mem_union_right _ (mem_filter.mpr ⟨hb' ▸ hmemIm b, hy⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsplit_in : ∀ a : A, #{y | G.Adj y (f a)} ≤
      (P.filter (fun y => G.Adj y (f a))).card + (Im.filter (fun y => G.Adj y (f a))).card := by
    intro a
    have hsub : ({y | G.Adj y (f a)} : Finset V) ⊆
        P.filter (fun y => G.Adj y (f a)) ∪ Im.filter (fun y => G.Adj y (f a)) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases hP : ∀ b : A, f b ≠ y
      · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
      · push Not at hP; obtain ⟨b, hb'⟩ := hP
        exact mem_union_right _ (mem_filter.mpr ⟨hb' ▸ hmemIm b, hy⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hImtot : ∀ a : A, (Im.filter (fun y => G.Adj (f a) y)).card +
      (Im.filter (fun y => G.Adj y (f a))).card + 1 = A.card := by
    intro a
    have hdisj : Disjoint (Im.filter (fun y => G.Adj (f a) y)) (Im.filter (fun y => G.Adj y (f a))) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact not_adj_rev_tourn hG (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : Im.filter (fun y => G.Adj (f a) y) ∪ Im.filter (fun y => G.Adj y (f a)) =
        Im.erase (f a) := by
      ext u; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨(ne_of_adj_tourn hG h).symm, hu⟩
        · exact ⟨ne_of_adj_tourn hG h, hu⟩
      · rintro ⟨hne, hu⟩
        rcases adj_or_rev_tourn hG (Ne.symm hne) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem (hmemIm a), hImc]
    omega
  have hsplitk : #{l ∈ L | ∃ z, D.Adj z l} + #{l ∈ L | ∃ z, D.Adj l z} = L.card := by
    have e := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
    have : L.filter (fun l => ¬ ∃ z, D.Adj z l) = L.filter (fun l => ∃ z, D.Adj l z) := by
      apply filter_congr; intro l hl
      constructor
      · intro h
        rcases (hpar l hl).1 with h1 | h1
        · exact ⟨_, h1⟩
        · exact absurd ⟨_, h1⟩ h
      · rintro ⟨z, hz⟩ ⟨z', hz'⟩
        have e1 := (hpar l hl).2.2 z (Or.inl hz)
        have e2 := (hpar l hl).2.2 z' (Or.inr hz')
        rw [e1] at hz; rw [e2] at hz'
        exact hnotboth _ _ hz hz'
    rw [this] at e; exact e
  have hparA : ∀ l : L, par l.1 ∈ A := fun l => (hmemA _).mpr (hpar l.1 l.2).2.1
  let pa : L → A := fun l => ⟨par l.1, hparA l⟩
  let t : L → Finset V := fun l => if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hcardsub : ∀ (s : Finset L) (p : W → Prop) [DecidablePred p], (∀ l ∈ s, p l.1) →
      s.card ≤ (L.filter p).card := by
    intro s p _ hp
    have := card_le_card (show s.map (Function.Embedding.subtype _) ⊆ L.filter p from by
      intro w hw
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨l.2, hp l hl⟩)
    rwa [card_map] at this
  have hPc : P.card + A.card = 2 * n - 2 := by
    have e := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun y => ∀ a : A, f a ≠ y)
    have e2 : (univ : Finset V).filter (fun y => ¬ ∀ a : A, f a ≠ y) = Im := by
      ext y; simp only [mem_filter, mem_univ, true_and, hImdef, mem_image]; push Not
      exact ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h⟩⟩
    rw [e2, hImc, ← hPdef, card_univ, hV] at e; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : s.card ≤ L.card := by have := card_le_univ s; rwa [Fintype.card_coe] at this
    by_contra hlt
    push Not at hlt
    obtain ⟨NF, hNF⟩ : ∃ NF, NF = (s.biUnion t).card := ⟨_, rfl⟩
    rw [← hNF] at hlt
    -- a parent with an out-leaf and an in-leaf in s sees every free vertex
    have hnomix : ∀ l1 ∈ s, ∀ l2 ∈ s, D.Adj (par l1.1) l1.1 → ¬ D.Adj (par l2.1) l2.1 →
        par l1.1 ≠ par l2.1 := by
      intro l1 hl1 l2 hl2 ho hi he
      have hpa : pa l1 = pa l2 := Subtype.ext he
      have h1 := card_le_card (subset_biUnion_of_mem t hl1)
      have h2 := card_le_card (subset_biUnion_of_mem t hl2)
      have ht1 : t l1 = P.filter (fun y => G.Adj (f (pa l1)) y) := if_pos ho
      have ht2 : t l2 = P.filter (fun y => G.Adj y (f (pa l2))) := if_neg hi
      have hsub : P ⊆ t l1 ∪ t l2 := by
        intro y hy
        rw [ht1, ht2, hpa, mem_union, mem_filter, mem_filter]
        have hne : f (pa l2) ≠ y := (hmemP y).mp hy (pa l2)
        rcases adj_or_rev_tourn hG hne with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      have hu : t l1 ∪ t l2 ⊆ s.biUnion t := union_subset (subset_biUnion_of_mem t hl1)
        (subset_biUnion_of_mem t hl2)
      have := card_le_card (hsub.trans hu)
      rw [← hNF] at this
      omega
    have hsμ : s.card + μ ≤ L.card := by
      by_cases hμ1 : μ = 1
      · obtain ⟨w, l1, hl1, l2, hl2, h1, h2⟩ := hμ hμ1
        have hp1 : par l1 = w := ((hpar l1 hl1).2.2 w (Or.inr h1)).symm
        have hp2 : par l2 = w := ((hpar l2 hl2).2.2 w (Or.inl h2)).symm
        have hno : ¬ D.Adj (par l2) l2 := by rw [hp2]; exact hnotboth _ _ h2
        have hmiss : ¬ (⟨l1, hl1⟩ ∈ s ∧ ⟨l2, hl2⟩ ∈ s) := by
          rintro ⟨m1, m2⟩
          exact hnomix _ m1 _ m2 (by rw [hp1]; exact h1) hno (by rw [hp1, hp2])
        have hlt' : s.card < L.card := by
          rw [← Fintype.card_coe L]
          by_cases m1 : (⟨l1, hl1⟩ : L) ∈ s
          · exact card_lt_univ_of_notMem (fun m2 => hmiss ⟨m1, m2⟩)
          · exact card_lt_univ_of_notMem m1
        omega
      · omega
    obtain ⟨so, hso⟩ : ∃ so : Finset L, so = s.filter (fun l => D.Adj (par l.1) l.1) := ⟨_, rfl⟩
    obtain ⟨si, hsi⟩ : ∃ si : Finset L, si = s.filter (fun l => ¬ D.Adj (par l.1) l.1) := ⟨_, rfl⟩
    have hsosi : so.card + si.card = s.card := by
      rw [hso, hsi]; exact card_filter_add_card_filter_not _
    obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset V, Ps = so.image (fun l => f (pa l)) := ⟨_, rfl⟩
    obtain ⟨Qs, hQs⟩ : ∃ Qs : Finset V, Qs = si.image (fun l => f (pa l)) := ⟨_, rfl⟩
    have hPsIm : Ps ⊆ Im := by
      rw [hPs]; intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact hmemIm _
    have hQsIm : Qs ⊆ Im := by
      rw [hQs]; intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact hmemIm _
    have hPin : ∀ y ∈ Ps, #{u ∈ Ps | G.Adj u y} + L.card ≤ NF + b := by
      intro y hy
      rw [hPs] at hy
      obtain ⟨l1, hl1, rfl⟩ := mem_image.mp hy
      rw [hso, mem_filter] at hl1
      have ht : t l1 = P.filter (fun y => G.Adj (f (pa l1)) y) := if_pos hl1.2
      have h1 := card_le_card (subset_biUnion_of_mem t hl1.1)
      rw [ht, ← hNF] at h1
      have h2 := hsplit_out (pa l1)
      have h3 := hImtot (pa l1)
      have h4 : #{u ∈ Ps | G.Adj u (f (pa l1))} ≤ (Im.filter (fun u => G.Adj u (f (pa l1)))).card :=
        card_le_card (filter_subset_filter _ hPsIm)
      have h5 := hb (f (pa l1))
      omega
    have hQout : ∀ y ∈ Qs, #{u ∈ Qs | G.Adj y u} + L.card ≤ NF + a := by
      intro y hy
      rw [hQs] at hy
      obtain ⟨l1, hl1, rfl⟩ := mem_image.mp hy
      rw [hsi, mem_filter] at hl1
      have ht : t l1 = P.filter (fun y => G.Adj y (f (pa l1))) := if_neg hl1.2
      have h1 := card_le_card (subset_biUnion_of_mem t hl1.1)
      rw [ht, ← hNF] at h1
      have h2 := hsplit_in (pa l1)
      have h3 := hImtot (pa l1)
      have h4 : #{u ∈ Qs | G.Adj (f (pa l1)) u} ≤ (Im.filter (fun u => G.Adj (f (pa l1)) u)).card :=
        card_le_card (filter_subset_filter _ hQsIm)
      have h5 := hmemLo _ (hfLo (pa l1))
      omega
    have hsoJ : so.card ≤ jp * Ps.card := by
      rw [hPs]
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
      calc #{x ∈ so | f (pa x) = f (pa l1)} ≤ #{l ∈ L | D.Adj (par l1.1) l} :=
            hcardsub _ _ (fun l hl => by
              rw [mem_filter] at hl
              obtain ⟨hlso, heq⟩ := hl
              have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
              rw [hso, mem_filter] at hlso
              rw [← hpaeq]; exact hlso.2)
        _ ≤ jp := (hj _).1
    have hsiJ : si.card ≤ jm * Qs.card := by
      rw [hQs]
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
      calc #{x ∈ si | f (pa x) = f (pa l1)} ≤ #{l ∈ L | D.Adj l (par l1.1)} :=
            hcardsub _ _ (fun l hl => by
              rw [mem_filter] at hl
              obtain ⟨hlsi, heq⟩ := hl
              have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
              rw [hsi, mem_filter] at hlsi
              rw [← hpaeq]; exact (hpar l.1 l.2).1.resolve_right hlsi.2)
        _ ≤ jm := (hj _).2
    have hso2 : so.card ≤ #{l ∈ L | ∃ z, D.Adj z l} :=
      hcardsub so _ (fun l hl => by rw [hso, mem_filter] at hl; exact ⟨_, hl.2⟩)
    have hsi2 : si.card ≤ #{l ∈ L | ∃ z, D.Adj l z} :=
      hcardsub si _ (fun l hl => by
        rw [hsi, mem_filter] at hl; exact ⟨_, (hpar l.1 l.2).1.resolve_right hl.2⟩)
    have hA : so.card ≤ min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (NF + b + 1 - L.card) - 1)) := by
      rcases so.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
      · rw [h, card_empty]; exact Nat.zero_le _
      · have hy : f (pa l1) ∈ Ps := by rw [hPs]; exact mem_image_of_mem _ hl1
        have h0 := hPin _ hy
        have hd := dom_count hG Ps (NF + b - L.card) (Or.inl fun y hy => by have := hPin y hy; omega)
        refine le_min hso2 (hsoJ.trans (Nat.mul_le_mul_left jp ?_))
        omega
    have hB : si.card ≤ min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (NF + a + 1 - L.card) - 1)) := by
      rcases si.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
      · rw [h, card_empty]; exact Nat.zero_le _
      · have hy : f (pa l1) ∈ Qs := by rw [hQs]; exact mem_image_of_mem _ hl1
        have h0 := hQout _ hy
        have hd := dom_count hG Qs (NF + a - L.card) (Or.inr fun y hy => by have := hQout y hy; omega)
        refine le_min hsi2 (hsiJ.trans (Nat.mul_le_mul_left jm ?_))
        omega
    have := hF NF (by omega)
    omega)
  have hgP : ∀ l, g l ∈ P := by
    intro l; have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this; exact (mem_filter.mp this).1
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this; exact (mem_filter.mp this).1
  have hgadj : ∀ l : L, (D.Adj (par l.1) l.1 → G.Adj (f (pa l)) (g l)) ∧
      (¬ D.Adj (par l.1) l.1 → G.Adj (g l) (f (pa l))) := by
    intro l
    have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this
      exact ⟨fun _ => (mem_filter.mp this).2, fun h => absurd ho h⟩
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this
      exact ⟨fun h => absurd h ho, fun _ => (mem_filter.mp this).2⟩
  let F : W → V := fun w => if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, (hmemA w).mpr hw⟩
  refine ⟨⟨F, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩
  · by_cases hu : u ∈ L
    · have hv : v = par u := (hpar u hu).2.2 v (Or.inl huv)
      have hvL : v ∉ L := hv ▸ (hpar u hu).2.1
      have hno : ¬ D.Adj (par u) u := by rw [← hv]; exact hnotboth u v huv
      have hpa : (⟨v, (hmemA v).mpr hvL⟩ : A) = pa ⟨u, hu⟩ := Subtype.ext hv
      simp only [F, hu, hvL, dif_pos, dif_neg, not_false_eq_true]
      rw [hpa]
      exact (hgadj ⟨u, hu⟩).2 hno
    · by_cases hv : v ∈ L
      · have hu' : u = par v := (hpar v hv).2.2 u (Or.inr huv)
        have hyes : D.Adj (par v) v := by rw [← hu']; exact huv
        have hpa : (⟨u, (hmemA u).mpr hu⟩ : A) = pa ⟨v, hv⟩ := Subtype.ext hu'
        simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true]
        rw [hpa]
        exact (hgadj ⟨v, hv⟩).1 hyes
      · simp only [F, hu, hv, dif_neg, not_false_eq_true]
        exact fadj ⟨u, (hmemA u).mpr hu⟩ ⟨v, (hmemA v).mpr hv⟩ huv
  · change F u = F v at huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp only [F, hu, hv, dif_pos] at huv
      exact congrArg Subtype.val (hg_inj huv)
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨u, hu⟩) ⟨v, (hmemA v).mpr hv⟩ huv.symm
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨v, hv⟩) ⟨u, (hmemA u).mpr hu⟩ huv
    · simp only [F, hu, hv, dif_neg, not_false_eq_true] at huv
      exact congrArg Subtype.val (hfinj huv)

theorem cad_embed_dual {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1)
    (hk1 : 1 ≤ L.card) (hk2 : L.card + 2 ≤ n)
    (a b jp jm μ : ℕ) (hHi : 2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1 + a} + 2)
    (hb : ∀ x : V, n ≤ #{u | G.Adj u x} + 1 + b)
    (hj : ∀ w, #{l ∈ L | D.Adj w l} ≤ jp ∧ #{l ∈ L | D.Adj l w} ≤ jm)
    (hμ1 : μ ≤ 1) (hμ : μ = 1 → ∃ w, ∃ l ∈ L, ∃ l' ∈ L, D.Adj w l ∧ D.Adj l' w)
    (hF : ∀ F, F + μ < L.card → min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + a + 1 - L.card) - 1)) +
      min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + b + 1 - L.card) - 1)) ≤ F) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  letI : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  letI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hD' : IsOrientedTree D' :=
    ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hG' : G'.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u (Ne.symm huv)⟩
  refine embeds_rev (cad_embed ih D' hW hD' G' hV hG' L (fun w => ?_) hk1 hk2 a b jm jp μ hHi hb
    (fun w => ⟨(hj w).2, (hj w).1⟩) hμ1 (fun h => ?_) (fun F hF' => ?_))
  · rw [hL w]
    have : (univ.filter fun z => D'.Adj w z ∨ D'.Adj z w) = univ.filter fun z => D.Adj w z ∨ D.Adj z w :=
      filter_congr (fun z _ => or_comm)
    rw [this]
  · obtain ⟨w, l, hl, l', hl', h1, h2⟩ := hμ h
    exact ⟨w, l', hl', l, hl, h2, h1⟩
  · have := hF F hF'
    change min #{l ∈ L | ∃ z, D.Adj l z} (jm * (2 * (F + b + 1 - L.card) - 1)) +
      min #{l ∈ L | ∃ z, D.Adj z l} (jp * (2 * (F + a + 1 - L.card) - 1)) ≤ F
    omega

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD hk hk3 hint V _ _ G _ hV hG h2S _ _ hres hhi hlo
  classical
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset W, L0 = ({w | #{z | D.Adj w z ∨ D.Adj z w} = 1} : Finset W) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ w, w ∈ L0 ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := by intro w; rw [hL0]; simp
  have hlh := hres L0 hmem0
  rw [← hL0] at hk hk3 hint
  by_cases hc : ∃ a b jp jm μ : ℕ, μ ≤ 1 ∧ (μ = 1 → ∃ w, ∃ l ∈ L0, ∃ l' ∈ L0, D.Adj w l ∧ D.Adj l' w) ∧
      (∀ w, #{l ∈ L0 | D.Adj w l} ≤ jp ∧ #{l ∈ L0 | D.Adj l w} ≤ jm) ∧
      ((2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + b) ∧
      ∀ F, F + μ < L0.card → min #{l ∈ L0 | ∃ z, D.Adj z l} (jp * (2 * (F + b + 1 - L0.card) - 1)) +
      min #{l ∈ L0 | ∃ z, D.Adj l z} (jm * (2 * (F + a + 1 - L0.card) - 1)) ≤ F) ∨
      (2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1 + a} + 2 ∧ (∀ x : V, n ≤ #{u | G.Adj u x} + 1 + b) ∧
      ∀ F, F + μ < L0.card → min #{l ∈ L0 | ∃ z, D.Adj z l} (jp * (2 * (F + a + 1 - L0.card) - 1)) +
      min #{l ∈ L0 | ∃ z, D.Adj l z} (jm * (2 * (F + b + 1 - L0.card) - 1)) ≤ F))
  · obtain ⟨a, b, jp, jm, μ, hμ1, hμ, hj, h | h⟩ := hc
    · exact cad_embed ih D hW hD G hV hG L0 hmem0 (by omega) (by omega) a b jp jm μ h.1 h.2.1 hj hμ1 hμ h.2.2
    · exact cad_embed_dual ih D hW hD G hV hG L0 hmem0 (by omega) (by omega) a b jp jm μ h.1 h.2.1 hj
        hμ1 hμ h.2.2
  · by_cases h7 : 7 ≤ L0.card
    · exact hH1 n hn ih D hW hD L0 hmem0 hk hk3 hint h7 G hV hG h2S hlh hc hhi hlo
    · exact hH2 n hn ih D hW hD L0 hmem0 hk hk3 hint (by omega) G hV hG h2S hlh hc hhi hlo

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1
