import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R1: leaf matching in
unbalanced tournaments. Credit: @Stefano299. The rooted greedy embedding
`embeds_rooted_of_minDeg_ge` and the small tournament lemmas before it are copied from the merged
proof of R1.H2.

R4.H2.R1.H2 is the open core of Sumner's conjecture with the induction hypothesis, for tournaments
with an out-degree outside `[n - 4, n + 1]` where no single-vertex split applies.

**Leaf-matching theorem (proved here, `lh_embed`).** Let every out-degree of the tournament be at
least `n - 1 - a⁺` and every in-degree at least `n - 1 - a⁻`, and let the tree have `k ≥ a⁺, a⁻`
leaves. Suppose some vertex `q` has `J` out-leaves with `J ≥ a⁻` and `J + k⁻ ≥ a⁺`, where `k⁻` is the
number of in-leaves (or the same with in and out exchanged). Then the tree embeds.
Proof: delete the leaves; send `q` to a vertex of out-degree at least `n - 1` and embed the rest
greedily (minimum semi-degree `n - 1 - max(a⁺, a⁻) ≥ (n - k) - 1`). Every parent then has at least
`k - a⁺` free out-neighbours and `k - a⁻` free in-neighbours, and `q` has at least `k` free
out-neighbours. In Hall's condition a set of leaves containing an out-leaf of `q` is fine; any
other set has at most `k - J` leaves, which is enough when it contains an in-leaf (`J ≥ a⁻`), and
otherwise it has at most `k - k⁻ - J ≤ k - a⁺` leaves, all out-leaves.

**Coverage (brute force, not part of the proof).** With the vertex split, this theorem and its
refinement (not formalised) cover every core orientation at `n ≤ 12` except a family with degree
sets such as {8, 9, 19}, and all but 2650 of the 21656 unbalanced cases left by the vertex split at
`n = 13`.

**H1**: no vertex split and no leaf matching applies, and some out-degree exceeds `n + 1`.
**H2**: the same, every out-degree is at most `n + 1` and some out-degree is below `n - 4`.
(The heart-4 condition of the core is dropped to stay within the size limit.)
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1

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
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
          (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
          ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
          #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
          (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
          #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
        (∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) → ¬ ∃ q : W, ∃ ap am : ℕ,
          (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
          am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
            (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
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
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
          (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
          ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
          #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
          (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
          #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
        (∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) → ¬ ∃ q : W, ∃ ap am : ℕ,
          (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
          am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
            (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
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

lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

-- Every oriented tree on m vertices (1 <= m <= d + 1) embeds into any irreflexive digraph G
-- with min(outdeg, indeg) >= d, sending a prescribed root r to ANY prescribed vertex v0!
lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · -- Base case: |W| = 1, every vertex equals r!
      subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w
        by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · -- Inductive step: |W| = m' + 1 >= 2. Pick a leaf l != r!
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      -- Unique neighbor p of l in T
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      -- Remove l: T' = T.induce {l}ᶜ is a tree on m' vertices containing r and p!
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l)) ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      -- Choose image z of l in N+(f' p) \ img or N-(f' p) \ img!
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal
          have hbp : b = p := hl_uniq b (hO.1 a b hab)
          subst hbp
          simp only [f, hbl, ↓reduceDIte]
          exact hz_in hab
        · subst hbl
          have hap : a = p := hl_uniq a (hO.1 a b hab).symm
          subst hap
          simp only [f, hal, ↓reduceDIte]
          exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]
          exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]
        exact hf'_r

-- Reid-Wormald Theorem (1983): Every oriented tree on n >= 2 vertices embeds in every
-- near-regular tournament on 2n - 2 vertices!

lemma out_add_in {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (x : V) :
    #{u | G.Adj x u} + #{u | G.Adj u x} = Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint ({u | G.Adj x u} : Finset V) ({u | G.Adj u x} : Finset V) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact not_adj_rev_tourn hG h1 h2
  have hun : ({u | G.Adj x u} : Finset V) ∪ ({u | G.Adj u x} : Finset V) = univ.erase x := by
    ext u; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact (ne_of_adj_tourn hG h).symm
      · exact ne_of_adj_tourn hG h
    · intro hne; exact adj_or_rev_tourn hG (Ne.symm hne)
  rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem (mem_univ _), card_univ]

lemma exists_out_ge {n : ℕ} (hn : 2 ≤ n) {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2) :
    ∃ x, n - 1 ≤ #{u | G.Adj x u} := by
  classical
  by_contra hcon
  push Not at hcon
  have hsum : ∑ x : V, #{u | G.Adj x u} = ∑ x : V, #{u | G.Adj u x} := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h1 : ∑ x : V, #{u | G.Adj x u} ≤ ∑ _x : V, (n - 2) :=
    sum_le_sum (fun x _ => by have := hcon x; omega)
  have h2 : ∑ _x : V, (n - 1) ≤ ∑ x : V, #{u | G.Adj u x} :=
    sum_le_sum (fun x _ => by have := hcon x; have := out_add_in hG x; omega)
  simp only [sum_const, card_univ, smul_eq_mul] at h1 h2
  have hpos : 0 < Fintype.card V := by omega
  have := Nat.le_of_mul_le_mul_left (h2.trans (hsum ▸ h1)) hpos
  omega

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

theorem lh_embed_out {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (ap am : ℕ) (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am)
    (L : Finset W) (hkp : ap ≤ L.card) (hkm : am ≤ L.card) (par : W → W)
    (hpar : ∀ l ∈ L, (D.Adj l (par l) ∨ D.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = par l)
    (q0 : W) (hq0 : q0 ∉ L)
    (hc1 : am ≤ #{l ∈ L | D.Adj q0 l})
    (hc2 : ap ≤ #{l ∈ L | D.Adj q0 l} + #{l ∈ L | ∃ z, D.Adj l z}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = Lᶜ := ⟨_, rfl⟩
  have hmemA : ∀ w, w ∈ A ↔ w ∉ L := by intro w; rw [hAdef, mem_compl]
  have hAL : A.card + L.card = n := by
    rw [hAdef, card_compl, hW]; have := card_le_univ L; rw [hW] at this; omega
  have hq0A : q0 ∈ A := (hmemA q0).mpr hq0
  have hA1 : 1 ≤ A.card := card_pos.mpr ⟨q0, hq0A⟩
  obtain ⟨x, hx⟩ := exists_out_ge (by omega) hG hV
  let DA : Digraph A := ⟨fun a b => D.Adj a.1 b.1⟩
  let TA : SimpleGraph A := T.induce (A : Set W)
  have hTA : TA.IsAcyclic := hT.isAcyclic.induce _
  have hOA : DA.IsOrientation TA := ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
  haveI : Nonempty A := ⟨⟨q0, hq0A⟩⟩
  obtain ⟨DA', hle, hDA'⟩ := exists_orientedTree_of_acyclic DA hTA hOA
  obtain ⟨f, hfinj, hfr⟩ := embeds_rooted_of_minDeg_ge A.card (card_pos.mpr ⟨q0, hq0A⟩)
    DA' (Fintype.card_coe A) hDA' ⟨q0, hq0A⟩ G (fun v => hG.1 v) (n - 1 - max ap am) (by omega)
    (fun v => ⟨by have := (hb v).1; omega, by have := (hb v).2; omega⟩) x
  have fadj : ∀ a b : A, D.Adj a.1 b.1 → G.Adj (f a) (f b) := fun a b h => f.map_adj' (hle a b h)
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = univ.filter (fun y => ∀ a : A, f a ≠ y) := ⟨_, rfl⟩
  obtain ⟨Im, hImdef⟩ : ∃ Im : Finset V, Im = univ.image (fun a : A => f a) := ⟨_, rfl⟩
  have hImc : Im.card = A.card := by
    rw [hImdef, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
  have hmemIm : ∀ a : A, f a ∈ Im := fun a => by rw [hImdef]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by intro y; rw [hPdef]; simp
  -- out-neighbours of an image vertex lie in the pool or among the other images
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
  -- Hall
  have hparA : ∀ l : L, par l.1 ∈ A := fun l => (hmemA _).mpr (hpar l.1 l.2).2.1
  let pa : L → A := fun l => ⟨par l.1, hparA l⟩
  let t : L → Finset V := fun l => if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hlow_out : ∀ l : L, D.Adj (par l.1) l.1 → L.card ≤ (t l).card + ap := by
    intro l ho
    have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
    rw [ht]; have := hbound_out (pa l); have := (hb (f (pa l))).1; omega
  have hlow_in : ∀ l : L, ¬ D.Adj (par l.1) l.1 → L.card ≤ (t l).card + am := by
    intro l ho
    have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
    rw [ht]; have := hbound_in (pa l); have := (hb (f (pa l))).2; omega
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  -- a leaf adjacent from q0 has parent q0; a leaf with an out-arc is an in-leaf
  have hq0par : ∀ l ∈ L, D.Adj q0 l → par l = q0 := fun l hl h => ((hpar l hl).2.2 q0 (Or.inr h)).symm
  have hinl : ∀ l ∈ L, (∃ z, D.Adj l z) ↔ ¬ D.Adj (par l) l := by
    intro l hl
    constructor
    · rintro ⟨z, hz⟩
      have := (hpar l hl).2.2 z (Or.inl hz); subst this; exact hnotboth _ _ hz
    · intro h; exact ⟨par l, (hpar l hl).1.resolve_right h⟩
  have hexcl : ∀ l ∈ L, D.Adj q0 l → ¬ ∃ z, D.Adj l z := by
    intro l hl h hz
    rw [hinl l hl, hq0par l hl h] at hz; exact hz h
  have hcount : #{l ∈ L | ¬ D.Adj q0 l ∧ ¬ ∃ z, D.Adj l z} + #{l ∈ L | D.Adj q0 l} +
      #{l ∈ L | ∃ z, D.Adj l z} ≤ L.card := by
    have e1 := card_filter_add_card_filter_not (s := L) (fun l => D.Adj q0 l)
    have e2 := card_filter_add_card_filter_not (s := L.filter (fun l => ¬ D.Adj q0 l)) (fun l => ∃ z, D.Adj l z)
    rw [filter_filter, filter_filter] at e2
    have e3 : L.filter (fun l => ¬ D.Adj q0 l ∧ ∃ z, D.Adj l z) = L.filter (fun l => ∃ z, D.Adj l z) := by
      apply filter_congr; intro l hl
      exact ⟨fun h => h.2, fun h => ⟨fun h' => hexcl l hl h' h, h⟩⟩
    rw [e3] at e2
    omega
  have hcardsub : ∀ (s : Finset L) (p : W → Prop) [DecidablePred p], (∀ l ∈ s, p l.1) →
      s.card ≤ (L.filter p).card := by
    intro s p _ hp
    have := card_le_card (show s.map (Function.Embedding.subtype _) ⊆ L.filter p from by
      intro w hw
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨l.2, hp l hl⟩)
    rwa [card_map] at this
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : s.card ≤ L.card := by have := card_le_univ s; rwa [Fintype.card_coe] at this
    by_cases hgood : ∃ l ∈ s, D.Adj q0 l.1
    · obtain ⟨l, hls, hlo⟩ := hgood
      have h1 := card_le_card (subset_biUnion_of_mem t hls)
      have hlp : par l.1 = q0 := hq0par l.1 l.2 hlo
      have hfl : f (pa l) = x := by
        rw [show pa l = ⟨q0, hq0A⟩ from Subtype.ext hlp, hfr]
      have ho : D.Adj (par l.1) l.1 := by rw [hlp]; exact hlo
      have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      have h2 := hbound_out (pa l)
      rw [ht] at h1
      rw [hfl] at h1 h2
      omega
    · push Not at hgood
      have hs1 : s.card ≤ #{l ∈ L | ¬ D.Adj q0 l} := hcardsub s _ (fun l hl => hgood l hl)
      have e1 := card_filter_add_card_filter_not (s := L) (fun l => D.Adj q0 l)
      by_cases hin : ∃ l ∈ s, ¬ D.Adj (par l.1) l.1
      · obtain ⟨l, hls, hlo⟩ := hin
        have h1 := card_le_card (subset_biUnion_of_mem t hls)
        have := hlow_in l hlo
        omega
      · push Not at hin
        have hs2 : s.card ≤ #{l ∈ L | ¬ D.Adj q0 l ∧ ¬ ∃ z, D.Adj l z} :=
          hcardsub s _ (fun l hl => ⟨hgood l hl, fun h => ((hinl l.1 l.2).mp h) (hin l hl)⟩)
        have h1 := card_le_card (subset_biUnion_of_mem t hl)
        have := hlow_out l (hin l hl)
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
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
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

theorem lh_embed {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1)
    (q : W) (ap am : ℕ)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am)
    (hkp : ap ≤ L.card) (hkm : am ≤ L.card)
    (hc : (am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
      (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l})) :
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
  have hparL : ∀ l ∈ L, par l ∉ L := fun l hl => (hpar l hl).2.1
  -- some internal vertex exists (the parent of a leaf, or q itself)
  have hint : ∃ q1, q1 ∉ L := by
    by_cases hqL : q ∈ L
    · exact ⟨par q, hparL q hqL⟩
    · exact ⟨q, hqL⟩
  obtain ⟨q1, hq1⟩ := hint
  -- a leaf q has no leaf neighbours
  have hzero_out : q ∈ L → #{l ∈ L | D.Adj q l} = 0 := by
    intro hqL; rw [card_eq_zero, filter_eq_empty_iff]; intro l hl h
    have := (hpar l hl).2.2 q (Or.inr h); exact hparL l hl (this ▸ hqL)
  have hzero_in : q ∈ L → #{l ∈ L | D.Adj l q} = 0 := by
    intro hqL; rw [card_eq_zero, filter_eq_empty_iff]; intro l hl h
    have := (hpar l hl).2.2 q (Or.inl h); exact hparL l hl (this ▸ hqL)
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  letI : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  letI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hD' : IsOrientedTree D' :=
    ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hG' : G'.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u (Ne.symm huv)⟩
  have hpar' : ∀ l ∈ L, (D'.Adj l (par l) ∨ D'.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D'.Adj l z ∨ D'.Adj z l) → z = par l :=
    fun l hl => ⟨(hpar l hl).1.symm, (hpar l hl).2.1, fun z hz => (hpar l hl).2.2 z hz.symm⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hqL : q ∈ L
    · have h0 := hzero_out hqL
      exact lh_embed_out hn D hW hD G hV hG ap am hb L hkp hkm par hpar q1 hq1 (by omega) (by omega)
    · exact lh_embed_out hn D hW hD G hV hG ap am hb L hkp hkm par hpar q hqL h1 h2
  · refine embeds_rev ?_
    have hb' : ∀ x : V, n ≤ #{u | G'.Adj x u} + 1 + am ∧ n ≤ #{u | G'.Adj u x} + 1 + ap :=
      fun x => ⟨(hb x).2, (hb x).1⟩
    by_cases hqL : q ∈ L
    · have h0 := hzero_in hqL
      exact lh_embed_out hn D' hW hD' G' hV hG' am ap hb' L hkm hkp par hpar' q1 hq1
        (by omega) (by change am ≤ #{l ∈ L | D.Adj l q1} + #{l ∈ L | ∃ z, D.Adj z l}; omega)
    · exact lh_embed_out hn D' hW hD' G' hV hG' am ap hb' L hkm hkp par hpar' q hqL h1 h2

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD _ hk hk3 hint V _ _ G _ hV hG h2S hNR hns hext
  classical
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset W, L0 = ({w | #{z | D.Adj w z ∨ D.Adj z w} = 1} : Finset W) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ w, w ∈ L0 ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := by intro w; rw [hL0]; simp
  by_cases hLH : ∃ q : W, ∃ ap am : ℕ,
      (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L0.card ∧
      am ≤ L0.card ∧ ((am ≤ #{l ∈ L0 | D.Adj q l} ∧ ap ≤ #{l ∈ L0 | D.Adj q l} + #{l ∈ L0 | ∃ z, D.Adj l z}) ∨
        (ap ≤ #{l ∈ L0 | D.Adj l q} ∧ am ≤ #{l ∈ L0 | D.Adj l q} + #{l ∈ L0 | ∃ z, D.Adj z l}))
  · obtain ⟨q, ap, am, hb, hkp, hkm, hc⟩ := hLH
    exact lh_embed (by omega) D hW hD G hV hG L0 hmem0 q ap am hb hkp hkm hc
  · have hres : ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) → ¬ ∃ q : W, ∃ ap am : ℕ,
        (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
        am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
          (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l})) := by
      intro L hL
      have hLL : L = L0 := by ext w; rw [hL, hmem0]
      rw [hLL]; exact hLH
    by_cases hhi : ∃ x : V, n + 1 < #{u | G.Adj x u}
    · exact hH1 n hn ih D hW hD hk hk3 hint G hV hG h2S hNR hns hres hhi
    · push Not at hhi
      refine hH2 n hn ih D hW hD hk hk3 hint G hV hG h2S hNR hns hres hhi ?_
      obtain ⟨x, hx⟩ := hext
      rcases hx with hx | hx
      · exact ⟨x, hx⟩
      · exact absurd (hhi x) (by omega)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1
