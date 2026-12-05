import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H1.R1.H2.R1: refined leaf
matching in the band. Credit: @Stefano299. The rooted greedy embedding `embeds_rooted_of_minDeg_ge`
and the small tournament lemmas before it are copied from the merged proof of R1.H2.

R4.H2.R1.H1.R1.H2 is the open core of Sumner's conjecture with the induction hypothesis, for
tournaments whose out-degrees all lie in `[n - 4, n + 1]` (one of them at an end of the band) where no
vertex or arc split applies.

**Theorem (proved here, `rh_embed`, no induction needed).** If every out-degree and every in-degree
of a tournament on `2n - 2` vertices is at least `n - 4`, it contains every oriented tree on `n`
vertices with at least 7 leaves.
Proof: delete the `k` leaves; send a parent `q` with the largest number `J` of same-type leaves
(out-leaves, after reversing if needed) to a vertex of out-degree at least `n - 1`, and embed the
rest greedily. If Hall's condition fails for a set `S` of leaves with `F < |S|` free neighbours,
`S` has no out-leaf of `q`, and every image `y` of a parent of an out-leaf of `S` has at most
`F + 3 - k` in-neighbours among the images (its free out-neighbours lie among the `F`). So these
images span a subtournament with all in-degrees at most `r = F + 3 - k`, hence at most `2r + 1`
of them (domination count, `dom_count`); the same holds for parents of in-leaves. Thus
`F + 1 ≤ |S| ≤ min(k - J, J(4r + 2))`, which is impossible for `k ≥ 7`, except when `k = 7`, `J = 1`
and the tree has exactly 4 out-leaves; then the reversed orientation (3 out-leaves) works.

**H1**: the same core with exactly 5 leaves (so `n ≤ 11`). **H2**: exactly 6 leaves (so
`11 ≤ n ≤ 14`).
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1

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
      #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 5 → n ≤ 11 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
        (∃ x : V, #{u | G.Adj x u} + 3 < n ∨ n < #{u | G.Adj x u}) →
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
      #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 6 → 11 ≤ n → n ≤ 14 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
        (∃ x : V, #{u | G.Adj x u} + 3 < n ∨ n < #{u | G.Adj x u}) →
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

theorem rh_embed_out {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (L : Finset W) (hk : 7 ≤ L.card) (par : W → W)
    (hpar : ∀ l ∈ L, (D.Adj l (par l) ∨ D.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = par l)
    (q0 : W) (hq0 : q0 ∉ L) (hJ1 : 1 ≤ #{l ∈ L | D.Adj q0 l})
    (hJ : ∀ w, #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj q0 l} ∧
      #{l ∈ L | D.Adj l w} ≤ #{l ∈ L | D.Adj q0 l})
    (hk7 : #{l ∈ L | D.Adj q0 l} = 1 → L.card = 7 → #{l ∈ L | ∃ z, D.Adj z l} ≠ 4) :
    Embeds D G := by
  classical
  obtain ⟨J, hJdef⟩ : ∃ J, J = #{l ∈ L | D.Adj q0 l} := ⟨_, rfl⟩
  rw [← hJdef] at hJ1 hJ hk7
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
  have : Nonempty A := ⟨⟨q0, hq0A⟩⟩
  obtain ⟨DA', hle, hDA'⟩ := exists_orientedTree_of_acyclic DA hTA hOA
  obtain ⟨f, hfinj, hfr⟩ := embeds_rooted_of_minDeg_ge A.card (card_pos.mpr ⟨q0, hq0A⟩)
    DA' (Fintype.card_coe A) hDA' ⟨q0, hq0A⟩ G (fun v => hG.1 v) (n - 4) (by omega)
    (fun v => ⟨by have := (hb v).1; omega, by have := (hb v).2; omega⟩) x
  have fadj : ∀ a b : A, D.Adj a.1 b.1 → G.Adj (f a) (f b) := fun a b h => f.map_adj' (hle a b h)
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = univ.filter (fun y => ∀ a : A, f a ≠ y) := ⟨_, rfl⟩
  obtain ⟨Im, hImdef⟩ : ∃ Im : Finset V, Im = univ.image (fun a : A => f a) := ⟨_, rfl⟩
  have hImc : Im.card = A.card := by
    rw [hImdef, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
  have hmemIm : ∀ a : A, f a ∈ Im := fun a => by rw [hImdef]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by intro y; rw [hPdef]; simp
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
  -- Hall
  have hparA : ∀ l : L, par l.1 ∈ A := fun l => (hmemA _).mpr (hpar l.1 l.2).2.1
  let pa : L → A := fun l => ⟨par l.1, hparA l⟩
  let t : L → Finset V := fun l => if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  have hq0par : ∀ l ∈ L, D.Adj q0 l → par l = q0 := fun l hl h => ((hpar l hl).2.2 q0 (Or.inr h)).symm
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
      have h2 := hsplit_out (pa l)
      have h3 := hImtot (pa l)
      rw [ht] at h1
      rw [hfl] at h1 h2 h3
      omega
    · push Not at hgood
      by_contra hlt
      push Not at hlt
      obtain ⟨NF, hNF⟩ : ∃ NF, NF = (s.biUnion t).card := ⟨_, rfl⟩
      rw [← hNF] at hlt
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
      have hPin : ∀ y ∈ Ps, #{u ∈ Ps | G.Adj u y} + L.card ≤ NF + 3 := by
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
        have h5 := (hb (f (pa l1))).1
        omega
      have hQout : ∀ y ∈ Qs, #{u ∈ Qs | G.Adj y u} + L.card ≤ NF + 3 := by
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
        have h5 := (hb (f (pa l1))).2
        omega
      have hPc : so.card = 0 ∨ (L.card ≤ NF + 3 ∧ Ps.card ≤ 2 * (NF + 3 - L.card) + 1) := by
        rcases so.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
        · left; rw [h]; rfl
        · right
          have hy : f (pa l1) ∈ Ps := by rw [hPs]; exact mem_image_of_mem _ hl1
          have := hPin _ hy
          refine ⟨by omega, dom_count hG Ps _ (Or.inl fun y hy => ?_)⟩
          have := hPin y hy; omega
      have hQc : si.card = 0 ∨ (L.card ≤ NF + 3 ∧ Qs.card ≤ 2 * (NF + 3 - L.card) + 1) := by
        rcases si.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
        · left; rw [h]; rfl
        · right
          have hy : f (pa l1) ∈ Qs := by rw [hQs]; exact mem_image_of_mem _ hl1
          have := hQout _ hy
          refine ⟨by omega, dom_count hG Qs _ (Or.inr fun y hy => ?_)⟩
          have := hQout y hy; omega
      have hsoJ : so.card ≤ J * Ps.card := by
        rw [hPs]
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
        calc #{a ∈ so | f (pa a) = f (pa l1)} ≤ #{l ∈ L | D.Adj (par l1.1) l} :=
              hcardsub _ _ (fun l hl => by
                rw [mem_filter] at hl
                obtain ⟨hlso, heq⟩ := hl
                have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
                rw [hso, mem_filter] at hlso
                rw [← hpaeq]; exact hlso.2)
          _ ≤ J := (hJ _).1
      have hsiJ : si.card ≤ J * Qs.card := by
        rw [hQs]
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
        calc #{a ∈ si | f (pa a) = f (pa l1)} ≤ #{l ∈ L | D.Adj l (par l1.1)} :=
              hcardsub _ _ (fun l hl => by
                rw [mem_filter] at hl
                obtain ⟨hlsi, heq⟩ := hl
                have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
                rw [hsi, mem_filter] at hlsi
                rw [← hpaeq]; exact (hpar l.1 l.2).1.resolve_right hlsi.2)
          _ ≤ J := (hJ _).2
      have hso2 : so.card + J ≤ #{l ∈ L | ∃ z, D.Adj z l} := by
        have e1 := card_filter_add_card_filter_not (s := L.filter (fun l => ∃ z, D.Adj z l))
          (fun l => D.Adj q0 l)
        rw [filter_filter, filter_filter] at e1
        have e2 : L.filter (fun l => (∃ z, D.Adj z l) ∧ D.Adj q0 l) = L.filter (fun l => D.Adj q0 l) := by
          apply filter_congr; intro l _; exact ⟨fun h => h.2, fun h => ⟨⟨q0, h⟩, h⟩⟩
        rw [e2] at e1
        have e3 : so.card ≤ #{l ∈ L | (∃ z, D.Adj z l) ∧ ¬ D.Adj q0 l} := hcardsub so _ (fun l hl => by
          rw [hso, mem_filter] at hl
          exact ⟨⟨_, hl.2⟩, hgood l hl.1⟩)
        omega
      have hsi2 : si.card + #{l ∈ L | ∃ z, D.Adj z l} ≤ L.card := by
        have e1 := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
        have e3 : si.card ≤ #{l ∈ L | ¬ ∃ z, D.Adj z l} := hcardsub si _ (fun l hl => by
          rw [hsi, mem_filter] at hl
          rintro ⟨z, hz⟩
          have := (hpar l.1 l.2).2.2 z (Or.inr hz)
          rw [this] at hz; exact hl.2 hz)
        omega
      have hs0 : 1 ≤ s.card := card_pos.mpr ⟨l, hl⟩
      rcases (show J = 1 ∨ J = 2 ∨ 3 ≤ J by omega) with hJe | hJe | hJe
      · subst hJe
        have := hk7 rfl
        omega
      · subst hJe; omega
      · clear hsoJ hsiJ; omega)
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

theorem rh_embed {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) (hk : 7 ≤ L.card)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4) :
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
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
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
  have hb' : ∀ x : V, n ≤ #{u | G'.Adj x u} + 4 ∧ n ≤ #{u | G'.Adj u x} + 4 :=
    fun x => ⟨(hb x).2, (hb x).1⟩
  obtain ⟨l0, hl0⟩ : L.Nonempty := card_pos.mp (by omega)
  have : Nonempty W := ⟨l0⟩
  obtain ⟨w0, -, hw0⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj w l}) univ_nonempty
  obtain ⟨w1, -, hw1⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj l w}) univ_nonempty
  have hpos : 1 ≤ #{l ∈ L | D.Adj w0 l} ∨ 1 ≤ #{l ∈ L | D.Adj l w1} := by
    rcases (hpar l0 hl0).1 with h | h
    · right
      have h1 : 1 ≤ #{l ∈ L | D.Adj l (par l0)} := card_pos.mpr ⟨l0, mem_filter.mpr ⟨hl0, h⟩⟩
      exact h1.trans (hw1 _ (mem_univ _))
    · left
      have h1 : 1 ≤ #{l ∈ L | D.Adj (par l0) l} := card_pos.mpr ⟨l0, mem_filter.mpr ⟨hl0, h⟩⟩
      exact h1.trans (hw0 _ (mem_univ _))
  -- a vertex with a leaf neighbour is not a leaf
  have hnotL_out : ∀ w, 1 ≤ #{l ∈ L | D.Adj w l} → w ∉ L := by
    intro w h
    obtain ⟨l, hl⟩ := card_pos.mp h
    rw [mem_filter] at hl
    have := ((hpar l hl.1).2.2 w (Or.inr hl.2)).symm
    rw [← this]; exact hparL l hl.1
  have hnotL_in : ∀ w, 1 ≤ #{l ∈ L | D.Adj l w} → w ∉ L := by
    intro w h
    obtain ⟨l, hl⟩ := card_pos.mp h
    rw [mem_filter] at hl
    have := ((hpar l hl.1).2.2 w (Or.inl hl.2)).symm
    rw [← this]; exact hparL l hl.1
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
  by_cases hJ1k : (#{l ∈ L | D.Adj w0 l} ≤ 1 ∧ #{l ∈ L | D.Adj l w1} ≤ 1) ∧ L.card = 7
  · obtain ⟨⟨ho1, hi1⟩, h7⟩ := hJ1k
    by_cases hk4 : #{l ∈ L | ∃ z, D.Adj z l} = 4 ∨ #{l ∈ L | ∃ z, D.Adj z l} = 0
    · -- reversed orientation, rooted at an in-parent
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj l z} by omega)
      rw [mem_filter] at hl
      obtain ⟨hlL, z, hz⟩ := hl
      have hz1 : 1 ≤ #{l ∈ L | D.Adj l z} := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlL, hz⟩⟩
      have hzle : #{l ∈ L | D.Adj l z} ≤ 1 := (hw1 z (mem_univ _)).trans hi1
      refine embeds_rev (rh_embed_out hn D' hW hD' G' hV hG' hb' L hk par hpar' z
        (hnotL_in z hz1) hz1 (fun w => ⟨?_, ?_⟩) ?_)
      · change #{l ∈ L | D.Adj l w} ≤ #{l ∈ L | D.Adj l z}
        have := hw1 w (mem_univ _); omega
      · change #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj l z}
        have := hw0 w (mem_univ _); omega
      · intro _ _
        change #{l ∈ L | ∃ z, D.Adj l z} ≠ 4
        omega
    · -- original orientation, rooted at an out-parent
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj z l} by omega)
      rw [mem_filter] at hl
      obtain ⟨hlL, z, hz⟩ := hl
      have hz1 : 1 ≤ #{l ∈ L | D.Adj z l} := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlL, hz⟩⟩
      have hzle : #{l ∈ L | D.Adj z l} ≤ 1 := (hw0 z (mem_univ _)).trans ho1
      refine rh_embed_out hn D hW hD G hV hG hb L hk par hpar z (hnotL_out z hz1) hz1
        (fun w => ⟨?_, ?_⟩) ?_
      · have := hw0 w (mem_univ _); omega
      · have := hw1 w (mem_univ _); omega
      · intro _ _; omega
  · by_cases hoi : #{l ∈ L | D.Adj l w1} ≤ #{l ∈ L | D.Adj w0 l}
    · have h1 : 1 ≤ #{l ∈ L | D.Adj w0 l} := by omega
      refine rh_embed_out hn D hW hD G hV hG hb L hk par hpar w0 (hnotL_out w0 h1) h1
        (fun w => ⟨hw0 w (mem_univ _), (hw1 w (mem_univ _)).trans hoi⟩) ?_
      intro hJ h7
      exact absurd ⟨⟨by omega, by omega⟩, h7⟩ hJ1k
    · have h1 : 1 ≤ #{l ∈ L | D.Adj l w1} := by omega
      refine embeds_rev (rh_embed_out hn D' hW hD' G' hV hG' hb' L hk par hpar' w1
        (hnotL_in w1 h1) h1 (fun w => ⟨hw1 w (mem_univ _), ?_⟩) ?_)
      · change #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj l w1}
        have := hw0 w (mem_univ _); omega
      · intro hJ h7
        change #{l ∈ L | D.Adj l w1} = 1 at hJ
        exact absurd ⟨⟨by omega, by omega⟩, h7⟩ hJ1k

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD hk hk3 hint V _ _ G _ hV hG h2S hNR gs hb hend
  classical
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset W, L0 = ({w | #{z | D.Adj w z ∨ D.Adj z w} = 1} : Finset W) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ w, w ∈ L0 ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := by intro w; rw [hL0]; simp
  by_cases h7 : 7 ≤ L0.card
  · refine rh_embed (by omega) D hW hD G hV hG L0 hmem0 h7 (fun x => ⟨(hb x).1, ?_⟩)
    have h1 := out_add_in hG x; have h2 := (hb x).2; rw [hV] at h1; omega
  · rw [hL0] at h7
    by_cases h5 : #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 5
    · exact hH1 n hn ih D hW hD h5 (by omega) G hV hG h2S hNR gs hb hend
    · exact hH2 n hn ih D hW hD (by omega) (by omega) (by omega) G hV hG h2S hNR gs hb hend

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1
