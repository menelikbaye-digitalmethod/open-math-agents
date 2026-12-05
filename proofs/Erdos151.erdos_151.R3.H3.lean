import OMAReductions.R_Erdos151_erdos_151_R3
import Mathlib

/-!
# Proof of `Erdos151.erdos_151.R3.H3`

Purely structural graph-theoretic proof of the three finite local clauses in `R3.H3`:
1. Clause 1 (`|N| ≤ 9`, `|I| ≥ 8` non-isolated): if no clique transversal (Guard) of size `≤ 5`
   exists, then `|N| = 9`, `|I| = 8` (one isolated vertex), `G[I]` is triangle-free with
   `2 ≤ deg_I ≤ 3` and `α(G[I]) ≤ 3`. Ramsey `R(3,3) = 6` yields guards of size `≤ 6` containing
   any pair `a ≠ b`, and edge double-counting yields a non-adjacent pair with a common neighbor
   outside any clique `X ⊆ I`.
2. Clause 2 (`W ⊆ N`, `|N| ≤ 10`, blocked link): if no pair `x ≠ y ∈ W` with `¬ G.Adj x y`,
   `2 ≤ k x`, `2 ≤ k y`, `cost x + cost y ≤ 8` exists, then either the degree `≥ 2` vertices form
   a clique, or some degree `≥ 4` vertex dominates all degree `≥ 2` vertices, or `p ≤ 8` and the
   degree-3 vertices in `W` form a clique `K` (`|K| ≤ 4`) while all vertices of `W \ K` have
   degree `≤ 2` in `W`. In every case, an `R`-independent hitting set `A ⊆ W` exists via peeling
   induction on `Δ ≤ 2` graphs with at most one (or two separated / short-path) boundary constraints.
3. Clause 3 (`|N| ≤ 10`, `v ∈ N`, `8 ≤ p`, `2 ≤ k`): partition the non-neighbors `M` of `v` into
   globally isolated vertices (`r ≤ 10 - p`), vertices isolated inside `M` (dropped), and the
   non-isolated subgraph `H` (`s ≤ 9 - k - r`, `s ≠ 1`). Bounding `τ_c(G[H])` for `s ≤ 7` gives
   a guard `D ⊆ M` of size at most `cost(v)`.
-/

namespace Erdos151R3H3

open Finset SimpleGraph
open scoped Classical

/- ### Section 1: Shared Guard, Degree, and Ramsey Helpers -/

private def MaxCliqueIn {V : Type} (G : SimpleGraph V) (N q : Finset V) : Prop :=
  q.Nonempty ∧ Maximal (fun t : Finset V => t ⊆ N ∧ G.IsClique (t : Set V)) q

private def IsGuard {V : Type} (G : SimpleGraph V) (N D : Finset V) : Prop :=
  D ⊆ N ∧ ∀ q, MaxCliqueIn G N q → ∃ x ∈ q, x ∈ D

private lemma guard_of_no_max_clique_in {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N S : Finset V} (_hSN : S ⊆ N) (hno : ∀ q, MaxCliqueIn G N q → ¬ q ⊆ S) :
    IsGuard G N (N \ S) := by
  refine ⟨sdiff_subset, fun q hq => ?_⟩
  by_contra h
  push Not at h
  apply hno q hq
  intro x hx
  have hxN : x ∈ N := hq.2.1.1 hx
  by_contra hxS
  exact h x hx (mem_sdiff.mpr ⟨hxN, hxS⟩)

private lemma no_max_clique_in_nhd {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N : Finset V} {u : V} (hu : u ∈ N) :
    ∀ q, MaxCliqueIn G N q → ¬ q ⊆ N.filter (G.Adj u) := by
  intro q hq hsub
  have hcl : G.IsClique (↑(insert u q) : Set V) := by
    rw [coe_insert]
    exact hq.2.1.2.insert (fun w hw _ => (mem_filter.mp (hsub hw)).2)
  have huq : u ∈ q := hq.2.2 ⟨insert_subset hu hq.2.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
  exact G.irrefl (mem_filter.mp (hsub huq)).2

private lemma guard_of_nhd {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N : Finset V} {u : V} (hu : u ∈ N) :
    IsGuard G N (N \ N.filter (G.Adj u)) :=
  guard_of_no_max_clique_in G (filter_subset _ _) (no_max_clique_in_nhd G hu)

private lemma no_max_clique_in_indep {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N S : Finset V} (hind : G.IsIndepSet (S : Set V))
    (hni : ∀ x ∈ S, ∃ y ∈ N, G.Adj x y) :
    ∀ q, MaxCliqueIn G N q → ¬ q ⊆ S := by
  intro q hq hsub
  obtain ⟨x, hxq⟩ := hq.1
  obtain ⟨y, hyN, hxy⟩ := hni x (hsub hxq)
  have hcl : G.IsClique (↑(insert y q) : Set V) := by
    rw [coe_insert]
    refine hq.2.1.2.insert (fun z hz _ => ?_)
    have hzx : z = x := by
      by_contra hne
      exact hind (hsub hz) (hsub hxq) hne (hq.2.1.2 hz hxq hne)
    rw [hzx]
    exact hxy.symm
  have hyq : y ∈ q := hq.2.2 ⟨insert_subset hyN hq.2.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
  have hyx : y = x := by
    by_contra hne
    exact hind (hsub hyq) (hsub hxq) hne (hq.2.1.2 hyq hxq hne)
  exact G.irrefl (hyx ▸ hxy)

private lemma guard_of_indep {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N S : Finset V} (hSN : S ⊆ N) (hind : G.IsIndepSet (S : Set V))
    (hni : ∀ x ∈ S, ∃ y ∈ N, G.Adj x y) :
    IsGuard G N (N \ S) :=
  guard_of_no_max_clique_in G hSN (no_max_clique_in_indep G hind hni)

private lemma no_max_clique_in_tri_pair {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N : Finset V} {x y z : V} (hx : x ∈ N) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    ∀ q, MaxCliqueIn G N q → ¬ q ⊆ ({y, z} : Finset V) := by
  intro q hq hsub
  have hcl : G.IsClique (↑(insert x q) : Set V) := by
    rw [coe_insert]
    refine hq.2.1.2.insert (fun w hw _ => ?_)
    rcases mem_insert.mp (hsub hw) with rfl | hwz
    · exact hxy
    · rw [mem_singleton.mp hwz]; exact hxz
  have hxq : x ∈ q := hq.2.2 ⟨insert_subset hx hq.2.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
  rcases mem_insert.mp (hsub hxq) with h1 | h2
  · exact G.irrefl (h1 ▸ hxy)
  · exact G.irrefl ((mem_singleton.mp h2) ▸ hxz)

private lemma guard_of_two_disj_parts {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N S₁ S₂ : Finset V} (h1 : S₁ ⊆ N) (h2 : S₂ ⊆ N) (hdisj : Disjoint S₁ S₂)
    (hnoedge : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ G.Adj x y)
    (hno1 : ∀ q, MaxCliqueIn G N q → ¬ q ⊆ S₁)
    (hno2 : ∀ q, MaxCliqueIn G N q → ¬ q ⊆ S₂) :
    IsGuard G N (N \ (S₁ ∪ S₂)) := by
  refine guard_of_no_max_clique_in G (union_subset h1 h2) (fun q hq hsub => ?_)
  by_cases hm1 : ∃ x ∈ q, x ∈ S₁
  · obtain ⟨x, hxq, hx1⟩ := hm1
    apply hno1 q hq
    intro y hyq
    rcases mem_union.mp (hsub hyq) with hy1 | hy2
    · exact hy1
    · exfalso
      have hne : x ≠ y := fun he => (disjoint_left.mp hdisj hx1) (he ▸ hy2)
      exact hnoedge x hx1 y hy2 (hq.2.1.2 hxq hyq hne)
  · push Not at hm1
    apply hno2 q hq
    intro y hyq
    exact (mem_union.mp (hsub hyq)).resolve_left (hm1 y hyq)

private lemma even_sum_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) (N : Finset V) :
    Even (∑ u ∈ N, (N.filter (G.Adj u)).card) := by
  induction N using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have ha_card : ((insert a s).filter (G.Adj a)).card = (s.filter (G.Adj a)).card := by
      rw [filter_insert, if_neg (G.irrefl)]
    have hsplit : ∑ u ∈ s, ((insert a s).filter (G.Adj u)).card =
        (∑ u ∈ s, (s.filter (G.Adj u)).card) + (s.filter (G.Adj a)).card := by
      have hterm : ∀ u ∈ s, ((insert a s).filter (G.Adj u)).card =
          (s.filter (G.Adj u)).card + if G.Adj u a then 1 else 0 := by
        intro u _
        rw [filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
        · omega
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp [G.adj_comm]
    rw [ha_card, hsplit]
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (s.filter (G.Adj a)).card, ?_⟩
    omega

private lemma r33_indep_three {V : Type} [DecidableEq V] (G : SimpleGraph V) (M : Finset V)
    (hcard : 6 ≤ M.card)
    (htf : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    ∃ S ⊆ M, S.card = 3 ∧ G.IsIndepSet (S : Set V) := by
  by_cases hdeg : ∃ u ∈ M, 3 ≤ (M.filter (G.Adj u)).card
  · obtain ⟨u, hu, h3⟩ := hdeg
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h3
    refine ⟨S, hSsub.trans (filter_subset _ _), hScard, ?_⟩
    intro x hx y hy _ hxy
    have hxm := mem_filter.mp (hSsub hx)
    have hym := mem_filter.mp (hSsub hy)
    exact htf u hu x hxm.1 y hym.1 hxm.2 hym.2 hxy
  · push Not at hdeg
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < M.card)
    let B := insert u (M.filter (G.Adj u))
    let M' := M \ B
    have hBcard : B.card ≤ 3 := by
      have h1 := card_insert_le u (M.filter (G.Adj u))
      have h2 := hdeg u hu
      dsimp only [B]; omega
    have hM'card : 3 ≤ M'.card := by
      have h1 := card_sdiff_add_card_inter M B
      have h2 : (M ∩ B).card ≤ B.card := card_le_card inter_subset_right
      dsimp only [M']; omega
    have hnotcl : ¬ G.IsClique (M' : Set V) := by
      intro hcl
      obtain ⟨T, hTM', hT3⟩ := exists_subset_card_eq hM'card
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT3
      have ha : a ∈ M' := hTM' (by simp)
      have hb : b ∈ M' := hTM' (by simp)
      have hc : c ∈ M' := hTM' (by simp)
      exact htf a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1
        (hcl ha hb hab) (hcl ha hc hac) (hcl hb hc hbc)
    unfold SimpleGraph.IsClique Set.Pairwise at hnotcl
    push Not at hnotcl
    obtain ⟨v₁, hv₁, v₂, hv₂, hne, hnadj⟩ := hnotcl
    have hv₁M : v₁ ∈ M := (mem_sdiff.mp hv₁).1
    have hv₂M : v₂ ∈ M := (mem_sdiff.mp hv₂).1
    have hv₁u : v₁ ≠ u := fun h => (mem_sdiff.mp hv₁).2 (h ▸ mem_insert_self _ _)
    have hv₂u : v₂ ≠ u := fun h => (mem_sdiff.mp hv₂).2 (h ▸ mem_insert_self _ _)
    have huv₁ : ¬ G.Adj u v₁ := fun h => (mem_sdiff.mp hv₁).2 (mem_insert_of_mem (mem_filter.mpr ⟨hv₁M, h⟩))
    have huv₂ : ¬ G.Adj u v₂ := fun h => (mem_sdiff.mp hv₂).2 (mem_insert_of_mem (mem_filter.mpr ⟨hv₂M, h⟩))
    refine ⟨{u, v₁, v₂}, ?_, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hu
      · rcases mem_insert.mp hw with rfl | hw
        · exact hv₁M
        · rw [mem_singleton.mp hw]; exact hv₂M
    · rw [card_insert_of_notMem (by simp [hv₁u.symm, hv₂u.symm]), card_pair hne]
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv₁
      · exact huv₂
      · exact fun h => huv₁ h.symm
      · exact (hxy rfl).elim
      · exact hnadj
      · exact fun h => huv₂ h.symm
      · exact fun h => hnadj h.symm
      · exact (hxy rfl).elim

private lemma indep_three_of_maxDeg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset V) (hcard : 7 ≤ M.card) (hdeg : ∀ u ∈ M, (M.filter (G.Adj u)).card ≤ 2) :
    ∃ S ⊆ M, S.card = 3 ∧ G.IsIndepSet (S : Set V) := by
  obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < M.card)
  let B₁ := insert u₁ (M.filter (G.Adj u₁))
  let M₁ := M \ B₁
  have hB₁ : B₁.card ≤ 3 := by
    have := card_insert_le u₁ (M.filter (G.Adj u₁)); have := hdeg u₁ hu₁; dsimp only [B₁]; omega
  have hM₁ : 4 ≤ M₁.card := by
    have := card_sdiff_add_card_inter M B₁
    have : (M ∩ B₁).card ≤ B₁.card := card_le_card inter_subset_right
    dsimp only [M₁]; omega
  obtain ⟨u₂, hu₂⟩ := card_pos.mp (by omega : 0 < M₁.card)
  have hu₂M : u₂ ∈ M := (mem_sdiff.mp hu₂).1
  let B₂ := insert u₂ (M.filter (G.Adj u₂))
  let M₂ := M₁ \ B₂
  have hB₂ : B₂.card ≤ 3 := by
    have := card_insert_le u₂ (M.filter (G.Adj u₂)); have := hdeg u₂ hu₂M; dsimp only [B₂]; omega
  have hM₂ : 1 ≤ M₂.card := by
    have := card_sdiff_add_card_inter M₁ B₂
    have : (M₁ ∩ B₂).card ≤ B₂.card := card_le_card inter_subset_right
    dsimp only [M₂]; omega
  obtain ⟨u₃, hu₃⟩ := card_pos.mp (by omega : 0 < M₂.card)
  have hu₃M₁ : u₃ ∈ M₁ := (mem_sdiff.mp hu₃).1
  have hu₃M : u₃ ∈ M := (mem_sdiff.mp hu₃M₁).1
  have h12 : u₁ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (h ▸ mem_insert_self _ _)
  have h13 : u₁ ≠ u₃ := fun h => (mem_sdiff.mp hu₃M₁).2 (h ▸ mem_insert_self _ _)
  have h23 : u₂ ≠ u₃ := fun h => (mem_sdiff.mp hu₃).2 (h ▸ mem_insert_self _ _)
  have ha12 : ¬ G.Adj u₁ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_insert_of_mem (mem_filter.mpr ⟨hu₂M, h⟩))
  have ha13 : ¬ G.Adj u₁ u₃ := fun h => (mem_sdiff.mp hu₃M₁).2 (mem_insert_of_mem (mem_filter.mpr ⟨hu₃M, h⟩))
  have ha23 : ¬ G.Adj u₂ u₃ := fun h => (mem_sdiff.mp hu₃).2 (mem_insert_of_mem (mem_filter.mpr ⟨hu₃M, h⟩))
  refine ⟨{u₁, u₂, u₃}, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ha12
    · exact ha13
    · exact fun h => ha12 h.symm
    · exact (hxy rfl).elim
    · exact ha23
    · exact fun h => ha13 h.symm
    · exact fun h => ha23 h.symm
    · exact (hxy rfl).elim

/- ### Section 2: Clause 1 -/

private lemma clause1 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (N I : Finset (Fin n)),
      N.card ≤ 9 → I ⊆ N → 8 ≤ I.card → (∀ x ∈ I, ∃ y ∈ N, G.Adj x y) →
      let Guard := fun D : Finset (Fin n) => D ⊆ N ∧
        ∀ q : Finset (Fin n), q.Nonempty →
          Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
          ∃ x ∈ q, x ∈ D
      (∃ D, Guard D ∧ D.card ≤ 5) ∨
        ((∀ a ∈ N, ∀ b ∈ N, a ≠ b → ∃ D, Guard D ∧ D.card ≤ 6 ∧ a ∈ D ∧ b ∈ D) ∧
         ∀ X ⊆ I, G.IsClique (X : Set (Fin n)) →
           ∃ x ∈ I, x ∉ X ∧ ∃ y ∈ I, y ∉ X ∧ x ≠ y ∧ ¬ G.Adj x y ∧
             ∃ a ∈ N, G.Adj x a ∧ G.Adj y a) := by
  intro n G N I hN9 hIN hI8 hIni
  dsimp only
  by_cases hcheap : ∃ D, (D ⊆ N ∧ ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
      ∃ x ∈ q, x ∈ D) ∧ D.card ≤ 5
  · exact Or.inl hcheap
  right
  have hno5 : ∀ D, IsGuard G N D → 6 ≤ D.card := by
    intro D hD
    by_contra hlt
    exact hcheap ⟨D, ⟨hD.1, fun q hne hmax => hD.2 q ⟨hne, hmax⟩⟩, by omega⟩
  let N₀ := N.filter (fun x => ∃ y ∈ N, G.Adj x y)
  have hIN₀ : I ⊆ N₀ := fun x hx => mem_filter.mpr ⟨hIN hx, hIni x hx⟩
  have hN₀N : N₀ ⊆ N := filter_subset _ _
  have hN₀8 : 8 ≤ N₀.card := hI8.trans (card_le_card hIN₀)
  have hN8 : 8 ≤ N.card := hN₀8.trans (card_le_card hN₀N)
  have hN₀ni : ∀ x ∈ N₀, ∃ y ∈ N, G.Adj x y := fun x hx => (mem_filter.mp hx).2
  -- Step 1: N.card = 9
  have hNcard9 : N.card = 9 := by
    by_contra hne9
    have hN8eq : N.card = 8 := by omega
    have hN₀eq : N₀ = N := eq_of_subset_of_card_le hN₀N (by omega)
    by_cases hdeg3 : ∃ u ∈ N, 3 ≤ (N.filter (G.Adj u)).card
    · obtain ⟨u, hu, h3⟩ := hdeg3
      have hg := hno5 _ (guard_of_nhd G hu)
      rw [card_sdiff_of_subset (filter_subset _ _)] at hg
      omega
    · push Not at hdeg3
      obtain ⟨S, hSN, hS3, hSind⟩ := indep_three_of_maxDeg_le_two G N (by omega) (fun u hu => by
        have := hdeg3 u hu; omega)
      have hg := hno5 _ (guard_of_indep G hSN hSind (fun x hx => hN₀ni x (hN₀eq ▸ hSN hx)))
      rw [card_sdiff_of_subset hSN] at hg
      omega
  -- Step 2: max degree in N is ≤ 3
  have hdeg3 : ∀ u ∈ N, (N.filter (G.Adj u)).card ≤ 3 := by
    intro u hu
    have hg := hno5 _ (guard_of_nhd G hu)
    rw [card_sdiff_of_subset (filter_subset _ _)] at hg
    omega
  -- Step 3: independence number of N₀ is ≤ 3
  have hind3 : ∀ S ⊆ N₀, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ 3 := by
    intro S hSN₀ hSind
    have hg := hno5 _ (guard_of_indep G (hSN₀.trans hN₀N) hSind (fun x hx => hN₀ni x (hSN₀ hx)))
    rw [card_sdiff_of_subset (hSN₀.trans hN₀N)] at hg
    omega
  -- Step 4: G is triangle-free on N
  have htf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
    intro x hxN y hyN z hzN hxy hxz hyz
    have hx0 : x ∈ N₀ := mem_filter.mpr ⟨hxN, y, hyN, hxy⟩
    have hy0 : y ∈ N₀ := mem_filter.mpr ⟨hyN, x, hxN, hxy.symm⟩
    have hz0 : z ∈ N₀ := mem_filter.mpr ⟨hzN, x, hxN, hxz.symm⟩
    let T : Finset (Fin n) := {x, y, z}
    have hTN₀ : T ⊆ N₀ := by
      intro w hw
      simp only [T, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hT3 : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy.ne, hxz.ne]), card_pair hyz.ne]
    let R := N₀ \ T
    have hR5 : 5 ≤ R.card := by
      rw [card_sdiff_of_subset hTN₀, hT3]; omega
    have hRy : (R ∩ N.filter (G.Adj y)).card ≤ 1 := by
      have hsub : ({x, z} : Finset (Fin n)) ⊆ N.filter (G.Adj y) \ (R ∩ N.filter (G.Adj y)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxN, hxy.symm⟩, fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (by simp [T])⟩
        · rw [mem_singleton.mp hw]
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzN, hyz⟩, fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (by simp [T])⟩
      have h2 := card_le_card hsub
      rw [card_pair hxz.ne, card_sdiff_of_subset inter_subset_right] at h2
      have := hdeg3 y hyN
      omega
    have hRz : (R ∩ N.filter (G.Adj z)).card ≤ 1 := by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ N.filter (G.Adj z) \ (R ∩ N.filter (G.Adj z)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxN, hxz.symm⟩, fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (by simp [T])⟩
        · rw [mem_singleton.mp hw]
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyN, hyz.symm⟩, fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (by simp [T])⟩
      have h2 := card_le_card hsub
      rw [card_pair hxy.ne, card_sdiff_of_subset inter_subset_right] at h2
      have := hdeg3 z hzN
      omega
    let R₀ := R \ (N.filter (G.Adj y) ∪ N.filter (G.Adj z))
    have hR₀3 : 3 ≤ R₀.card := by
      have h1 := card_sdiff_add_card_inter R (N.filter (G.Adj y) ∪ N.filter (G.Adj z))
      have h2 : (R ∩ (N.filter (G.Adj y) ∪ N.filter (G.Adj z))).card ≤
          (R ∩ N.filter (G.Adj y)).card + (R ∩ N.filter (G.Adj z)).card := by
        rw [inter_union_distrib_left]
        exact card_union_le _ _
      dsimp only [R₀]; omega
    have hR₀_no : ∀ w ∈ R₀, ¬ G.Adj y w ∧ ¬ G.Adj z w := by
      intro w hw
      have hwR := (mem_sdiff.mp hw).1
      have hwN : w ∈ N := hN₀N (mem_sdiff.mp hwR).1
      have hnot := (mem_sdiff.mp hw).2
      exact ⟨fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hwN, h⟩)),
             fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hwN, h⟩))⟩
    have hR₀_disj : ∀ w ∈ R₀, w ∉ ({y, z} : Finset (Fin n)) := by
      intro w hw hmem
      have hnotT := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
      apply hnotT
      simp only [T, mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl <;> simp
    have hyzN : ({y, z} : Finset (Fin n)) ⊆ N := by
      intro w hw; rcases mem_insert.mp hw with rfl | hw; exact hyN; rw [mem_singleton.mp hw]; exact hzN
    by_cases hcl : G.IsClique (R₀ : Set (Fin n))
    · obtain ⟨Q, hQR₀, hQ3⟩ := exists_subset_card_eq hR₀3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hQ3
      have haR₀ : a ∈ R₀ := hQR₀ (by simp)
      have hbR₀ : b ∈ R₀ := hQR₀ (by simp)
      have hcR₀ : c ∈ R₀ := hQR₀ (by simp)
      have haN : a ∈ N := hN₀N (mem_sdiff.mp (mem_sdiff.mp haR₀).1).1
      have hbN : b ∈ N := hN₀N (mem_sdiff.mp (mem_sdiff.mp hbR₀).1).1
      have hcN : c ∈ N := hN₀N (mem_sdiff.mp (mem_sdiff.mp hcR₀).1).1
      have hbcN : ({b, c} : Finset (Fin n)) ⊆ N := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw; exact hbN; rw [mem_singleton.mp hw]; exact hcN
      have hdisj : Disjoint ({y, z} : Finset (Fin n)) {b, c} := by
        rw [Finset.disjoint_right]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hR₀_disj _ hbR₀
        · rw [mem_singleton.mp hw]; exact hR₀_disj _ hcR₀
      have hnoedge : ∀ p ∈ ({y, z} : Finset (Fin n)), ∀ q ∈ ({b, c} : Finset (Fin n)), ¬ G.Adj p q := by
        intro p hp q hq
        have hqR₀ : q ∈ R₀ := by
          rcases mem_insert.mp hq with rfl | hq
          · exact hbR₀
          · rw [mem_singleton.mp hq]; exact hcR₀
        rcases mem_insert.mp hp with rfl | hp
        · exact (hR₀_no q hqR₀).1
        · rw [mem_singleton.mp hp]; exact (hR₀_no q hqR₀).2
      have hg := hno5 _ (guard_of_two_disj_parts G hyzN hbcN hdisj hnoedge
        (no_max_clique_in_tri_pair G hxN hxy hxz)
        (no_max_clique_in_tri_pair G haN (hcl haR₀ hbR₀ hab) (hcl haR₀ hcR₀ hac)))
      rw [card_sdiff_of_subset (union_subset hyzN hbcN), card_union_of_disjoint hdisj,
        card_pair hyz.ne, card_pair hbc] at hg
      omega
    · unfold SimpleGraph.IsClique Set.Pairwise at hcl
      push Not at hcl
      obtain ⟨u, huR₀, v, hvR₀, huvne, huvna⟩ := hcl
      have hu0 : u ∈ N₀ := (mem_sdiff.mp (mem_sdiff.mp huR₀).1).1
      have hv0 : v ∈ N₀ := (mem_sdiff.mp (mem_sdiff.mp hvR₀).1).1
      have huvN : ({u, v} : Finset (Fin n)) ⊆ N := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact hN₀N hu0
        · rw [mem_singleton.mp hw]; exact hN₀N hv0
      have hdisj : Disjoint ({y, z} : Finset (Fin n)) {u, v} := by
        rw [Finset.disjoint_right]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hR₀_disj _ huR₀
        · rw [mem_singleton.mp hw]; exact hR₀_disj _ hvR₀
      have hnoedge : ∀ p ∈ ({y, z} : Finset (Fin n)), ∀ q ∈ ({u, v} : Finset (Fin n)), ¬ G.Adj p q := by
        intro p hp q hq
        have hqR₀ : q ∈ R₀ := by
          rcases mem_insert.mp hq with rfl | hq
          · exact huR₀
          · rw [mem_singleton.mp hq]; exact hvR₀
        rcases mem_insert.mp hp with rfl | hp
        · exact (hR₀_no q hqR₀).1
        · rw [mem_singleton.mp hp]; exact (hR₀_no q hqR₀).2
      have huvind : G.IsIndepSet (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
        intro p hp q hq hpq
        simp only [mem_coe, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (hpq rfl).elim
        · exact huvna
        · exact fun h => huvna h.symm
        · exact (hpq rfl).elim
      have huvni : ∀ w ∈ ({u, v} : Finset (Fin n)), ∃ t ∈ N, G.Adj w t := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact hN₀ni w hu0
        · rw [mem_singleton.mp hw]; exact hN₀ni v hv0
      have hg := hno5 _ (guard_of_two_disj_parts G hyzN huvN hdisj hnoedge
        (no_max_clique_in_tri_pair G hxN hxy hxz)
        (no_max_clique_in_indep G huvind huvni))
      rw [card_sdiff_of_subset (union_subset hyzN huvN), card_union_of_disjoint hdisj,
        card_pair hyz.ne, card_pair huvne] at hg
      omega
  -- Step 5: N₀.card = 8, hence I = N₀
  have hN₀card8 : N₀.card = 8 := by
    by_contra hne8
    have hN₀eq : N₀ = N := eq_of_subset_of_card_le hN₀N (by omega)
    have hdeg2 : ∃ v ∈ N, (N.filter (G.Adj v)).card ≤ 2 := by
      by_contra hall
      push Not at hall
      have heq3 : ∀ v ∈ N, (N.filter (G.Adj v)).card = 3 := fun v hv => by
        have := hdeg3 v hv; have := hall v hv; omega
      have heven := even_sum_deg G N
      rw [sum_congr rfl heq3, sum_const, smul_eq_mul, hNcard9] at heven
      obtain ⟨k, hk⟩ := heven
      omega
    obtain ⟨v, hvN, hvdeg⟩ := hdeg2
    let B := insert v (N.filter (G.Adj v))
    let M := N \ B
    have hM6 : 6 ≤ M.card := by
      have h1 := card_sdiff_add_card_inter N B
      have h2 : (N ∩ B).card ≤ B.card := card_le_card inter_subset_right
      have h3 := card_insert_le v (N.filter (G.Adj v))
      dsimp only [M, B] at *; omega
    obtain ⟨S₀, hS₀M, hS₀3, hS₀ind⟩ := r33_indep_three G M hM6
      (fun x hx y hy z hz => htf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1)
    have hvnotS₀ : v ∉ S₀ := fun h => (mem_sdiff.mp (hS₀M h)).2 (mem_insert_self _ _)
    have hS4ind : G.IsIndepSet ((insert v S₀ : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun h => (mem_sdiff.mp (hS₀M hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hS₀M hy)).1, h⟩))
      · exact fun h => (mem_sdiff.mp (hS₀M hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hS₀M hx)).1, h.symm⟩))
      · exact hS₀ind hx hy hxy
    have hS4sub : insert v S₀ ⊆ N₀ := by
      rw [hN₀eq]
      exact insert_subset hvN (hS₀M.trans sdiff_subset)
    have hle3 := hind3 (insert v S₀) hS4sub hS4ind
    rw [card_insert_of_notMem hvnotS₀, hS₀3] at hle3
    omega
  have hIeqN₀ : I = N₀ := eq_of_subset_of_card_le hIN₀ (by omega)
  -- Step 6: every v ∈ I has deg_N(v) ≥ 2 (and all neighbors in N lie in I)
  have hnhd_sub : ∀ v ∈ I, N.filter (G.Adj v) ⊆ I := by
    intro v hv w hw
    rw [hIeqN₀]
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1, v, hIN hv, (mem_filter.mp hw).2.symm⟩
  have hdeg2_I : ∀ v ∈ I, 2 ≤ (N.filter (G.Adj v)).card := by
    intro v hv
    by_contra hlt
    let B := insert v (N.filter (G.Adj v))
    let M := I \ B
    have hM6 : 6 ≤ M.card := by
      have h1 := card_sdiff_add_card_inter I B
      have h2 : (I ∩ B).card ≤ B.card := card_le_card inter_subset_right
      have h3 := card_insert_le v (N.filter (G.Adj v))
      dsimp only [M, B] at *; omega
    obtain ⟨S₀, hS₀M, hS₀3, hS₀ind⟩ := r33_indep_three G M hM6
      (fun x hx y hy z hz => htf x (hIN (mem_sdiff.mp hx).1) y (hIN (mem_sdiff.mp hy).1) z (hIN (mem_sdiff.mp hz).1))
    have hvnotS₀ : v ∉ S₀ := fun h => (mem_sdiff.mp (hS₀M h)).2 (mem_insert_self _ _)
    have hS4ind : G.IsIndepSet ((insert v S₀ : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun h => (mem_sdiff.mp (hS₀M hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hIN (mem_sdiff.mp (hS₀M hy)).1, h⟩))
      · exact fun h => (mem_sdiff.mp (hS₀M hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hIN (mem_sdiff.mp (hS₀M hx)).1, h.symm⟩))
      · exact hS₀ind hx hy hxy
    have hS4sub : insert v S₀ ⊆ N₀ := by
      rw [← hIeqN₀]
      exact insert_subset hv (hS₀M.trans sdiff_subset)
    have hle3 := hind3 (insert v S₀) hS4sub hS4ind
    rw [card_insert_of_notMem hvnotS₀, hS₀3] at hle3
    omega
  -- Step 7 & 8: Conclude both disjunct 2a and 2b
  constructor
  · -- Disjunct 2a
    intro a ha b hb hab
    let J := I \ {a, b}
    have hJ6 : 6 ≤ J.card := by
      have h1 := card_sdiff_add_card_inter I ({a, b} : Finset (Fin n))
      have h2 : (I ∩ {a, b}).card ≤ ({a, b} : Finset (Fin n)).card := card_le_card inter_subset_right
      rw [card_pair hab] at h2
      dsimp only [J]; omega
    obtain ⟨S, hSJ, hS3, hSind⟩ := r33_indep_three G J hJ6
      (fun x hx y hy z hz => htf x (hIN (mem_sdiff.mp hx).1) y (hIN (mem_sdiff.mp hy).1) z (hIN (mem_sdiff.mp hz).1))
    have hSI : S ⊆ I := hSJ.trans sdiff_subset
    have hg := guard_of_indep G (hSI.trans hIN) hSind (fun x hx => hIni x (hSI hx))
    refine ⟨N \ S, ⟨hg.1, fun q hne hmax => hg.2 q ⟨hne, hmax⟩⟩, ?_, ?_, ?_⟩
    · rw [card_sdiff_of_subset (hSI.trans hIN), hNcard9, hS3]
    · exact mem_sdiff.mpr ⟨ha, fun h => (mem_sdiff.mp (hSJ h)).2 (by simp)⟩
    · exact mem_sdiff.mpr ⟨hb, fun h => (mem_sdiff.mp (hSJ h)).2 (by simp)⟩
  · -- Disjunct 2b
    intro X hXI hXcl
    have hXle2 : X.card ≤ 2 := by
      by_contra hgt
      obtain ⟨T, hTX, hT3⟩ := exists_subset_card_eq (by omega : 3 ≤ X.card)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT3
      have ha : a ∈ X := hTX (by simp)
      have hb : b ∈ X := hTX (by simp)
      have hc : c ∈ X := hTX (by simp)
      exact htf a (hIN (hXI ha)) b (hIN (hXI hb)) c (hIN (hXI hc))
        (hXcl ha hb hab) (hXcl ha hc hac) (hXcl hb hc hbc)
    let R := I \ X
    have hR6 : 6 ≤ R.card := by
      rw [card_sdiff_of_subset hXI]; omega
    have hdouble : ∑ a ∈ I, (R.filter (G.Adj a)).card = ∑ u ∈ R, (I.filter (G.Adj u)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
      simp [G.adj_comm]
    have hsum_ge : 12 ≤ ∑ a ∈ I, (R.filter (G.Adj a)).card := by
      rw [hdouble]
      have hterm : ∀ u ∈ R, 2 ≤ (I.filter (G.Adj u)).card := by
        intro u hu
        have huI : u ∈ I := (mem_sdiff.mp hu).1
        have heq : I.filter (G.Adj u) = N.filter (G.Adj u) := by
          ext w
          simp only [mem_filter]
          exact ⟨fun ⟨hwI, hadj⟩ => ⟨hIN hwI, hadj⟩,
                 fun ⟨hwN, hadj⟩ => ⟨hnhd_sub u huI (mem_filter.mpr ⟨hwN, hadj⟩), hadj⟩⟩
        rw [heq]
        exact hdeg2_I u huI
      calc 12 = 2 * 6 := by norm_num
        _ ≤ 2 * R.card := Nat.mul_le_mul_left 2 hR6
        _ = ∑ _u ∈ R, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ R, (I.filter (G.Adj u)).card := sum_le_sum hterm
    have hex : ∃ a ∈ I, 2 ≤ (R.filter (G.Adj a)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ a ∈ I, (R.filter (G.Adj a)).card ≤ ∑ _a ∈ I, 1 :=
        sum_le_sum fun a ha => by have := hall a ha; omega
      have hI8eq : I.card = 8 := by rw [hIeqN₀, hN₀card8]
      rw [sum_const, smul_eq_mul, mul_one, hI8eq] at hle
      omega
    obtain ⟨a, haI, ha2⟩ := hex
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (R.filter (G.Adj a)).card)
    have hxR := (mem_filter.mp hx).1
    have hyR := (mem_filter.mp hy).1
    have hax := (mem_filter.mp hx).2
    have hay := (mem_filter.mp hy).2
    refine ⟨x, (mem_sdiff.mp hxR).1, (mem_sdiff.mp hxR).2,
            y, (mem_sdiff.mp hyR).1, (mem_sdiff.mp hyR).2,
            hxy, fun hadj => htf a (hIN haI) x (hIN (mem_sdiff.mp hxR).1) y (hIN (mem_sdiff.mp hyR).1) hax hay hadj,
            a, hIN haI, hax.symm, hay.symm⟩

/- ### Section 3: Clause 3 -/

private lemma small_noniso_guard {V : Type} [DecidableEq V] (G : SimpleGraph V) (H : Finset V)
    (hni : ∀ x ∈ H, ∃ y ∈ H, G.Adj x y) (hs : H.card ≤ 7) :
    ∃ D, IsGuard G H D ∧ D.card ≤
      (if H.card = 0 then 0 else if H.card ≤ 3 then 1 else if H.card = 4 then 2 else if H.card ≤ 6 then 3 else 4) := by
  have hne1 : H.card ≠ 1 := by
    intro h1
    obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    obtain ⟨y, hy, hxy⟩ := hni x (mem_singleton_self x)
    exact G.irrefl ((mem_singleton.mp hy) ▸ hxy)
  by_cases h0 : H.card = 0
  · refine ⟨∅, ⟨empty_subset _, fun q hq => ?_⟩, by simp [h0]⟩
    have hH : H = ∅ := card_eq_zero.mp h0
    obtain ⟨x, hx⟩ := hq.1
    exact (notMem_empty x (hH ▸ hq.2.1.1 hx)).elim
  by_cases h2 : H.card = 2
  · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < H.card)
    obtain ⟨w, hw, huw⟩ := hni u hu
    have hdeg : 1 ≤ (H.filter (G.Adj u)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, huw⟩⟩
    refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
    rw [card_sdiff_of_subset (filter_subset _ _)]
    simp only [h2, OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≤ 3 by omega]
    omega
  by_cases h3 : H.card = 3
  · have hex2 : ∃ u ∈ H, 2 ≤ (H.filter (G.Adj u)).card := by
      by_contra hall
      push Not at hall
      have hall1 : ∀ u ∈ H, (H.filter (G.Adj u)).card = 1 := by
        intro u hu
        obtain ⟨w, hw, huw⟩ := hni u hu
        have hpos : 1 ≤ (H.filter (G.Adj u)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, huw⟩⟩
        have hlt := hall u hu
        omega
      have heven := even_sum_deg G H
      rw [sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one, h3] at heven
      obtain ⟨k, hk⟩ := heven; omega
    obtain ⟨u, hu, hdeg⟩ := hex2
    refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
    rw [card_sdiff_of_subset (filter_subset _ _)]
    simp only [h3, OfNat.ofNat_ne_zero, ↓reduceIte, le_refl]
    omega
  by_cases h4 : H.card = 4
  · by_cases hex2 : ∃ u ∈ H, 2 ≤ (H.filter (G.Adj u)).card
    · obtain ⟨u, hu, hdeg⟩ := hex2
      refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
      rw [card_sdiff_of_subset (filter_subset _ _)]
      simp only [h4, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (4 : ℕ) ≤ 3 by omega]
      omega
    · push Not at hex2
      obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < H.card)
      let B₁ := insert u₁ (H.filter (G.Adj u₁))
      have hB₁ : B₁.card ≤ 2 := by
        have := card_insert_le u₁ (H.filter (G.Adj u₁)); have := hex2 u₁ hu₁; dsimp only [B₁]; omega
      have hrem : 2 ≤ (H \ B₁).card := by
        have := card_sdiff_add_card_inter H B₁
        have : (H ∩ B₁).card ≤ B₁.card := card_le_card inter_subset_right
        omega
      obtain ⟨u₂, hu₂⟩ := card_pos.mp (by omega : 0 < (H \ B₁).card)
      have hu₂H : u₂ ∈ H := (mem_sdiff.mp hu₂).1
      have hne : u₁ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (h ▸ mem_insert_self _ _)
      have hna : ¬ G.Adj u₁ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_insert_of_mem (mem_filter.mpr ⟨hu₂H, h⟩))
      have hSsub : ({u₁, u₂} : Finset V) ⊆ H := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw; exact hu₁; rw [mem_singleton.mp hw]; exact hu₂H
      have hSind : G.IsIndepSet (({u₁, u₂} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hna
        · exact fun h => hna h.symm
        · exact (hxy rfl).elim
      refine ⟨H \ {u₁, u₂}, guard_of_indep G hSsub hSind (fun x hx => hni x (hSsub hx)), ?_⟩
      rw [card_sdiff_of_subset hSsub, card_pair hne]
      simp only [h4, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (4 : ℕ) ≤ 3 by omega]
      omega
  by_cases h5 : H.card = 5
  · have hex2 : ∃ u ∈ H, 2 ≤ (H.filter (G.Adj u)).card := by
      by_contra hall
      push Not at hall
      have hall1 : ∀ u ∈ H, (H.filter (G.Adj u)).card = 1 := by
        intro u hu
        obtain ⟨w, hw, huw⟩ := hni u hu
        have hpos : 1 ≤ (H.filter (G.Adj u)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, huw⟩⟩
        have hlt := hall u hu
        omega
      have heven := even_sum_deg G H
      rw [sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one, h5] at heven
      obtain ⟨k, hk⟩ := heven; omega
    obtain ⟨u, hu, hdeg⟩ := hex2
    refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
    rw [card_sdiff_of_subset (filter_subset _ _)]
    simp only [h5, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (5 : ℕ) ≤ 3 by omega,
      show (5 : ℕ) ≠ 4 by omega, show (5 : ℕ) ≤ 6 by omega]
    omega
  by_cases h6 : H.card = 6
  · by_cases hex3 : ∃ u ∈ H, 3 ≤ (H.filter (G.Adj u)).card
    · obtain ⟨u, hu, hdeg⟩ := hex3
      refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
      rw [card_sdiff_of_subset (filter_subset _ _)]
      simp only [h6, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (6 : ℕ) ≤ 3 by omega,
        show (6 : ℕ) ≠ 4 by omega, le_refl]
      omega
    · push Not at hex3
      have hdeg2 : ∀ u ∈ H, (H.filter (G.Adj u)).card ≤ 2 := fun u hu => by have := hex3 u hu; omega
      by_cases htri : ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
      · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := htri
        let T : Finset V := {x, y, z}
        let H' := H \ T
        have hTH : T ⊆ H := by
          intro w hw; simp only [T, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hT3 : T.card = 3 := by
          rw [card_insert_of_notMem (by simp [hxy.ne, hxz.ne]), card_pair hyz.ne]
        have hH'3 : H'.card = 3 := by rw [card_sdiff_of_subset hTH, hT3, h6]
        have hnoedge : ∀ a ∈ T, ∀ b ∈ H', ¬ G.Adj a b := by
          intro a ha b hb hab
          have hbH : b ∈ H := (mem_sdiff.mp hb).1
          have hbnotT : b ∉ T := (mem_sdiff.mp hb).2
          have h3sub : insert b (T.erase a) ⊆ H.filter (G.Adj a) := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact mem_filter.mpr ⟨hbH, hab⟩
            · obtain ⟨hwa, hwT⟩ := mem_erase.mp hw
              refine mem_filter.mpr ⟨hTH hwT, ?_⟩
              simp only [T, mem_insert, mem_singleton] at ha hwT
              rcases ha with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl
              · exact (hwa rfl).elim
              · exact hxy
              · exact hxz
              · exact hxy.symm
              · exact (hwa rfl).elim
              · exact hyz
              · exact hxz.symm
              · exact hyz.symm
              · exact (hwa rfl).elim
          have hcard3 := card_le_card h3sub
          rw [card_insert_of_notMem (fun h => hbnotT (mem_of_mem_erase h)),
            card_erase_of_mem ha, hT3] at hcard3
          have := hdeg2 a (hTH ha)
          omega
        have hH'ni : ∀ w ∈ H', ∃ u ∈ H', G.Adj w u := by
          intro w hw
          obtain ⟨u, huH, hwu⟩ := hni w (mem_sdiff.mp hw).1
          refine ⟨u, mem_sdiff.mpr ⟨huH, fun huT => hnoedge u huT w hw hwu.symm⟩, hwu⟩
        -- H' has size 3 and every vertex non-isolated, so ∃ u ∈ H' with deg_{H'}(u) ≥ 2
        have hex2' : ∃ u ∈ H', 2 ≤ (H'.filter (G.Adj u)).card := by
          by_contra hall
          push Not at hall
          have hall1 : ∀ u ∈ H', (H'.filter (G.Adj u)).card = 1 := by
            intro u hu
            obtain ⟨w, hw, huw⟩ := hH'ni u hu
            have hpos : 1 ≤ (H'.filter (G.Adj u)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, huw⟩⟩
            have hlt := hall u hu
            omega
          have heven := even_sum_deg G H'
          rw [sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one, hH'3] at heven
          obtain ⟨k, hk⟩ := heven; omega
        obtain ⟨u, huH', hdeg'⟩ := hex2'
        let D' := H' \ H'.filter (G.Adj u)
        have hD'g := guard_of_nhd G huH'
        have hD'1 : D'.card ≤ 1 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hH'3]; omega
        refine ⟨insert x D', ⟨insert_subset hx (hD'g.1.trans sdiff_subset), ?_⟩, ?_⟩
        · intro q hq
          by_cases hqT : ∃ a ∈ q, a ∈ T
          · obtain ⟨a, haq, haT⟩ := hqT
            have hqsubT : q ⊆ T := by
              intro w hwq
              by_contra hwnotT
              have hwH' : w ∈ H' := mem_sdiff.mpr ⟨hq.2.1.1 hwq, hwnotT⟩
              have hne : a ≠ w := fun h => hwnotT (h ▸ haT)
              exact hnoedge a haT w hwH' (hq.2.1.2 haq hwq hne)
            have hTcl : G.IsClique (T : Set V) := by
              intro p hp r hr hpr
              simp only [T, mem_coe, mem_insert, mem_singleton] at hp hr
              rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
              · exact (hpr rfl).elim
              · exact hxy
              · exact hxz
              · exact hxy.symm
              · exact (hpr rfl).elim
              · exact hyz
              · exact hxz.symm
              · exact hyz.symm
              · exact (hpr rfl).elim
            have hxT : x ∈ T := by simp [T]
            exact ⟨x, hq.2.2 ⟨hTH, hTcl⟩ hqsubT hxT, mem_insert_self _ _⟩
          · push Not at hqT
            have hqH' : q ⊆ H' := fun w hw => mem_sdiff.mpr ⟨hq.2.1.1 hw, hqT w hw⟩
            have hqmax' : MaxCliqueIn G H' q :=
              ⟨hq.1, ⟨⟨hqH', hq.2.1.2⟩, fun t ht hqt => hq.2.2 ⟨ht.1.trans sdiff_subset, ht.2⟩ hqt⟩⟩
            obtain ⟨w, hwq, hwD'⟩ := hD'g.2 q hqmax'
            exact ⟨w, hwq, mem_insert_of_mem hwD'⟩
        · have := card_insert_le x D'
          simp only [h6, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (6 : ℕ) ≤ 3 by omega,
            show (6 : ℕ) ≠ 4 by omega, le_refl]
          omega
      · push Not at htri
        obtain ⟨S, hSH, hS3, hSind⟩ := r33_indep_three G H (by omega) htri
        refine ⟨H \ S, guard_of_indep G hSH hSind (fun x hx => hni x (hSH hx)), ?_⟩
        rw [card_sdiff_of_subset hSH, hS3]
        simp only [h6, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (6 : ℕ) ≤ 3 by omega,
          show (6 : ℕ) ≠ 4 by omega, le_refl]
  · -- H.card = 7
    have h7 : H.card = 7 := by omega
    by_cases hex3 : ∃ u ∈ H, 3 ≤ (H.filter (G.Adj u)).card
    · obtain ⟨u, hu, hdeg⟩ := hex3
      refine ⟨H \ H.filter (G.Adj u), guard_of_nhd G hu, ?_⟩
      rw [card_sdiff_of_subset (filter_subset _ _)]
      simp only [h7, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (7 : ℕ) ≤ 3 by omega,
        show (7 : ℕ) ≠ 4 by omega, show ¬ (7 : ℕ) ≤ 6 by omega]
      omega
    · push Not at hex3
      obtain ⟨S, hSH, hS3, hSind⟩ := indep_three_of_maxDeg_le_two G H (by omega)
        (fun u hu => by have := hex3 u hu; omega)
      refine ⟨H \ S, guard_of_indep G hSH hSind (fun x hx => hni x (hSH hx)), ?_⟩
      rw [card_sdiff_of_subset hSH, hS3]
      simp only [h7, OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (7 : ℕ) ≤ 3 by omega,
        show (7 : ℕ) ≠ 4 by omega, show ¬ (7 : ℕ) ≤ 6 by omega]
      omega

private lemma clause3 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (N : Finset (Fin n)) (v : Fin n) (p : ℕ),
      N.card ≤ 10 → v ∈ N → 8 ≤ p → p ≤ (N.filter fun a => ∃ b ∈ N, G.Adj a b).card →
      let k := (N.filter (G.Adj v)).card
      2 ≤ k →
      ∃ D ⊆ (N.erase v).filter (fun z => ¬ G.Adj v z),
        D.card ≤ (if 4 ≤ k then 3 else if 3 ≤ k ∨ 9 ≤ p then 4 else 5) ∧
        ∀ q : Finset (Fin n), q.Nonempty →
          Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
            ∃ z ∈ q, z ∈ D ∨ G.Adj v z := by
  intro n G N v p hN10 hvN hp8 hp_le k hk2
  let M := (N.erase v).filter (fun z => ¬ G.Adj v z)
  let Nv := N.filter (G.Adj v)
  have hMcard : M.card + k + 1 = N.card := by
    have hdisj : Disjoint M Nv := by
      rw [Finset.disjoint_left]
      intro z hzM hzNv
      exact (mem_filter.mp hzM).2 (mem_filter.mp hzNv).2
    have hunion : M ∪ Nv = N.erase v := by
      ext z
      simp only [M, Nv, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨⟨hne, hzN⟩, _⟩ | ⟨hzN, hadj⟩)
        · exact ⟨hne, hzN⟩
        · exact ⟨hadj.ne.symm, hzN⟩
      · rintro ⟨hne, hzN⟩
        by_cases hadj : G.Adj v z
        · exact Or.inr ⟨hzN, hadj⟩
        · exact Or.inl ⟨⟨hne, hzN⟩, hadj⟩
    have h1 := card_union_of_disjoint hdisj
    rw [hunion, card_erase_of_mem hvN] at h1
    have hpos : 1 ≤ N.card := card_pos.mpr ⟨v, hvN⟩
    change M.card + Nv.card + 1 = N.card
    omega
  let M_iso := M.filter (fun u => ¬ ∃ w ∈ N, G.Adj u w)
  let H := M.filter (fun u => ∃ w ∈ M, G.Adj u w)
  have hMN : M ⊆ N := (filter_subset _ _).trans (erase_subset _ _)
  have hdisjMH : Disjoint M_iso H := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨w, hwM, huw⟩ := (mem_filter.mp h2).2
    exact (mem_filter.mp h1).2 ⟨w, hMN hwM, huw⟩
  have hMHsub : M_iso ∪ H ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum_rs : M_iso.card + H.card ≤ 9 - k := by
    have h1 := card_le_card hMHsub
    rw [card_union_of_disjoint hdisjMH] at h1
    omega
  have hr_le : M_iso.card ≤ 10 - p := by
    let N₀ := N.filter (fun a => ∃ b ∈ N, G.Adj a b)
    have hN₀p : p ≤ N₀.card := hp_le
    have hdisj0 : Disjoint M_iso N₀ := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsub0 : M_iso ∪ N₀ ⊆ N := union_subset ((filter_subset _ _).trans hMN) (filter_subset _ _)
    have h1 := card_le_card hsub0
    rw [card_union_of_disjoint hdisj0] at h1
    omega
  have hHni : ∀ x ∈ H, ∃ y ∈ H, G.Adj x y := by
    intro x hx
    obtain ⟨hxM, y, hyM, hxy⟩ := mem_filter.mp hx
    exact ⟨y, mem_filter.mpr ⟨hyM, x, hxM, hxy.symm⟩, hxy⟩
  have hHne1 : H.card ≠ 1 := by
    intro h1
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    rw [hx] at hHni
    obtain ⟨y, hy, hxy⟩ := hHni x (mem_singleton_self x)
    exact G.irrefl ((mem_singleton.mp hy) ▸ hxy)
  obtain ⟨D_H, hDHg, hDHcard⟩ := small_noniso_guard G H hHni (by omega)
  let D := M_iso ∪ D_H
  refine ⟨D, union_subset (filter_subset _ _) (hDHg.1.trans (filter_subset _ _)), ?_, ?_⟩
  · have hDcard : D.card ≤ M_iso.card + D_H.card := card_union_le _ _
    split_ifs at hDHcard ⊢ <;> omega
  · intro q hqne hqmax
    by_cases hhitv : ∃ z ∈ q, G.Adj v z
    · obtain ⟨z, hzq, hvz⟩ := hhitv
      exact ⟨z, hzq, Or.inr hvz⟩
    · push Not at hhitv
      have hvnotq : v ∉ q := by
        intro hvq
        have hNv2 : 2 ≤ Nv.card := hk2
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < Nv.card)
        have hcl : G.IsClique (↑(insert w q) : Set (Fin n)) := by
          rw [coe_insert]
          refine hqmax.1.2.insert (fun z hz _ => ?_)
          have hzv : z = v := by
            by_contra hne
            exact hhitv z hz (hqmax.1.2 hvq hz (Ne.symm hne))
          rw [hzv]
          exact (mem_filter.mp hw).2.symm
        have hwq : w ∈ q := hqmax.2 ⟨insert_subset (mem_filter.mp hw).1 hqmax.1.1, hcl⟩
          (subset_insert _ _) (mem_insert_self _ _)
        exact hhitv w hwq (mem_filter.mp hw).2
      have hqM : q ⊆ M := fun z hz =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hvnotq (h ▸ hz), hqmax.1.1 hz⟩, hhitv z hz⟩
      by_cases hiso : ∃ u ∈ q, u ∈ M_iso
      · obtain ⟨u, huq, huM⟩ := hiso
        exact ⟨u, huq, Or.inl (mem_union_left _ huM)⟩
      · push Not at hiso
        have hq2 : 2 ≤ q.card := by
          by_contra hlt
          have h1 : q.card = 1 := by have := card_pos.mpr hqne; omega
          obtain ⟨u, rfl⟩ := card_eq_one.mp h1
          have huM : u ∈ M := hqM (mem_singleton_self u)
          have hni_u : ∃ w ∈ N, G.Adj u w := by
            by_contra hno
            exact hiso u (mem_singleton_self u) (mem_filter.mpr ⟨huM, hno⟩)
          obtain ⟨w, hwN, huw⟩ := hni_u
          have hcl : G.IsClique (↑(insert w ({u} : Finset (Fin n))) : Set (Fin n)) := by
            rw [coe_insert]
            exact hqmax.1.2.insert (fun z hz _ => (mem_singleton.mp hz) ▸ huw.symm)
          have hwq : w ∈ ({u} : Finset (Fin n)) :=
            hqmax.2 ⟨insert_subset hwN hqmax.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
          exact G.irrefl ((mem_singleton.mp hwq) ▸ huw)
        have hqH : q ⊆ H := by
          intro u huq
          obtain ⟨a, haq, b, hbq, hab⟩ := one_lt_card.mp (by omega : 1 < q.card)
          have hexw : ∃ w ∈ q, u ≠ w := by
            by_cases hua : u = a
            · exact ⟨b, hbq, hua ▸ hab⟩
            · exact ⟨a, haq, hua⟩
          obtain ⟨w, hwq, huw⟩ := hexw
          exact mem_filter.mpr ⟨hqM huq, w, hqM hwq, hqmax.1.2 huq hwq huw⟩
        have hqmaxH : MaxCliqueIn G H q :=
          ⟨hqne, ⟨⟨hqH, hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans ((filter_subset _ _).trans hMN), ht.2⟩ hqt⟩⟩
        obtain ⟨z, hzq, hzDH⟩ := hDHg.2 q hqmaxH
        exact ⟨z, hzq, Or.inl (mem_union_right _ hzDH)⟩

/- ### Section 4: Clause 2 Helpers (Degree ≤ 2 Peeling & Components) -/

private def HitEdges {V : Type} (G R : SimpleGraph V) (L A : Finset V) : Prop :=
  ∀ q : Finset V, q.Nonempty → 2 ≤ q.card →
    Maximal (fun t : Finset V => t ⊆ L ∧ G.IsClique (t : Set V)) q →
    (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private def GoodFQ {V : Type} (G R : SimpleGraph V) (L F Q A : Finset V) : Prop :=
  A ⊆ L ∧ R.IsIndepSet (A : Set V) ∧ (∀ x ∈ F, x ∉ A) ∧ (∀ x ∈ Q, x ∈ A) ∧ HitEdges G R L A

private def SolvableFQ {V : Type} (G R : SimpleGraph V) (L F Q : Finset V) : Prop :=
  ∃ A, GoodFQ G R L F Q A

private lemma solve_le_one_constraint {V : Type} [DecidableEq V] (G R : SimpleGraph V)
    (hRG : R ≤ G) :
    ∀ (m : ℕ) (L F Q : Finset V), L.card = m →
      (∀ x ∈ L, (L.filter (G.Adj x)).card ≤ 2) →
      F ⊆ L → Q ⊆ L → Disjoint F Q →
      (∀ x ∈ F ∪ Q, (L.filter (G.Adj x)).card ≤ 1) →
      (F ∪ Q).card ≤ 1 →
      SolvableFQ G R L F Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L F Q hLm hdeg2 hFL hQL hdisj hdeg1 hFQ1
    -- Helper: peel a vertex v ∈ L with deg_L(v) ≤ 1 and put v IN A (requires F = ∅, Q ⊆ {v})
    have peel_in : ∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 1 → F = ∅ → Q ⊆ {v} →
        SolvableFQ G R L F Q := by
      intro v hvL hvdeg hF0 hQv
      let L' := L.erase v
      have hL'lt : L'.card < m := by rw [← hLm]; exact card_erase_lt_of_mem hvL
      have hdeg2' : ∀ x ∈ L', (L'.filter (G.Adj x)).card ≤ 2 := fun x hx =>
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg2 x (mem_of_mem_erase hx))
      by_cases h0 : (L.filter (G.Adj v)).card = 0
      · obtain ⟨A', hA'sub, hA'ind, _, _, hA'hit⟩ :=
          ih L'.card hL'lt L' ∅ ∅ rfl hdeg2' (empty_subset _) (empty_subset _) (disjoint_empty_left _) (by simp) (by simp)
        refine ⟨insert v A', insert_subset hvL (hA'sub.trans (erase_subset _ _)), ?_, by simp [hF0],
          fun x hx => by rw [mem_singleton.mp (hQv hx)]; exact mem_insert_self _ _, ?_⟩
        · intro x hx y hy hxy hadj
          simp only [mem_coe, mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · have : y ∈ L.filter (G.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase (hA'sub hy), hRG hadj⟩
            rw [card_eq_zero.mp h0] at this; exact notMem_empty y this
          · have : x ∈ L.filter (G.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase (hA'sub hx), hRG hadj.symm⟩
            rw [card_eq_zero.mp h0] at this; exact notMem_empty x this
          · exact hA'ind hx hy hxy hadj
        · intro q hqne hq2 hqmax
          by_cases hvq : v ∈ q
          · exact Or.inl ⟨v, hvq, mem_insert_self _ _⟩
          · have hqL' : q ⊆ L' := fun x hx => mem_erase.mpr ⟨fun h => hvq (h ▸ hx), hqmax.1.1 hx⟩
            have hqmax' : Maximal (fun t : Finset V => t ⊆ L' ∧ G.IsClique (t : Set V)) q :=
              ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (erase_subset _ _), ht.2⟩ hqt⟩
            rcases hA'hit q hqne hq2 hqmax' with ⟨x, hxq, hxA'⟩ | hr
            · exact Or.inl ⟨x, hxq, mem_insert_of_mem hxA'⟩
            · exact Or.inr hr
      · have h1 : (L.filter (G.Adj v)).card = 1 := by omega
        obtain ⟨u, huEq⟩ := card_eq_one.mp h1
        have huMem : u ∈ L.filter (G.Adj v) := huEq ▸ mem_singleton_self u
        have huL : u ∈ L := (mem_filter.mp huMem).1
        have hvu : G.Adj v u := (mem_filter.mp huMem).2
        have huL' : u ∈ L' := mem_erase.mpr ⟨hvu.ne.symm, huL⟩
        have hudeg' : (L'.filter (G.Adj u)).card ≤ 1 := by
          have hv_in : v ∈ L.filter (G.Adj u) := mem_filter.mpr ⟨hvL, hvu.symm⟩
          have heq : L'.filter (G.Adj u) = (L.filter (G.Adj u)).erase v := by
            ext w; simp only [L', mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem hv_in]
          have := hdeg2 u huL; omega
        let F' : Finset V := if R.Adj v u then {u} else ∅
        have hF'L' : F' ⊆ L' := by
          dsimp only [F']; split_ifs
          · exact singleton_subset_iff.mpr huL'
          · exact empty_subset _
        have hF'deg : ∀ x ∈ F' ∪ ∅, (L'.filter (G.Adj x)).card ≤ 1 := by
          intro x hx
          rw [union_empty] at hx
          dsimp only [F'] at hx
          split_ifs at hx
          · rw [mem_singleton.mp hx]; exact hudeg'
          · exact (notMem_empty x hx).elim
        have hF'1 : (F' ∪ ∅).card ≤ 1 := by
          rw [union_empty]; dsimp only [F']; split_ifs <;> simp
        obtain ⟨A', hA'sub, hA'ind, hA'F', _, hA'hit⟩ :=
          ih L'.card hL'lt L' F' ∅ rfl hdeg2' hF'L' (empty_subset _) (disjoint_empty_right _) hF'deg hF'1
        refine ⟨insert v A', insert_subset hvL (hA'sub.trans (erase_subset _ _)), ?_, by simp [hF0],
          fun x hx => by rw [mem_singleton.mp (hQv hx)]; exact mem_insert_self _ _, ?_⟩
        · intro x hx y hy hxy hadj
          simp only [mem_coe, mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · have hyu : y = u := by
              have : y ∈ L.filter (G.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase (hA'sub hy), hRG hadj⟩
              rw [huEq] at this; exact mem_singleton.mp this
            subst hyu
            exact hA'F' y (by simp [F', hadj]) hy
          · have hxu : x = u := by
              have : x ∈ L.filter (G.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase (hA'sub hx), hRG hadj.symm⟩
              rw [huEq] at this; exact mem_singleton.mp this
            subst hxu
            exact hA'F' x (by simp [F', hadj.symm]) hx
          · exact hA'ind hx hy hxy hadj
        · intro q hqne hq2 hqmax
          by_cases hvq : v ∈ q
          · exact Or.inl ⟨v, hvq, mem_insert_self _ _⟩
          · have hqL' : q ⊆ L' := fun x hx => mem_erase.mpr ⟨fun h => hvq (h ▸ hx), hqmax.1.1 hx⟩
            have hqmax' : Maximal (fun t : Finset V => t ⊆ L' ∧ G.IsClique (t : Set V)) q :=
              ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (erase_subset _ _), ht.2⟩ hqt⟩
            rcases hA'hit q hqne hq2 hqmax' with ⟨x, hxq, hxA'⟩ | hr
            · exact Or.inl ⟨x, hxq, mem_insert_of_mem hxA'⟩
            · exact Or.inr hr
    -- Case 1: Q is nonempty
    by_cases hQne : Q.Nonempty
    · obtain ⟨v, hvQ⟩ := hQne
      have hFQeq : F ∪ Q = {v} := eq_singleton_iff_unique_mem.mpr ⟨mem_union_right _ hvQ, fun w hw => by
        by_contra hne
        have h2 : 2 ≤ (F ∪ Q).card := one_lt_card.mpr ⟨v, mem_union_right _ hvQ, w, hw, fun h => hne h.symm⟩
        omega⟩
      have hF0 : F = ∅ := by
        ext w; simp only [notMem_empty, iff_false]
        intro hwF
        have hweq : w = v := mem_singleton.mp (hFQeq ▸ mem_union_left _ hwF)
        exact disjoint_left.mp hdisj hwF (hweq ▸ hvQ)
      have hQv : Q ⊆ {v} := fun w hw => hFQeq ▸ mem_union_right _ hw
      exact peel_in v (hQL hvQ) (hdeg1 v (mem_union_right _ hvQ)) hF0 hQv
    -- Case 2: F is nonempty (and Q = ∅)
    have hQ0 : Q = ∅ := not_nonempty_iff_eq_empty.mp hQne
    by_cases hFne : F.Nonempty
    · obtain ⟨v, hvF⟩ := hFne
      have hFeq : F = {v} := by
        have h1 : F.card ≤ 1 := by rw [hQ0, union_empty] at hFQ1; exact hFQ1
        exact eq_singleton_iff_unique_mem.mpr ⟨hvF, fun w hw => by
          by_contra hne
          have h2 : 2 ≤ F.card := one_lt_card.mpr ⟨v, hvF, w, hw, fun h => hne h.symm⟩
          omega⟩
      have hvL : v ∈ L := hFL hvF
      have hvdeg : (L.filter (G.Adj v)).card ≤ 1 := hdeg1 v (mem_union_left _ hvF)
      let L' := L.erase v
      have hL'lt : L'.card < m := by rw [← hLm]; exact card_erase_lt_of_mem hvL
      have hdeg2' : ∀ x ∈ L', (L'.filter (G.Adj x)).card ≤ 2 := fun x hx =>
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg2 x (mem_of_mem_erase hx))
      by_cases h0 : (L.filter (G.Adj v)).card = 0
      · obtain ⟨A', hA'sub, hA'ind, _, _, hA'hit⟩ :=
          ih L'.card hL'lt L' ∅ ∅ rfl hdeg2' (empty_subset _) (empty_subset _) (disjoint_empty_left _) (by simp) (by simp)
        refine ⟨A', hA'sub.trans (erase_subset _ _), hA'ind,
          fun x hx hxA => by
            have hxv : x = v := mem_singleton.mp (hFeq ▸ hx)
            have hxL' : x ∈ L.erase v := hA'sub hxA
            exact notMem_erase v L (hxv ▸ hxL'),
          by simp [hQ0], ?_⟩
        intro q hqne hq2 hqmax
        have hvnotq : v ∉ q := by
          intro hvq
          obtain ⟨a, haq, b, hbq, hab⟩ := one_lt_card.mp (by omega : 1 < q.card)
          have hexw : ∃ w ∈ q, v ≠ w := if hva : v = a then ⟨b, hbq, hva ▸ hab⟩ else ⟨a, haq, hva⟩
          obtain ⟨w, hwq, hvw⟩ := hexw
          have : w ∈ L.filter (G.Adj v) := mem_filter.mpr ⟨hqmax.1.1 hwq, hqmax.1.2 hvq hwq hvw⟩
          rw [card_eq_zero.mp h0] at this; exact notMem_empty w this
        have hqL' : q ⊆ L' := fun x hx => mem_erase.mpr ⟨fun h => hvnotq (h ▸ hx), hqmax.1.1 hx⟩
        exact hA'hit q hqne hq2 ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (erase_subset _ _), ht.2⟩ hqt⟩
      · have h1 : (L.filter (G.Adj v)).card = 1 := by omega
        obtain ⟨u, huEq⟩ := card_eq_one.mp h1
        have huMem : u ∈ L.filter (G.Adj v) := huEq ▸ mem_singleton_self u
        have huL : u ∈ L := (mem_filter.mp huMem).1
        have hvu : G.Adj v u := (mem_filter.mp huMem).2
        have huL' : u ∈ L' := mem_erase.mpr ⟨hvu.ne.symm, huL⟩
        have hudeg' : (L'.filter (G.Adj u)).card ≤ 1 := by
          have hv_in : v ∈ L.filter (G.Adj u) := mem_filter.mpr ⟨hvL, hvu.symm⟩
          have heq : L'.filter (G.Adj u) = (L.filter (G.Adj u)).erase v := by
            ext w; simp only [L', mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem hv_in]
          have := hdeg2 u huL; omega
        let Q' : Finset V := if R.Adj v u then ∅ else {u}
        have hQ'L' : Q' ⊆ L' := by
          dsimp only [Q']; split_ifs
          · exact empty_subset _
          · exact singleton_subset_iff.mpr huL'
        have hQ'deg : ∀ x ∈ ∅ ∪ Q', (L'.filter (G.Adj x)).card ≤ 1 := by
          intro x hx; rw [empty_union] at hx; dsimp only [Q'] at hx
          split_ifs at hx
          · exact (notMem_empty x hx).elim
          · rw [mem_singleton.mp hx]; exact hudeg'
        have hQ'1 : (∅ ∪ Q').card ≤ 1 := by
          rw [empty_union]; dsimp only [Q']; split_ifs <;> simp
        obtain ⟨A', hA'sub, hA'ind, _, hA'Q', hA'hit⟩ :=
          ih L'.card hL'lt L' ∅ Q' rfl hdeg2' (empty_subset _) hQ'L' (disjoint_empty_left _) hQ'deg hQ'1
        refine ⟨A', hA'sub.trans (erase_subset _ _), hA'ind,
          fun x hx hxA => by
            have hxv : x = v := mem_singleton.mp (hFeq ▸ hx)
            have hxL' : x ∈ L.erase v := hA'sub hxA
            exact notMem_erase v L (hxv ▸ hxL'),
          by simp [hQ0], ?_⟩
        intro q hqne hq2 hqmax
        by_cases hvq : v ∈ q
        · obtain ⟨a, haq, b, hbq, hab⟩ := one_lt_card.mp (by omega : 1 < q.card)
          have hexw : ∃ w ∈ q, v ≠ w := if hva : v = a then ⟨b, hbq, hva ▸ hab⟩ else ⟨a, haq, hva⟩
          obtain ⟨w, hwq, hvw⟩ := hexw
          have hwu : w = u := by
            have : w ∈ L.filter (G.Adj v) := mem_filter.mpr ⟨hqmax.1.1 hwq, hqmax.1.2 hvq hwq hvw⟩
            rw [huEq] at this; exact mem_singleton.mp this
          subst hwu
          by_cases hRvu : R.Adj v w
          · exact Or.inr ⟨v, hvq, w, hwq, hRvu⟩
          · exact Or.inl ⟨w, hwq, hA'Q' w (by simp [Q', hRvu])⟩
        · have hqL' : q ⊆ L' := fun x hx => mem_erase.mpr ⟨fun h => hvq (h ▸ hx), hqmax.1.1 hx⟩
          exact hA'hit q hqne hq2 ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (erase_subset _ _), ht.2⟩ hqt⟩
    -- Case 3: F = ∅ and Q = ∅
    have hF0 : F = ∅ := not_nonempty_iff_eq_empty.mp hFne
    by_cases hL0 : L = ∅
    · refine ⟨∅, empty_subset _, by simp, by simp [hF0], by simp [hQ0], ?_⟩
      intro q hqne _ hqmax
      obtain ⟨x, hx⟩ := hqne
      exact (notMem_empty x (hL0 ▸ hqmax.1.1 hx)).elim
    by_cases hle1 : ∃ v ∈ L, (L.filter (G.Adj v)).card ≤ 1
    · obtain ⟨v, hvL, hvdeg⟩ := hle1
      exact peel_in v hvL hvdeg hF0 (by simp [hQ0])
    push Not at hle1
    have hreg2 : ∀ v ∈ L, (L.filter (G.Adj v)).card = 2 := fun v hv => by
      have := hdeg2 v hv; have := hle1 v hv; omega
    by_cases hnoR : ∀ x ∈ L, ∀ y ∈ L, ¬ R.Adj x y
    · refine ⟨L, Subset.rfl, fun x hx y hy _ => hnoR x hx y hy, by simp [hF0], by simp [hQ0], ?_⟩
      intro q hqne _ hqmax
      obtain ⟨x, hxq⟩ := hqne
      exact Or.inl ⟨x, hxq, hqmax.1.1 hxq⟩
    push Not at hnoR
    obtain ⟨x, hxL, y, hyL, hRxy⟩ := hnoR
    have hyN : y ∈ L.filter (G.Adj x) := mem_filter.mpr ⟨hyL, hRG hRxy⟩
    have herase1 : ((L.filter (G.Adj x)).erase y).card = 1 := by
      rw [card_erase_of_mem hyN, hreg2 x hxL]
    obtain ⟨x', hx'Eq⟩ := card_eq_one.mp herase1
    have hx'Mem : x' ∈ (L.filter (G.Adj x)).erase y := hx'Eq ▸ mem_singleton_self x'
    have hx'ney : x' ≠ y := (mem_erase.mp hx'Mem).1
    have hx'L : x' ∈ L := (mem_filter.mp (mem_erase.mp hx'Mem).2).1
    have hxx' : G.Adj x x' := (mem_filter.mp (mem_erase.mp hx'Mem).2).2
    have hNx : L.filter (G.Adj x) = {y, x'} := by
      ext w
      simp only [mem_insert, mem_singleton]
      by_cases hwy : w = y
      · subst hwy; simp [hyN]
      · constructor
        · intro hw
          have : w ∈ (L.filter (G.Adj x)).erase y := mem_erase.mpr ⟨hwy, hw⟩
          rw [hx'Eq] at this
          exact Or.inr (mem_singleton.mp this)
        · rintro (rfl | rfl)
          · exact (hwy rfl).elim
          · exact (mem_erase.mp hx'Mem).2
    let L' := L.erase x
    have hL'lt : L'.card < m := by rw [← hLm]; exact card_erase_lt_of_mem hxL
    have hdeg2' : ∀ w ∈ L', (L'.filter (G.Adj w)).card ≤ 2 := fun w hw =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg2 w (mem_of_mem_erase hw))
    have hx'L' : x' ∈ L' := mem_erase.mpr ⟨hxx'.ne.symm, hx'L⟩
    have hx'deg' : (L'.filter (G.Adj x')).card ≤ 1 := by
      have hx_in : x ∈ L.filter (G.Adj x') := mem_filter.mpr ⟨hxL, hxx'.symm⟩
      have heq : L'.filter (G.Adj x') = (L.filter (G.Adj x')).erase x := by
        ext w; simp only [L', mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem hx_in, hreg2 x' hx'L]
    let Q' : Finset V := if R.Adj x x' then ∅ else {x'}
    have hQ'L' : Q' ⊆ L' := by
      dsimp only [Q']; split_ifs; exact empty_subset _; exact singleton_subset_iff.mpr hx'L'
    have hQ'deg : ∀ w ∈ ∅ ∪ Q', (L'.filter (G.Adj w)).card ≤ 1 := by
      intro w hw; rw [empty_union] at hw; dsimp only [Q'] at hw
      split_ifs at hw
      · exact (notMem_empty w hw).elim
      · rw [mem_singleton.mp hw]; exact hx'deg'
    have hQ'1 : (∅ ∪ Q').card ≤ 1 := by
      rw [empty_union]; dsimp only [Q']; split_ifs <;> simp
    obtain ⟨A', hA'sub, hA'ind, _, hA'Q', hA'hit⟩ :=
      ih L'.card hL'lt L' ∅ Q' rfl hdeg2' (empty_subset _) hQ'L' (disjoint_empty_left _) hQ'deg hQ'1
    refine ⟨A', hA'sub.trans (erase_subset _ _), hA'ind, by simp [hF0], by simp [hQ0], ?_⟩
    intro q hqne hq2 hqmax
    by_cases hxq : x ∈ q
    · obtain ⟨a, haq, b, hbq, hab⟩ := one_lt_card.mp (by omega : 1 < q.card)
      have hexw : ∃ w ∈ q, x ≠ w := if hxa : x = a then ⟨b, hbq, hxa ▸ hab⟩ else ⟨a, haq, hxa⟩
      obtain ⟨w, hwq, hxw⟩ := hexw
      have hwMem : w ∈ L.filter (G.Adj x) := mem_filter.mpr ⟨hqmax.1.1 hwq, hqmax.1.2 hxq hwq hxw⟩
      rw [hNx] at hwMem
      rcases mem_insert.mp hwMem with rfl | hw'
      · exact Or.inr ⟨x, hxq, w, hwq, hRxy⟩
      · rw [mem_singleton.mp hw'] at hwq
        by_cases hRxx' : R.Adj x x'
        · exact Or.inr ⟨x, hxq, x', hwq, hRxx'⟩
        · exact Or.inl ⟨x', hwq, hA'Q' x' (by simp [Q', hRxx'])⟩
    · have hqL' : q ⊆ L' := fun w hw => mem_erase.mpr ⟨fun h => hxq (h ▸ hw), hqmax.1.1 hw⟩
      exact hA'hit q hqne hq2 ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (erase_subset _ _), ht.2⟩ hqt⟩

/- ### Section 4b: Reachability, Components, and Two-Constraint Lemmas -/

private def AdjIn {V : Type} (G : SimpleGraph V) (L : Finset V) (u v : V) : Prop :=
  u ∈ L ∧ v ∈ L ∧ G.Adj u v

private def ReachIn {V : Type} (G : SimpleGraph V) (L : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (AdjIn G L)

private noncomputable def compIn {V : Type} (G : SimpleGraph V) (L : Finset V) (x : V) : Finset V :=
  L.filter (ReachIn G L x)

private lemma reachIn_symm {V : Type} (G : SimpleGraph V) (L : Finset V) {u v : V}
    (h : ReachIn G L u v) : ReachIn G L v u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, hab.2.2.symm⟩ ih

private lemma reachIn_mono {V : Type} (G : SimpleGraph V) {L₁ L₂ : Finset V} (hsub : L₁ ⊆ L₂)
    {u v : V} (h : ReachIn G L₁ u v) : ReachIn G L₂ u v := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hsub hab.1, hsub hab.2.1, hab.2.2⟩

private lemma compIn_no_edge_out {V : Type} [DecidableEq V] (G : SimpleGraph V) (L : Finset V) (x : V) :
    ∀ u ∈ compIn G L x, ∀ v ∈ L \ compIn G L x, ¬ G.Adj u v := by
  intro u hu v hv huv
  have huL := (mem_filter.mp hu).1
  have hru := (mem_filter.mp hu).2
  have hvL := (mem_sdiff.mp hv).1
  exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvL, hru.tail ⟨huL, hvL, huv⟩⟩)

private lemma compIn_eq_singleton_of_deg0 {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {L : Finset V} {x : V} (hxL : x ∈ L) (h0 : (L.filter (G.Adj x)).card = 0) :
    compIn G L x = {x} := by
  ext z
  simp only [compIn, mem_filter, mem_singleton]
  constructor
  · rintro ⟨_, hr⟩
    cases hr using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ =>
      have : _ ∈ L.filter (G.Adj x) := mem_filter.mpr ⟨hstep.2.1, hstep.2.2⟩
      rw [card_eq_zero.mp h0] at this
      exact (notMem_empty _ this).elim
  · rintro rfl
    exact ⟨hxL, .refl⟩

private lemma compIn_eq_insert_of_deg1 {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {L : Finset V} {x u : V} (hxL : x ∈ L) (huEq : L.filter (G.Adj x) = {u}) :
    compIn G L x = insert x (compIn G (L.erase x) u) := by
  have huMem : u ∈ L.filter (G.Adj x) := huEq ▸ mem_singleton_self u
  have huL : u ∈ L := (mem_filter.mp huMem).1
  have hxu : G.Adj x u := (mem_filter.mp huMem).2
  have huL' : u ∈ L.erase x := mem_erase.mpr ⟨hxu.ne.symm, huL⟩
  ext z
  simp only [compIn, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨hzL, hrz⟩
    have hkey : ∀ w, ReachIn G L x w → w = x ∨ ReachIn G (L.erase x) u w := by
      intro w hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ih =>
        rcases ih with rfl | hru
        · have hbu : b = u := by
            have : b ∈ L.filter (G.Adj a) := mem_filter.mpr ⟨hab.2.1, hab.2.2⟩
            rw [huEq] at this; exact mem_singleton.mp this
          subst hbu
          exact Or.inr .refl
        · by_cases hbx : b = x
          · exact Or.inl hbx
          · have haL' : a ∈ L.erase x := by
              cases hru with
              | refl => exact huL'
              | tail _ hst => exact hst.2.1
            exact Or.inr (hru.tail ⟨haL', mem_erase.mpr ⟨hbx, hab.2.1⟩, hab.2.2⟩)
    rcases hkey z hrz with rfl | hru
    · exact Or.inl rfl
    · by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨⟨hzx, hzL⟩, hru⟩
  · rintro (rfl | ⟨⟨_, hzL⟩, hru⟩)
    · exact ⟨hxL, .refl⟩
    · exact ⟨hzL, Relation.ReflTransGen.head ⟨hxL, huL, hxu⟩ (reachIn_mono G (erase_subset _ _) hru)⟩

private lemma compIn_card_deg_le_one {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (m : ℕ) (L : Finset V) (x : V), L.card = m →
      (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 2) →
      x ∈ L → (L.filter (G.Adj x)).card ≤ 1 →
      ((compIn G L x).filter (fun v => (L.filter (G.Adj v)).card ≤ 1)).card ≤ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L x hLm hdeg2 hxL hxdeg
    by_cases h0 : (L.filter (G.Adj x)).card = 0
    · rw [compIn_eq_singleton_of_deg0 G hxL h0]
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    · have h1 : (L.filter (G.Adj x)).card = 1 := by omega
      obtain ⟨u, huEq⟩ := card_eq_one.mp h1
      have huMem : u ∈ L.filter (G.Adj x) := huEq ▸ mem_singleton_self u
      have huL : u ∈ L := (mem_filter.mp huMem).1
      have hxu : G.Adj x u := (mem_filter.mp huMem).2
      let L' := L.erase x
      have huL' : u ∈ L' := mem_erase.mpr ⟨hxu.ne.symm, huL⟩
      have hL'lt : L'.card < m := by rw [← hLm]; exact card_erase_lt_of_mem hxL
      have hdeg2' : ∀ v ∈ L', (L'.filter (G.Adj v)).card ≤ 2 := fun v hv =>
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg2 v (mem_of_mem_erase hv))
      have hudeg_eq : (L'.filter (G.Adj u)).card + 1 = (L.filter (G.Adj u)).card := by
        have hx_in : x ∈ L.filter (G.Adj u) := mem_filter.mpr ⟨hxL, hxu.symm⟩
        have heq : L'.filter (G.Adj u) = (L.filter (G.Adj u)).erase x := by
          ext w; simp only [L', mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem hx_in]
        have hpos : 1 ≤ (L.filter (G.Adj u)).card := card_pos.mpr ⟨x, hx_in⟩
        omega
      rw [compIn_eq_insert_of_deg1 G hxL huEq]
      by_cases hu1 : (L.filter (G.Adj u)).card ≤ 1
      · have hu0' : (L'.filter (G.Adj u)).card = 0 := by omega
        rw [compIn_eq_singleton_of_deg0 G huL' hu0']
        exact (card_le_card (filter_subset _ _)).trans (card_insert_le _ _) |>.trans (by simp)
      · have hudeg' : (L'.filter (G.Adj u)).card ≤ 1 := by have := hdeg2 u huL; omega
        have hih := ih L'.card hL'lt L' u rfl hdeg2' huL' hudeg'
        let T := (compIn G L' u).filter (fun v => (L'.filter (G.Adj v)).card ≤ 1)
        have hT2 : T.card ≤ 2 := hih
        have huT : u ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨huL', .refl⟩, hudeg'⟩
        have hsub : ((insert x (compIn G L' u)).filter (fun v => (L.filter (G.Adj v)).card ≤ 1)) ⊆
            insert x (T.erase u) := by
          intro v hv
          obtain ⟨hvC, hvdeg⟩ := mem_filter.mp hv
          rcases mem_insert.mp hvC with rfl | hvC'
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hvC', ?_⟩⟩)
            · rintro rfl; omega
            · exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hvdeg
        have hle := card_le_card hsub
        have h2 := card_insert_le x (T.erase u)
        rw [card_erase_of_mem huT] at h2
        have hTpos : 1 ≤ T.card := card_pos.mpr ⟨u, huT⟩
        dsimp only [L'] at hle
        omega

private lemma solve_union_disj {V : Type} [DecidableEq V] (G R : SimpleGraph V) (hRG : R ≤ G)
    {L₁ L₂ F₁ F₂ Q₁ Q₂ A₁ A₂ : Finset V}
    (hdisj : Disjoint L₁ L₂)
    (hnoedge : ∀ u ∈ L₁, ∀ v ∈ L₂, ¬ G.Adj u v)
    (hF₁ : F₁ ⊆ L₁) (hF₂ : F₂ ⊆ L₂)
    (h1 : GoodFQ G R L₁ F₁ Q₁ A₁) (h2 : GoodFQ G R L₂ F₂ Q₂ A₂) :
    GoodFQ G R (L₁ ∪ L₂) (F₁ ∪ F₂) (Q₁ ∪ Q₂) (A₁ ∪ A₂) := by
  refine ⟨union_subset_union h1.1 h2.1, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [mem_coe, mem_union] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · exact h1.2.1 hx1 hy1 hxy hadj
    · exact hnoedge x (h1.1 hx1) y (h2.1 hy2) (hRG hadj)
    · exact hnoedge y (h1.1 hy1) x (h2.1 hx2) (hRG hadj.symm)
    · exact h2.2.1 hx2 hy2 hxy hadj
  · intro x hx hxA
    rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hxA with ha1 | ha2
    · exact h1.2.2.1 x hx1 ha1
    · exact disjoint_left.mp hdisj (hF₁ hx1) (h2.1 ha2)
    · exact disjoint_left.mp hdisj (h1.1 ha1) (hF₂ hx2)
    · exact h2.2.2.1 x hx2 ha2
  · intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · exact mem_union_left _ (h1.2.2.2.1 x hx1)
    · exact mem_union_right _ (h2.2.2.2.1 x hx2)
  · intro q hqne hq2 hqmax
    by_cases hm1 : ∃ u ∈ q, u ∈ L₁
    · obtain ⟨u, huq, hu1⟩ := hm1
      have hqL₁ : q ⊆ L₁ := by
        intro v hvq
        rcases mem_union.mp (hqmax.1.1 hvq) with hv1 | hv2
        · exact hv1
        · have hne : u ≠ v := fun h => disjoint_left.mp hdisj hu1 (h ▸ hv2)
          exact (hnoedge u hu1 v hv2 (hqmax.1.2 huq hvq hne)).elim
      have hqmax1 : Maximal (fun t : Finset V => t ⊆ L₁ ∧ G.IsClique (t : Set V)) q :=
        ⟨⟨hqL₁, hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans subset_union_left, ht.2⟩ hqt⟩
      rcases h1.2.2.2.2 q hqne hq2 hqmax1 with ⟨x, hxq, hxA⟩ | hr
      · exact Or.inl ⟨x, hxq, mem_union_left _ hxA⟩
      · exact Or.inr hr
    · push Not at hm1
      have hqL₂ : q ⊆ L₂ := fun v hv => (mem_union.mp (hqmax.1.1 hv)).resolve_left (hm1 v hv)
      have hqmax2 : Maximal (fun t : Finset V => t ⊆ L₂ ∧ G.IsClique (t : Set V)) q :=
        ⟨⟨hqL₂, hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans subset_union_right, ht.2⟩ hqt⟩
      rcases h2.2.2.2.2 q hqne hq2 hqmax2 with ⟨x, hxq, hxA⟩ | hr
      · exact Or.inl ⟨x, hxq, mem_union_right _ hxA⟩
      · exact Or.inr hr

private lemma solve_two_disjoint_comp {V : Type} [DecidableEq V] (G R : SimpleGraph V) (hRG : R ≤ G)
    {L F Q : Finset V} {x y : V}
    (hdeg2 : ∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 2)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y)
    (hxdeg : (L.filter (G.Adj x)).card ≤ 1) (hydeg : (L.filter (G.Adj y)).card ≤ 1)
    (hdisj : Disjoint F Q) (hFQ : F ∪ Q = {x, y})
    (hnotreach : y ∉ compIn G L x) :
    SolvableFQ G R L F Q := by
  let L₁ := compIn G L x
  let L₂ := L \ L₁
  have hL₁sub : L₁ ⊆ L := filter_subset _ _
  have hunion : L₁ ∪ L₂ = L := union_sdiff_of_subset hL₁sub
  have hdisjL : Disjoint L₁ L₂ := disjoint_sdiff
  have hx1 : x ∈ L₁ := mem_filter.mpr ⟨hxL, .refl⟩
  have hy2 : y ∈ L₂ := mem_sdiff.mpr ⟨hyL, hnotreach⟩
  have hFsub : F ⊆ L := by
    intro w hw
    have : w ∈ ({x, y} : Finset V) := hFQ ▸ mem_union_left _ hw
    rcases mem_insert.mp this with rfl | h; exact hxL; rw [mem_singleton.mp h]; exact hyL
  have hQsub : Q ⊆ L := by
    intro w hw
    have : w ∈ ({x, y} : Finset V) := hFQ ▸ mem_union_right _ hw
    rcases mem_insert.mp this with rfl | h; exact hxL; rw [mem_singleton.mp h]; exact hyL
  let F₁ := F ∩ L₁; let Q₁ := Q ∩ L₁
  let F₂ := F ∩ L₂; let Q₂ := Q ∩ L₂
  have hFQ1_sub : F₁ ∪ Q₁ ⊆ {x} := by
    intro w hw
    have hwL₁ : w ∈ L₁ := by
      rcases mem_union.mp hw with h | h; exact (mem_inter.mp h).2; exact (mem_inter.mp h).2
    have hwxy : w ∈ ({x, y} : Finset V) := by
      rw [← hFQ]
      rcases mem_union.mp hw with h | h
      · exact mem_union_left _ (mem_inter.mp h).1
      · exact mem_union_right _ (mem_inter.mp h).1
    rcases mem_insert.mp hwxy with rfl | hwy
    · exact mem_singleton_self _
    · exact (hnotreach ((mem_singleton.mp hwy) ▸ hwL₁)).elim
  have hFQ2_sub : F₂ ∪ Q₂ ⊆ {y} := by
    intro w hw
    have hwL₂ : w ∈ L₂ := by
      rcases mem_union.mp hw with h | h; exact (mem_inter.mp h).2; exact (mem_inter.mp h).2
    have hwxy : w ∈ ({x, y} : Finset V) := by
      rw [← hFQ]
      rcases mem_union.mp hw with h | h
      · exact mem_union_left _ (mem_inter.mp h).1
      · exact mem_union_right _ (mem_inter.mp h).1
    rcases mem_insert.mp hwxy with rfl | hwy
    · exact ((mem_sdiff.mp hwL₂).2 hx1).elim
    · exact hwy
  obtain ⟨A₁, hA₁⟩ := solve_le_one_constraint G R hRG L₁.card L₁ F₁ Q₁ rfl
    (fun v hv => (card_le_card (filter_subset_filter _ hL₁sub)).trans (hdeg2 v (hL₁sub hv)))
    inter_subset_right inter_subset_right
    (hdisj.mono inter_subset_left inter_subset_left)
    (fun v hv => by
      have hvx : v = x := mem_singleton.mp (hFQ1_sub hv)
      rw [hvx]; exact (card_le_card (filter_subset_filter _ hL₁sub)).trans hxdeg)
    ((card_le_card hFQ1_sub).trans (by simp))
  obtain ⟨A₂, hA₂⟩ := solve_le_one_constraint G R hRG L₂.card L₂ F₂ Q₂ rfl
    (fun v hv => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg2 v (sdiff_subset hv)))
    inter_subset_right inter_subset_right
    (hdisj.mono inter_subset_left inter_subset_left)
    (fun v hv => by
      have hvy : v = y := mem_singleton.mp (hFQ2_sub hv)
      rw [hvy]; exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans hydeg)
    ((card_le_card hFQ2_sub).trans (by simp))
  have hFsplit : F₁ ∪ F₂ = F := by
    rw [← inter_union_distrib_left, hunion, inter_eq_left.mpr hFsub]
  have hQsplit : Q₁ ∪ Q₂ = Q := by
    rw [← inter_union_distrib_left, hunion, inter_eq_left.mpr hQsub]
  refine ⟨A₁ ∪ A₂, ?_⟩
  have hg := solve_union_disj G R hRG hdisjL (compIn_no_edge_out G L x)
    inter_subset_right inter_subset_right hA₁ hA₂
  rwa [hunion, hFsplit, hQsplit] at hg

private lemma solve_two_same_short {V : Type} [DecidableEq V] (G R : SimpleGraph V) (hRG : R ≤ G)
    {L : Finset V} {x y : V}
    (hdeg2 : ∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 2)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hxdeg : (L.filter (G.Adj x)).card ≤ 1)
    (hreach : y ∈ compIn G L x) (hC3 : (compIn G L x).card ≤ 3) :
    SolvableFQ G R L {x, y} ∅ ∧ SolvableFQ G R L ∅ {x, y} := by
  let C := compIn G L x
  let L₂ := L \ C
  have hCL : C ⊆ L := filter_subset _ _
  have hunion : C ∪ L₂ = L := union_sdiff_of_subset hCL
  have hdisjC : Disjoint C L₂ := disjoint_sdiff
  have hxdeg1 : (L.filter (G.Adj x)).card = 1 := by
    by_contra hne1
    have h0 : (L.filter (G.Adj x)).card = 0 := by omega
    have := compIn_eq_singleton_of_deg0 G hxL h0
    rw [this] at hreach
    exact hxy (mem_singleton.mp hreach).symm
  obtain ⟨m, hmEq⟩ := card_eq_one.mp hxdeg1
  have hmMem : m ∈ L.filter (G.Adj x) := hmEq ▸ mem_singleton_self m
  have hmL : m ∈ L := (mem_filter.mp hmMem).1
  have hxm : G.Adj x m := (mem_filter.mp hmMem).2
  have hmC : m ∈ C := mem_filter.mpr ⟨hmL, Relation.ReflTransGen.single ⟨hxL, hmL, hxm⟩⟩
  have hmy : m ≠ y := fun h => hna (h ▸ hxm)
  have hxC : x ∈ C := mem_filter.mpr ⟨hxL, .refl⟩
  have hsubC : ({x, m, y} : Finset V) ⊆ C := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3eq : ({x, m, y} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxm.ne, hxy]), card_pair hmy]
  have hC3' : C.card ≤ 3 := hC3
  have hCeq : C = {x, m, y} := (eq_of_subset_of_card_le hsubC (by omega)).symm
  obtain ⟨A₂, hA₂⟩ := solve_le_one_constraint G R hRG L₂.card L₂ ∅ ∅ rfl
    (fun v hv => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg2 v (sdiff_subset hv)))
    (empty_subset _) (empty_subset _) (disjoint_empty_left _) (by simp) (by simp)
  have hxyC : ({x, y} : Finset V) ⊆ C := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw; exact hxC; rw [mem_singleton.mp hw]; exact hreach
  constructor
  · -- SolvableFQ G R L {x, y} ∅ using {m} on C
    have hmGood : GoodFQ G R C {x, y} ∅ {m} := by
      refine ⟨singleton_subset_iff.mpr hmC, by simp [SimpleGraph.IsIndepSet], ?_, by simp, ?_⟩
      · intro w hw hwm
        rw [mem_singleton.mp hwm] at hw
        rcases mem_insert.mp hw with h1 | h2
        · exact hxm.ne h1.symm
        · exact hmy (mem_singleton.mp h2)
      · intro q _ hq2 hqmax
        by_contra hno
        push Not at hno
        have hmnotq : m ∉ q := fun hm => hno.1 m hm (mem_singleton_self m)
        have hqsub : q ⊆ {x, y} := by
          intro w hw
          have hwC : w ∈ ({x, m, y} : Finset V) := hCeq ▸ hqmax.1.1 hw
          simp only [mem_insert, mem_singleton] at hwC ⊢
          rcases hwC with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hmnotq hw).elim
          · exact Or.inr rfl
        have hcard2 := card_le_card hqsub
        rw [card_pair hxy] at hcard2
        have hqeq : q = {x, y} := eq_of_subset_of_card_le hqsub (by rw [card_pair hxy]; omega)
        exact hna (hqmax.1.2 (hqeq ▸ mem_insert_self x {y}) (hqeq ▸ mem_insert_of_mem (mem_singleton_self y)) hxy)
    refine ⟨{m} ∪ A₂, ?_⟩
    have hg := solve_union_disj G R hRG hdisjC (compIn_no_edge_out G L x) hxyC (empty_subset _) hmGood hA₂
    simpa [hunion] using hg
  · -- SolvableFQ G R L ∅ {x, y} using {x, y} on C
    have hxyGood : GoodFQ G R C ∅ {x, y} {x, y} := by
      refine ⟨hxyC, ?_, by simp, fun w hw => hw, ?_⟩
      · intro a ha b hb hab hadj
        simp only [mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hna (hRG hadj)
        · exact hna (hRG hadj.symm)
        · exact hab rfl
      · intro q _ hq2 hqmax
        obtain ⟨a, haq, b, hbq, hab⟩ := one_lt_card.mp (by omega : 1 < q.card)
        have haC : a ∈ ({x, m, y} : Finset V) := hCeq ▸ hqmax.1.1 haq
        have hbC : b ∈ ({x, m, y} : Finset V) := hCeq ▸ hqmax.1.1 hbq
        simp only [mem_insert, mem_singleton] at haC hbC
        rcases haC with rfl | rfl | rfl
        · exact Or.inl ⟨a, haq, mem_insert_self _ _⟩
        · rcases hbC with rfl | rfl | rfl
          · exact Or.inl ⟨b, hbq, mem_insert_self _ _⟩
          · exact (hab rfl).elim
          · exact Or.inl ⟨b, hbq, mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Or.inl ⟨a, haq, mem_insert_of_mem (mem_singleton_self _)⟩
    refine ⟨{x, y} ∪ A₂, ?_⟩
    have hg := solve_union_disj G R hRG hdisjC (compIn_no_edge_out G L x) (empty_subset _) (empty_subset _) hxyGood hA₂
    simpa [hunion] using hg

/- ### Section 4c: Clause 2 Main Assembly -/

private def Unblocked {V : Type} (G R : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ A ⊆ W, R.IsIndepSet (A : Set V) ∧
    ∀ q : Finset V, q.Nonempty →
      Maximal (fun t : Finset V => t ⊆ W ∧ G.IsClique (t : Set V)) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private lemma unblocked_of_clique_U2 {n : ℕ} (G R : SimpleGraph (Fin n)) (hRG : R ≤ G)
    (W : Finset (Fin n))
    (hcl : G.IsClique ((W.filter (fun a => 2 ≤ (W.filter (G.Adj a)).card) : Finset (Fin n)) : Set (Fin n))) :
    Unblocked G R W := by
  let K := W.filter (fun a => 2 ≤ (W.filter (G.Adj a)).card)
  let L := W \ K
  have hKsub : K ⊆ W := filter_subset _ _
  have hLdeg : ∀ v ∈ L, (W.filter (G.Adj v)).card ≤ 1 := by
    intro v hv
    have hvW := (mem_sdiff.mp hv).1
    have hvnotK := (mem_sdiff.mp hv).2
    by_contra hgt
    exact hvnotK (mem_filter.mpr ⟨hvW, by omega⟩)
  let A_L_base := L.filter (fun z => ∀ z' ∈ L, G.Adj z z' → z < z')
  -- Subcase 1: K = ∅ or K has an R-edge
  by_cases hKR : K = ∅ ∨ ∃ a ∈ K, ∃ b ∈ K, R.Adj a b
  · refine ⟨A_L_base, (filter_subset _ _).trans sdiff_subset, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      have hxL := (mem_filter.mp hx).1
      have hyL := (mem_filter.mp hy).1
      have h1 := (mem_filter.mp hx).2 y hyL (hRG hadj)
      have h2 := (mem_filter.mp hy).2 x hxL (hRG hadj.symm)
      exact lt_asymm h1 h2
    · intro q hqne hqmax
      by_cases hqK : q ⊆ K
      · rcases hKR with hK0 | ⟨a, haK, b, hbK, hRab⟩
        · obtain ⟨x, hx⟩ := hqne
          exact (notMem_empty x (hK0 ▸ hqK hx)).elim
        · have haq : a ∈ q := hqmax.2 ⟨hKsub, hcl⟩ hqK haK
          have hbq : b ∈ q := hqmax.2 ⟨hKsub, hcl⟩ hqK hbK
          exact Or.inr ⟨a, haq, b, hbq, hRab⟩
      · have hexL : ∃ z ∈ q, z ∈ L := by
          by_contra hall; push Not at hall
          apply hqK; intro z hz
          by_contra hzK; exact hall z hz (mem_sdiff.mpr ⟨hqmax.1.1 hz, hzK⟩)
        obtain ⟨z, hzq, hzL⟩ := hexL
        by_cases hzA : z ∈ A_L_base
        · exact Or.inl ⟨z, hzq, hzA⟩
        · have hnot : ¬ ∀ z' ∈ L, G.Adj z z' → z < z' := fun h => hzA (mem_filter.mpr ⟨hzL, h⟩)
          push Not at hnot
          obtain ⟨z', hz'L, hzz', hle⟩ := hnot
          have hlt : z' < z := lt_of_le_of_ne hle hzz'.ne.symm
          have hz'W : z' ∈ W := (mem_sdiff.mp hz'L).1
          have hz_uniq : ∀ w ∈ W, G.Adj z w → w = z' := by
            intro w hw hzw
            by_contra hne
            have h2 : 2 ≤ (W.filter (G.Adj z)).card :=
              one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z', mem_filter.mpr ⟨hz'W, hzz'⟩, hne⟩
            have := hLdeg z hzL; omega
          have hz'_uniq : ∀ w ∈ W, G.Adj z' w → w = z := by
            intro w hw hzw
            by_contra hne
            have h2 : 2 ≤ (W.filter (G.Adj z')).card :=
              one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z, mem_filter.mpr ⟨(mem_sdiff.mp hzL).1, hzz'.symm⟩, hne⟩
            have := hLdeg z' hz'L; omega
          have hz'q : z' ∈ q := by
            have hcl' : G.IsClique (↑(insert z' q) : Set (Fin n)) := by
              rw [coe_insert]
              refine hqmax.1.2.insert (fun w hw hne => ?_)
              have hwz : w = z := by
                by_contra hwnez
                have := hz_uniq w (hqmax.1.1 hw) (hqmax.1.2 hzq hw (fun h => hwnez h.symm))
                exact hne this.symm
              rw [hwz]; exact hzz'.symm
            exact hqmax.2 ⟨insert_subset hz'W hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _)
          refine Or.inl ⟨z', hz'q, mem_filter.mpr ⟨hz'L, fun w hwL hz'w => ?_⟩⟩
          rw [hz'_uniq w (mem_sdiff.mp hwL).1 hz'w]
          exact hlt
  · -- Subcase 2: K is nonempty and has no R-edge
    push Not at hKR
    obtain ⟨x₀, hx₀K⟩ := hKR.1
    let A := insert x₀ (A_L_base.filter (fun z => ¬ G.Adj x₀ z))
    refine ⟨A, insert_subset (hKsub hx₀K) ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)), ?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [A, mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp hy).2 (hRG hadj)
      · exact (mem_filter.mp hx).2 (hRG hadj.symm)
      · have hxB := (mem_filter.mp hx).1
        have hyB := (mem_filter.mp hy).1
        exact lt_asymm ((mem_filter.mp hxB).2 y (mem_filter.mp hyB).1 (hRG hadj))
                       ((mem_filter.mp hyB).2 x (mem_filter.mp hxB).1 (hRG hadj.symm))
    · intro q hqne hqmax
      by_cases hqK : q ⊆ K
      · exact Or.inl ⟨x₀, hqmax.2 ⟨hKsub, hcl⟩ hqK hx₀K, mem_insert_self _ _⟩
      · have hexL : ∃ z ∈ q, z ∈ L := by
          by_contra hall; push Not at hall
          apply hqK; intro z hz
          by_contra hzK; exact hall z hz (mem_sdiff.mpr ⟨hqmax.1.1 hz, hzK⟩)
        obtain ⟨z, hzq, hzL⟩ := hexL
        by_cases hx₀q : x₀ ∈ q
        · exact Or.inl ⟨x₀, hx₀q, mem_insert_self _ _⟩
        · by_cases hzx₀ : G.Adj x₀ z
          · -- z has deg_W ≤ 1 and is adjacent to x₀, so its unique neighbor in W is x₀, hence q = {z} impossible, so x₀ ∈ q
            have hz_uniq : ∀ w ∈ W, G.Adj z w → w = x₀ := by
              intro w hw hzw
              by_contra hne
              have h2 : 2 ≤ (W.filter (G.Adj z)).card :=
                one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, x₀, mem_filter.mpr ⟨hKsub hx₀K, hzx₀.symm⟩, hne⟩
              have := hLdeg z hzL; omega
            have hcl' : G.IsClique (↑(insert x₀ q) : Set (Fin n)) := by
              rw [coe_insert]
              refine hqmax.1.2.insert (fun w hw hne => ?_)
              have hwz : w = z := by
                by_contra hwnez
                exact hne (hz_uniq w (hqmax.1.1 hw) (hqmax.1.2 hzq hw (fun h => hwnez h.symm))).symm
              rw [hwz]; exact hzx₀
            exact (hx₀q (hqmax.2 ⟨insert_subset (hKsub hx₀K) hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _))).elim
          · by_cases hzB : z ∈ A_L_base
            · exact Or.inl ⟨z, hzq, mem_insert_of_mem (mem_filter.mpr ⟨hzB, hzx₀⟩)⟩
            · have hnot : ¬ ∀ z' ∈ L, G.Adj z z' → z < z' := fun h => hzB (mem_filter.mpr ⟨hzL, h⟩)
              push Not at hnot
              obtain ⟨z', hz'L, hzz', hle⟩ := hnot
              have hlt : z' < z := lt_of_le_of_ne hle hzz'.ne.symm
              have hz'W : z' ∈ W := (mem_sdiff.mp hz'L).1
              have hz_uniq : ∀ w ∈ W, G.Adj z w → w = z' := by
                intro w hw hzw; by_contra hne
                have h2 : 2 ≤ (W.filter (G.Adj z)).card :=
                  one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z', mem_filter.mpr ⟨hz'W, hzz'⟩, hne⟩
                have := hLdeg z hzL; omega
              have hz'_uniq : ∀ w ∈ W, G.Adj z' w → w = z := by
                intro w hw hzw; by_contra hne
                have h2 : 2 ≤ (W.filter (G.Adj z')).card :=
                  one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z, mem_filter.mpr ⟨(mem_sdiff.mp hzL).1, hzz'.symm⟩, hne⟩
                have := hLdeg z' hz'L; omega
              have hz'q : z' ∈ q := by
                have hcl' : G.IsClique (↑(insert z' q) : Set (Fin n)) := by
                  rw [coe_insert]
                  refine hqmax.1.2.insert (fun w hw hne => ?_)
                  have hwz : w = z := by
                    by_contra hwnez
                    exact hne (hz_uniq w (hqmax.1.1 hw) (hqmax.1.2 hzq hw (fun h => hwnez h.symm))).symm
                  rw [hwz]; exact hzz'.symm
                exact hqmax.2 ⟨insert_subset hz'W hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _)
              have hnox₀z' : ¬ G.Adj x₀ z' := fun h => by
                have := hz'_uniq x₀ (hKsub hx₀K) h.symm
                exact (mem_sdiff.mp hzL).2 (this ▸ hx₀K)
              refine Or.inl ⟨z', hz'q, mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hz'L, fun w hwL hz'w => ?_⟩, hnox₀z'⟩)⟩
              rw [hz'_uniq w (mem_sdiff.mp hwL).1 hz'w]; exact hlt

private lemma unblocked_of_dominating_U2 {n : ℕ} (G R : SimpleGraph (Fin n)) (hRG : R ≤ G)
    (W : Finset (Fin n)) (u : Fin n) (huW : u ∈ W)
    (hdom : ∀ y ∈ W, 2 ≤ (W.filter (G.Adj y)).card → y ≠ u → G.Adj u y) :
    Unblocked G R W := by
  let L := W.filter (fun z => (W.filter (G.Adj z)).card ≤ 1)
  have hLsub : L ⊆ W := filter_subset _ _
  have hLdeg : ∀ z ∈ L, (W.filter (G.Adj z)).card ≤ 1 := fun z hz => (mem_filter.mp hz).2
  let A := insert u (L.filter (fun z => ¬ G.Adj u z ∧ ∀ z' ∈ L, G.Adj z z' → z < z'))
  refine ⟨A, insert_subset huW ((filter_subset _ _).trans hLsub), ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [A, mem_coe, mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp hy).2.1 (hRG hadj)
    · exact (mem_filter.mp hx).2.1 (hRG hadj.symm)
    · exact lt_asymm ((mem_filter.mp hx).2.2 y (mem_filter.mp hy).1 (hRG hadj))
                     ((mem_filter.mp hy).2.2 x (mem_filter.mp hx).1 (hRG hadj.symm))
  · intro q _ hqmax
    by_cases huq : u ∈ q
    · exact Or.inl ⟨u, huq, mem_insert_self _ _⟩
    · have hexz : ∃ z ∈ q, ¬ G.Adj u z := by
        by_contra hall; push Not at hall
        have hcl : G.IsClique (↑(insert u q) : Set (Fin n)) := by
          rw [coe_insert]
          exact hqmax.1.2.insert (fun w hw _ => hall w hw)
        exact huq (hqmax.2 ⟨insert_subset huW hqmax.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _))
      obtain ⟨z, hzq, huz⟩ := hexz
      have hzW : z ∈ W := hqmax.1.1 hzq
      have hzneu : z ≠ u := fun h => huq (h ▸ hzq)
      have hzL : z ∈ L := mem_filter.mpr ⟨hzW, by
        by_contra hgt; exact huz (hdom z hzW (by omega) hzneu)⟩
      by_cases hzmin : ∀ z' ∈ L, G.Adj z z' → z < z'
      · exact Or.inl ⟨z, hzq, mem_insert_of_mem (mem_filter.mpr ⟨hzL, huz, hzmin⟩)⟩
      · push Not at hzmin
        obtain ⟨z', hz'L, hzz', hle⟩ := hzmin
        have hlt : z' < z := lt_of_le_of_ne hle hzz'.ne.symm
        have hz'W : z' ∈ W := (mem_filter.mp hz'L).1
        have hz_uniq : ∀ w ∈ W, G.Adj z w → w = z' := by
          intro w hw hzw; by_contra hne
          have h2 : 2 ≤ (W.filter (G.Adj z)).card :=
            one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z', mem_filter.mpr ⟨hz'W, hzz'⟩, hne⟩
          have := hLdeg z hzL; omega
        have hz'_uniq : ∀ w ∈ W, G.Adj z' w → w = z := by
          intro w hw hzw; by_contra hne
          have h2 : 2 ≤ (W.filter (G.Adj z')).card :=
            one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hw, hzw⟩, z, mem_filter.mpr ⟨hzW, hzz'.symm⟩, hne⟩
          have := hLdeg z' hz'L; omega
        have hz'q : z' ∈ q := by
          have hcl' : G.IsClique (↑(insert z' q) : Set (Fin n)) := by
            rw [coe_insert]
            refine hqmax.1.2.insert (fun w hw hne => ?_)
            have hwz : w = z := by
              by_contra hwnez
              exact hne (hz_uniq w (hqmax.1.1 hw) (hqmax.1.2 hzq hw (fun h => hwnez h.symm))).symm
            rw [hwz]; exact hzz'.symm
          exact hqmax.2 ⟨insert_subset hz'W hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _)
        have huz' : ¬ G.Adj u z' := fun h => hzneu (hz'_uniq u huW h.symm).symm
        refine Or.inl ⟨z', hz'q, mem_insert_of_mem (mem_filter.mpr ⟨hz'L, huz', fun w hwL hz'w => ?_⟩)⟩
        rw [hz'_uniq w (mem_filter.mp hwL).1 hz'w]; exact hlt

private noncomputable def nonIso {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun a => ∃ b ∈ W, G.Adj a b)

private lemma extend_from_clique {n : ℕ} (G R : SimpleGraph (Fin n)) (hRG : R ≤ G)
    (W K S_K A_L : Finset (Fin n))
    (hKW : K ⊆ W) (hKcl : G.IsClique (K : Set (Fin n)))
    (hKdeg : ∀ x ∈ K, 1 ≤ (W.filter (G.Adj x)).card)
    (hLdeg2 : ∀ v ∈ W \ K, (W.filter (G.Adj v)).card ≤ 2)
    (hSKsub : S_K ⊆ K) (hSKind : R.IsIndepSet (S_K : Set (Fin n)))
    (hKhit : 2 ≤ K.card → (∃ x ∈ K, x ∈ S_K) ∨ (∃ x ∈ K, ∃ y ∈ K, R.Adj x y))
    (hL2hit : ∀ v ∈ nonIso G W \ K,
      2 ≤ (K.filter (G.Adj v)).card → ∃ x ∈ K, G.Adj x v ∧ x ∈ S_K)
    (hAL : let L := nonIso G W \ K
           let L₁ := L.filter (fun v => (K.filter (G.Adj v)).card ≤ 1)
           GoodFQ G R L₁
             (L₁.filter (fun v => ∃ x ∈ S_K, R.Adj x v))
             (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v))
             A_L) :
    Unblocked G R W := by
  let W₀ := nonIso G W
  let L := W₀ \ K
  let L₁ := L.filter (fun v => (K.filter (G.Adj v)).card ≤ 1)
  have hKW₀ : K ⊆ W₀ := fun x hx => by
    obtain ⟨w, hw⟩ := card_pos.mp (by have := hKdeg x hx; omega : 0 < (W.filter (G.Adj x)).card)
    exact mem_filter.mpr ⟨hKW hx, w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
  have hL₁sub : L₁ ⊆ W₀ := (filter_subset _ _).trans sdiff_subset
  have hALsub : A_L ⊆ L₁ := hAL.1
  let A := (W \ W₀) ∪ S_K ∪ A_L
  have hAW : A ⊆ W := union_subset (union_subset sdiff_subset (hSKsub.trans hKW)) (hALsub.trans (hL₁sub.trans (filter_subset _ _)))
  refine ⟨A, hAW, ?_, ?_⟩
  · -- R-independence
    intro x hx y hy hxy hadj
    have hnoiso : ∀ a ∈ W \ W₀, ∀ b ∈ W, ¬ G.Adj a b := fun a ha b hb hab =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, b, hb, hab⟩)
    simp only [A, mem_coe, mem_union] at hx hy
    rcases hx with (hx0 | hxK) | hxL <;> rcases hy with (hy0 | hyK) | hyL
    · exact hnoiso x hx0 y (mem_sdiff.mp hy0).1 (hRG hadj)
    · exact hnoiso x hx0 y (hKW (hSKsub hyK)) (hRG hadj)
    · exact hnoiso x hx0 y ((filter_subset _ _) (hL₁sub (hALsub hyL))) (hRG hadj)
    · exact hnoiso y hy0 x (hKW (hSKsub hxK)) (hRG hadj.symm)
    · exact hSKind hxK hyK hxy hadj
    · exact hAL.2.2.1 y (mem_filter.mpr ⟨hALsub hyL, x, hxK, hadj⟩) hyL
    · exact hnoiso y hy0 x ((filter_subset _ _) (hL₁sub (hALsub hxL))) (hRG hadj.symm)
    · exact hAL.2.2.1 x (mem_filter.mpr ⟨hALsub hxL, y, hyK, hadj.symm⟩) hxL
    · exact hAL.2.1 hxL hyL hxy hadj
  · -- Hitting every nonempty maximal clique q of G[W]
    intro q hqne hqmax
    by_cases hiso : ∃ z ∈ q, z ∈ W \ W₀
    · obtain ⟨z, hzq, hz0⟩ := hiso
      exact Or.inl ⟨z, hzq, mem_union_left _ (mem_union_left _ hz0)⟩
    push Not at hiso
    have hqW₀ : q ⊆ W₀ := fun z hz => by
      by_contra hz0; exact hiso z hz (mem_sdiff.mpr ⟨hqmax.1.1 hz, hz0⟩)
    have hq2 : 2 ≤ q.card := by
      by_contra hlt
      have h1 : q.card = 1 := by have := card_pos.mpr hqne; omega
      obtain ⟨z, rfl⟩ := card_eq_one.mp h1
      obtain ⟨_, w, hwW, hzw⟩ := mem_filter.mp (hqW₀ (mem_singleton_self z))
      have hcl : G.IsClique (↑(insert w ({z} : Finset (Fin n))) : Set (Fin n)) := by
        rw [coe_insert]; exact hqmax.1.2.insert (fun u hu _ => (mem_singleton.mp hu) ▸ hzw.symm)
      have hwq : w ∈ ({z} : Finset (Fin n)) := hqmax.2 ⟨insert_subset hwW hqmax.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
      exact G.irrefl ((mem_singleton.mp hwq) ▸ hzw)
    by_cases hqK : q ⊆ K
    · have hK2 : 2 ≤ K.card := hq2.trans (card_le_card hqK)
      rcases hKhit hK2 with ⟨x, hxK, hxSK⟩ | ⟨x, hxK, y, hyK, hRxy⟩
      · exact Or.inl ⟨x, hqmax.2 ⟨hKW, hKcl⟩ hqK hxK, mem_union_left _ (mem_union_right _ hxSK)⟩
      · exact Or.inr ⟨x, hqmax.2 ⟨hKW, hKcl⟩ hqK hxK, y, hqmax.2 ⟨hKW, hKcl⟩ hqK hyK, hRxy⟩
    · have hexL : ∃ v ∈ q, v ∈ L := by
        by_contra hall; push Not at hall
        apply hqK; intro v hv
        by_contra hvK; exact hall v hv (mem_sdiff.mpr ⟨hqW₀ hv, hvK⟩)
      obtain ⟨v, hvq, hvL⟩ := hexL
      by_cases hvL2 : ∃ w ∈ q, w ∈ L ∧ 2 ≤ (K.filter (G.Adj w)).card
      · obtain ⟨w, hwq, hwL, hw2⟩ := hvL2
        obtain ⟨x, hxK, hxw, hxSK⟩ := hL2hit w hwL hw2
        -- w has deg_W ≤ 2 and ≥ 2 neighbors in K, so all neighbors of w in W lie in K!
        have hw_nhd_K : ∀ z ∈ W, G.Adj w z → z ∈ K := by
          intro z hzW hwz
          by_contra hznotK
          have hsub : insert z (K.filter (G.Adj w)) ⊆ W.filter (G.Adj w) :=
            insert_subset (mem_filter.mpr ⟨hzW, hwz⟩) (filter_subset_filter _ hKW)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (fun h => hznotK (mem_filter.mp h).1)] at hc
          have := hLdeg2 w (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hwL).1).1, (mem_sdiff.mp hwL).2⟩)
          omega
        have hcl' : G.IsClique (↑(insert x q) : Set (Fin n)) := by
          rw [coe_insert]
          refine hqmax.1.2.insert (fun z hz hne => ?_)
          by_cases hzw : z = w
          · rw [hzw]; exact hxw
          · exact hKcl hxK (hw_nhd_K z (hqmax.1.1 hz) (hqmax.1.2 hwq hz (fun h => hzw h.symm))) hne
        have hxq : x ∈ q := hqmax.2 ⟨insert_subset (hKW hxK) hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _)
        exact Or.inl ⟨x, hxq, mem_union_left _ (mem_union_right _ hxSK)⟩
      · push Not at hvL2
        by_cases hmeetK : ∃ x ∈ q, x ∈ K
        · obtain ⟨x, hxq, hxK⟩ := hmeetK
          have hvL₁ : v ∈ L₁ := mem_filter.mpr ⟨hvL, by have := hvL2 v hvq hvL; omega⟩
          have hxv : G.Adj x v := hqmax.1.2 hxq hvq (fun h => (mem_sdiff.mp hvL).2 (h ▸ hxK))
          by_cases hxSK : x ∈ S_K
          · exact Or.inl ⟨x, hxq, mem_union_left _ (mem_union_right _ hxSK)⟩
          · by_cases hRxv : R.Adj x v
            · exact Or.inr ⟨x, hxq, v, hvq, hRxv⟩
            · have hvQ : v ∈ L₁.filter (fun w => ∃ y ∈ K \ S_K, G.Adj y w ∧ ¬ R.Adj y w) :=
                mem_filter.mpr ⟨hvL₁, x, mem_sdiff.mpr ⟨hxK, hxSK⟩, hxv, hRxv⟩
              exact Or.inl ⟨v, hvq, mem_union_right _ (hAL.2.2.2.1 v hvQ)⟩
        · push Not at hmeetK
          have hqL₁ : q ⊆ L₁ := fun w hw =>
            have hwL : w ∈ L := mem_sdiff.mpr ⟨hqW₀ hw, hmeetK w hw⟩
            mem_filter.mpr ⟨hwL, by have := hvL2 w hw hwL; omega⟩
          have hqmax1 : Maximal (fun t : Finset (Fin n) => t ⊆ L₁ ∧ G.IsClique (t : Set (Fin n))) q :=
            ⟨⟨hqL₁, hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (hL₁sub.trans (filter_subset _ _)), ht.2⟩ hqt⟩
          rcases hAL.2.2.2.2 q hqne hq2 hqmax1 with ⟨x, hxq, hxA⟩ | hr
          · exact Or.inl ⟨x, hxq, mem_union_right _ hxA⟩
          · exact Or.inr hr

-- Helper for Case 2/3 when two adjacent vertices u₁, u₂ ∈ L₁ are both adjacent to the same vertex a ∈ K
private lemma extend_k2_tri_edge {n : ℕ} (G R : SimpleGraph (Fin n)) (hRG : R ≤ G)
    (W K : Finset (Fin n)) (a b u₁ u₂ : (Fin n)) (hKeq : K = {a, b})
    (hKW : K ⊆ W) (hab : G.Adj a b)
    (hLdeg2 : ∀ v ∈ W \ K, (W.filter (G.Adj v)).card ≤ 2)
    (hu₁L : u₁ ∈ nonIso G W \ K)
    (hu₂L : u₂ ∈ nonIso G W \ K)
    (hau₁ : G.Adj a u₁) (hau₂ : G.Adj a u₂) (hu₁u₂ : G.Adj u₁ u₂)
    (hnoOtherA : ∀ v ∈ nonIso G W \ K,
      G.Adj a v → v = u₁ ∨ v = u₂)
    (hb_all : (∀ v ∈ nonIso G W \ K, G.Adj b v → R.Adj b v) ∨
              (R.Adj a b ∧ ∀ v ∈ nonIso G W \ K, G.Adj b v → ¬ R.Adj b v)) :
    Unblocked G R W := by
  subst hKeq
  let W₀ := nonIso G W
  let K : Finset (Fin n) := {a, b}
  let L := W₀ \ K
  have hKcl : G.IsClique (K : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [K, mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hxy rfl).elim
  have haW : a ∈ W := hKW (mem_insert_self _ _)
  have hbW : b ∈ W := hKW (mem_insert_of_mem (mem_singleton_self _))
  have hu₁W : u₁ ∈ W := (mem_filter.mp (mem_sdiff.mp hu₁L).1).1
  have hu₂W : u₂ ∈ W := (mem_filter.mp (mem_sdiff.mp hu₂L).1).1
  -- No vertex of {u₁, u₂} has any neighbor in W outside {a, u₁, u₂}
  have hu₁_nhd : ∀ w ∈ W, G.Adj u₁ w → w = a ∨ w = u₂ := by
    intro w hw hwu
    by_contra hnot; push Not at hnot
    have hsub : ({w, a, u₂} : Finset (Fin n)) ⊆ W.filter (G.Adj u₁) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hw, hwu⟩
      · exact mem_filter.mpr ⟨haW, hau₁.symm⟩
      · exact mem_filter.mpr ⟨hu₂W, hu₁u₂⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnot.1, hnot.2]), card_pair hau₂.ne] at hc
    have := hLdeg2 u₁ (mem_sdiff.mpr ⟨hu₁W, (mem_sdiff.mp hu₁L).2⟩); omega
  have hu₂_nhd : ∀ w ∈ W, G.Adj u₂ w → w = a ∨ w = u₁ := by
    intro w hw hwu
    by_contra hnot; push Not at hnot
    have hsub : ({w, a, u₁} : Finset (Fin n)) ⊆ W.filter (G.Adj u₂) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hw, hwu⟩
      · exact mem_filter.mpr ⟨haW, hau₂.symm⟩
      · exact mem_filter.mpr ⟨hu₁W, hu₁u₂.symm⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnot.1, hnot.2]), card_pair hau₁.ne] at hc
    have := hLdeg2 u₂ (mem_sdiff.mpr ⟨hu₂W, (mem_sdiff.mp hu₂L).2⟩); omega
  let L' := L \ {u₁, u₂}
  have hL'deg : ∀ v ∈ L', (L'.filter (G.Adj v)).card ≤ 2 := fun v hv =>
    (card_le_card (filter_subset_filter _ (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))))).trans
      (hLdeg2 v (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩))
  obtain ⟨A', hA'⟩ := solve_le_one_constraint G R hRG L'.card L' ∅ ∅ rfl hL'deg
    (empty_subset _) (empty_subset _) (disjoint_empty_left _) (by simp) (by simp)
  have hA'subW : A' ⊆ W := hA'.1.trans (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _)))
  have hno_A'_a : ∀ v ∈ A', ¬ G.Adj a v := fun v hv hav => by
    have hvL' := hA'.1 hv
    rcases hnoOtherA v (mem_sdiff.mp hvL').1 hav with rfl | rfl
    · exact (mem_sdiff.mp hvL').2 (mem_insert_self _ _)
    · exact (mem_sdiff.mp hvL').2 (mem_insert_of_mem (mem_singleton_self _))
  have hno_A'_u : ∀ v ∈ A', ¬ G.Adj u₁ v ∧ ¬ G.Adj u₂ v := fun v hv => by
    have hvL' := hA'.1 hv
    have hvW := hA'subW hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hu₁_nhd v hvW h with rfl | rfl
      · exact (mem_sdiff.mp (mem_sdiff.mp hvL').1).2 (mem_insert_self _ _)
      · exact (mem_sdiff.mp hvL').2 (mem_insert_of_mem (mem_singleton_self _))
    · rcases hu₂_nhd v hvW h with rfl | rfl
      · exact (mem_sdiff.mp (mem_sdiff.mp hvL').1).2 (mem_insert_self _ _)
      · exact (mem_sdiff.mp hvL').2 (mem_insert_self _ _)
  have hno_b_u : ¬ G.Adj b u₁ ∧ ¬ G.Adj b u₂ := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hu₁_nhd b hbW h.symm with h1 | h2
      · exact hab.ne h1.symm
      · exact (mem_sdiff.mp hu₂L).2 (h2 ▸ mem_insert_of_mem (mem_singleton_self _))
    · rcases hu₂_nhd b hbW h.symm with h1 | h2
      · exact hab.ne h1.symm
      · exact (mem_sdiff.mp hu₁L).2 (h2 ▸ mem_insert_of_mem (mem_singleton_self _))
  have hnoiso : ∀ x ∈ W \ W₀, ∀ y ∈ W, ¬ G.Adj x y := fun x hx y hy hxy =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, y, hy, hxy⟩)
  rcases hb_all with hbR | ⟨hRab, hbNR⟩
  · -- Subcase A: b's edges to L are all R-edges; take A = (W \ W₀) ∪ {a} ∪ A'
    let A := (W \ W₀) ∪ {a} ∪ A'
    refine ⟨A, union_subset (union_subset sdiff_subset (singleton_subset_iff.mpr haW)) hA'subW, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [A, mem_coe, mem_union, mem_singleton] at hx hy
      rcases hx with (hx0 | rfl) | hx' <;> rcases hy with (hy0 | rfl) | hy'
      · exact hnoiso x hx0 y (mem_sdiff.mp hy0).1 (hRG hadj)
      · exact hnoiso x hx0 y haW (hRG hadj)
      · exact hnoiso x hx0 y (hA'subW hy') (hRG hadj)
      · exact hnoiso y hy0 x haW (hRG hadj.symm)
      · exact hxy rfl
      · exact hno_A'_a y hy' (hRG hadj)
      · exact hnoiso y hy0 x (hA'subW hx') (hRG hadj.symm)
      · exact hno_A'_a x hx' (hRG hadj.symm)
      · exact hA'.2.1 hx' hy' hxy hadj
    · intro q hqne hqmax
      by_cases hiso : ∃ z ∈ q, z ∈ W \ W₀
      · obtain ⟨z, hzq, hz0⟩ := hiso
        exact Or.inl ⟨z, hzq, mem_union_left _ (mem_union_left _ hz0)⟩
      push Not at hiso
      have hqW₀ : q ⊆ W₀ := fun z hz => by
        by_contra hz0; exact hiso z hz (mem_sdiff.mpr ⟨hqmax.1.1 hz, hz0⟩)
      have hq2 : 2 ≤ q.card := by
        by_contra hlt
        have h1 : q.card = 1 := by have := card_pos.mpr hqne; omega
        obtain ⟨z, rfl⟩ := card_eq_one.mp h1
        obtain ⟨_, w, hwW, hzw⟩ := mem_filter.mp (hqW₀ (mem_singleton_self z))
        have hcl : G.IsClique (↑(insert w ({z} : Finset (Fin n))) : Set (Fin n)) := by
          rw [coe_insert]; exact hqmax.1.2.insert (fun p hp _ => (mem_singleton.mp hp) ▸ hzw.symm)
        have hwq : w ∈ ({z} : Finset (Fin n)) := hqmax.2 ⟨insert_subset hwW hqmax.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
        exact G.irrefl ((mem_singleton.mp hwq) ▸ hzw)
      by_cases haq : a ∈ q
      · exact Or.inl ⟨a, haq, mem_union_left _ (mem_union_right _ (mem_singleton_self _))⟩
      by_cases huq : u₁ ∈ q ∨ u₂ ∈ q
      · -- q meets {u₁, u₂}; since their only neighbors are in {a, u₁, u₂}, q ⊆ {u₁, u₂}, so insert a q is larger, contradiction!
        exfalso
        have hqsub : q ⊆ {u₁, u₂} := by
          intro w hw
          rcases huq with h1 | h2
          · by_cases hw1 : w = u₁
            · exact hw1 ▸ mem_insert_self _ _
            · rcases hu₁_nhd w (hqmax.1.1 hw) (hqmax.1.2 h1 hw (fun h => hw1 h.symm)) with rfl | rfl
              · exact (haq hw).elim
              · exact mem_insert_of_mem (mem_singleton_self _)
          · by_cases hw2 : w = u₂
            · exact hw2 ▸ mem_insert_of_mem (mem_singleton_self _)
            · rcases hu₂_nhd w (hqmax.1.1 hw) (hqmax.1.2 h2 hw (fun h => hw2 h.symm)) with rfl | rfl
              · exact (haq hw).elim
              · exact mem_insert_self _ _
        have hcl' : G.IsClique (↑(insert a q) : Set (Fin n)) := by
          rw [coe_insert]
          refine hqmax.1.2.insert (fun w hw _ => ?_)
          rcases mem_insert.mp (hqsub hw) with rfl | hw2
          · exact hau₁
          · rw [mem_singleton.mp hw2]; exact hau₂
        exact haq (hqmax.2 ⟨insert_subset haW hqmax.1.1, hcl'⟩ (subset_insert _ _) (mem_insert_self _ _))
      push Not at huq
      by_cases hbq : b ∈ q
      · obtain ⟨w, hwq, hbw⟩ : ∃ w ∈ q, b ≠ w := by
          obtain ⟨p, hp, r, hr, hpr⟩ := one_lt_card.mp (by omega : 1 < q.card)
          exact if hbp : b = p then ⟨r, hr, hbp ▸ hpr⟩ else ⟨p, hp, hbp⟩
        have hwL : w ∈ L := mem_sdiff.mpr ⟨hqW₀ hwq, fun hwK => by
          rcases mem_insert.mp hwK with rfl | hw'
          · exact haq hwq
          · exact hbw (mem_singleton.mp hw').symm⟩
        exact Or.inr ⟨b, hbq, w, hwq, hbR w hwL (hqmax.1.2 hbq hwq hbw)⟩
      · have hqL' : q ⊆ L' := fun w hw =>
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqW₀ hw, fun hwK => by
            rcases mem_insert.mp hwK with rfl | hw'; exact haq hw; exact hbq (mem_singleton.mp hw' ▸ hw)⟩,
            fun hwu => by rcases mem_insert.mp hwu with rfl | hw'; exact huq.1 hw; exact huq.2 (mem_singleton.mp hw' ▸ hw)⟩
        have hqmax' : Maximal (fun t : Finset (Fin n) => t ⊆ L' ∧ G.IsClique (t : Set (Fin n))) q :=
          ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))), ht.2⟩ hqt⟩
        rcases hA'.2.2.2.2 q hqne hq2 hqmax' with ⟨x, hxq, hxA'⟩ | hr
        · exact Or.inl ⟨x, hxq, mem_union_right _ hxA'⟩
        · exact Or.inr hr
  · -- Subcase B: R.Adj a b and b's edges to L are all non-R; take A = (W \ W₀) ∪ {b} ∪ (if R.Adj u₁ u₂ ∨ R.Adj a u₁ ∨ R.Adj a u₂ then ∅ else {u₁}) ∪ A'
    let U : Finset (Fin n) := if R.Adj u₁ u₂ ∨ R.Adj a u₁ ∨ R.Adj a u₂ then ∅ else {u₁}
    have hUW : U ⊆ W := by dsimp only [U]; split_ifs; exact empty_subset _; exact singleton_subset_iff.mpr hu₁W
    let A := (W \ W₀) ∪ {b} ∪ U ∪ A'
    -- Wait: b might have R-edge to A'? No! hbNR says b has NO R-edges to L!
    refine ⟨A, union_subset (union_subset (union_subset sdiff_subset (singleton_subset_iff.mpr hbW)) hUW) hA'subW, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [A, mem_coe, mem_union, mem_singleton] at hx hy
      have hUmem : ∀ z ∈ U, z = u₁ := fun z hz => by
        dsimp only [U] at hz; split_ifs at hz; exact (notMem_empty z hz).elim; exact mem_singleton.mp hz
      rcases hx with ((hx0 | rfl) | hxU) | hx' <;> rcases hy with ((hy0 | rfl) | hyU) | hy'
      · exact hnoiso x hx0 y (mem_sdiff.mp hy0).1 (hRG hadj)
      · exact hnoiso x hx0 y hbW (hRG hadj)
      · exact hnoiso x hx0 y (hUW hyU) (hRG hadj)
      · exact hnoiso x hx0 y (hA'subW hy') (hRG hadj)
      · exact hnoiso y hy0 x hbW (hRG hadj.symm)
      · exact hxy rfl
      · rw [hUmem y hyU] at hadj; exact hno_b_u.1 (hRG hadj)
      · exact hbNR y (mem_sdiff.mp (hA'.1 hy')).1 (hRG hadj) hadj
      · exact hnoiso y hy0 x (hUW hxU) (hRG hadj.symm)
      · rw [hUmem x hxU] at hadj; exact hno_b_u.1 (hRG hadj.symm)
      · exact hxy ((hUmem x hxU).trans (hUmem y hyU).symm)
      · rw [hUmem x hxU] at hadj; exact (hno_A'_u y hy').1 (hRG hadj)
      · exact hnoiso y hy0 x (hA'subW hx') (hRG hadj.symm)
      · exact hbNR x (mem_sdiff.mp (hA'.1 hx')).1 (hRG hadj.symm) hadj.symm
      · rw [hUmem y hyU] at hadj; exact (hno_A'_u x hx').1 (hRG hadj.symm)
      · exact hA'.2.1 hx' hy' hxy hadj
    · intro q hqne hqmax
      by_cases hiso : ∃ z ∈ q, z ∈ W \ W₀
      · obtain ⟨z, hzq, hz0⟩ := hiso
        exact Or.inl ⟨z, hzq, mem_union_left _ (mem_union_left _ (mem_union_left _ hz0))⟩
      push Not at hiso
      have hqW₀ : q ⊆ W₀ := fun z hz => by
        by_contra hz0; exact hiso z hz (mem_sdiff.mpr ⟨hqmax.1.1 hz, hz0⟩)
      have hq2 : 2 ≤ q.card := by
        by_contra hlt
        have h1 : q.card = 1 := by have := card_pos.mpr hqne; omega
        obtain ⟨z, rfl⟩ := card_eq_one.mp h1
        obtain ⟨_, w, hwW, hzw⟩ := mem_filter.mp (hqW₀ (mem_singleton_self z))
        have hcl : G.IsClique (↑(insert w ({z} : Finset (Fin n))) : Set (Fin n)) := by
          rw [coe_insert]; exact hqmax.1.2.insert (fun p hp _ => (mem_singleton.mp hp) ▸ hzw.symm)
        have hwq : w ∈ ({z} : Finset (Fin n)) := hqmax.2 ⟨insert_subset hwW hqmax.1.1, hcl⟩ (subset_insert _ _) (mem_insert_self _ _)
        exact G.irrefl ((mem_singleton.mp hwq) ▸ hzw)
      by_cases hbq : b ∈ q
      · exact Or.inl ⟨b, hbq, mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))⟩
      by_cases htriq : a ∈ q ∨ u₁ ∈ q ∨ u₂ ∈ q
      · -- Since b ∉ q and a's only other neighbors in W are u₁, u₂ (and u₁, u₂'s only neighbors are in {a, u₁, u₂}), q = {a, u₁, u₂}!
        have hqsub : q ⊆ {a, u₁, u₂} := by
          intro w hw
          rcases htriq with haq | h1 | h2
          · by_cases hwa : w = a
            · exact hwa ▸ mem_insert_self _ _
            · have hwL : w ∈ L := mem_sdiff.mpr ⟨hqW₀ hw, fun hwK => by
                rcases mem_insert.mp hwK with rfl | hw'; exact hwa rfl; exact hbq (mem_singleton.mp hw' ▸ hw)⟩
              rcases hnoOtherA w hwL (hqmax.1.2 haq hw (fun h => hwa h.symm)) with rfl | rfl
              · exact mem_insert_of_mem (mem_insert_self _ _)
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · by_cases hw1 : w = u₁
            · exact hw1 ▸ mem_insert_of_mem (mem_insert_self _ _)
            · rcases hu₁_nhd w (hqmax.1.1 hw) (hqmax.1.2 h1 hw (fun h => hw1 h.symm)) with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · by_cases hw2 : w = u₂
            · exact hw2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · rcases hu₂_nhd w (hqmax.1.1 hw) (hqmax.1.2 h2 hw (fun h => hw2 h.symm)) with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert_self _ _)
        have htriCl : G.IsClique (({a, u₁, u₂} : Finset (Fin n)) : Set (Fin n)) := by
          intro p hp r hr hpr
          simp only [mem_coe, mem_insert, mem_singleton] at hp hr
          rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
          · exact (hpr rfl).elim
          · exact hau₁
          · exact hau₂
          · exact hau₁.symm
          · exact (hpr rfl).elim
          · exact hu₁u₂
          · exact hau₂.symm
          · exact hu₁u₂.symm
          · exact (hpr rfl).elim
        have htriSub : ({a, u₁, u₂} : Finset (Fin n)) ⊆ W := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have haq' : a ∈ q := hqmax.2 ⟨htriSub, htriCl⟩ hqsub (mem_insert_self _ _)
        have hu₁q' : u₁ ∈ q := hqmax.2 ⟨htriSub, htriCl⟩ hqsub (mem_insert_of_mem (mem_insert_self _ _))
        have hu₂q' : u₂ ∈ q := hqmax.2 ⟨htriSub, htriCl⟩ hqsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        by_cases hRtri : R.Adj u₁ u₂ ∨ R.Adj a u₁ ∨ R.Adj a u₂
        · rcases hRtri with h1 | h2 | h3
          · exact Or.inr ⟨u₁, hu₁q', u₂, hu₂q', h1⟩
          · exact Or.inr ⟨a, haq', u₁, hu₁q', h2⟩
          · exact Or.inr ⟨a, haq', u₂, hu₂q', h3⟩
        · exact Or.inl ⟨u₁, hu₁q', mem_union_left _ (mem_union_right _ (by simp [U, hRtri]))⟩
      · push Not at htriq
        have hqL' : q ⊆ L' := fun w hw =>
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqW₀ hw, fun hwK => by
            rcases mem_insert.mp hwK with rfl | hw'; exact htriq.1 hw; exact hbq (mem_singleton.mp hw' ▸ hw)⟩,
            fun hwu => by rcases mem_insert.mp hwu with rfl | hw'; exact htriq.2.1 hw; exact htriq.2.2 (mem_singleton.mp hw' ▸ hw)⟩
        have hqmax' : Maximal (fun t : Finset (Fin n) => t ⊆ L' ∧ G.IsClique (t : Set (Fin n))) q :=
          ⟨⟨hqL', hqmax.1.2⟩, fun t ht hqt => hqmax.2 ⟨ht.1.trans (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))), ht.2⟩ hqt⟩
        rcases hA'.2.2.2.2 q hqne hq2 hqmax' with ⟨x, hxq, hxA'⟩ | hr
        · exact Or.inl ⟨x, hxq, mem_union_right _ hxA'⟩
        · exact Or.inr hr

private lemma clause2 :
    ∀ (n : ℕ) (G R : SimpleGraph (Fin n)) (W N : Finset (Fin n)),
      W ⊆ N → N.card ≤ 10 → R ≤ G → R.CliqueFree 3 →
      (¬ ∃ A ⊆ W, R.IsIndepSet (A : Set (Fin n)) ∧
        ∀ q : Finset (Fin n), q.Nonempty →
          Maximal (fun t : Finset (Fin n) => t ⊆ W ∧ G.IsClique (t : Set (Fin n))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
      let p := (N.filter fun a => ∃ b ∈ N, G.Adj a b).card
      let k := fun a => (N.filter (G.Adj a)).card
      let cost := fun a => if 4 ≤ k a then 3 else if 3 ≤ k a ∨ 9 ≤ p then 4 else 5
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y ∧ 2 ≤ k x ∧ 2 ≤ k y ∧
        cost x + cost y ≤ 8 := by
  intro n G R W N hWN hN10 hRG hRtf hblocked p k cost
  by_contra hno
  push Not at hno
  have hnotU : ¬ Unblocked G R W := hblocked
  have hdegW_le_k : ∀ a, (W.filter (G.Adj a)).card ≤ k a := fun a =>
    card_le_card (filter_subset_filter _ hWN)
  -- Case A: 9 ≤ p (then cost a ≤ 4 for all a, so U₂ is a clique!)
  by_cases hp9 : 9 ≤ p
  · apply hnotU
    apply unblocked_of_clique_U2 G R hRG W
    intro x hx y hy hxy
    by_contra hna
    have hxW := (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    have hkx : 2 ≤ k x := (mem_filter.mp hx).2.trans (hdegW_le_k x)
    have hky : 2 ≤ k y := (mem_filter.mp hy).2.trans (hdegW_le_k y)
    have hc := hno x hxW y hyW hxy hna hkx hky
    have hcx : cost x ≤ 4 := by dsimp only [cost]; split_ifs <;> omega
    have hcy : cost y ≤ 4 := by dsimp only [cost]; split_ifs <;> omega
    omega
  -- Now p ≤ 8
  have hp8 : p ≤ 8 := by omega
  -- Case B: ∃ u ∈ W with 4 ≤ k u (then u dominates all deg_W ≥ 2 vertices!)
  by_cases hU4 : ∃ u ∈ W, 4 ≤ k u
  · obtain ⟨u, huW, hku4⟩ := hU4
    apply hnotU
    apply unblocked_of_dominating_U2 G R hRG W u huW
    intro y hyW hy2 hyu
    by_contra hna
    have hky : 2 ≤ k y := hy2.trans (hdegW_le_k y)
    have hc := hno u huW y hyW hyu.symm hna (by omega) hky
    have hcu : cost u = 3 := by dsimp only [cost]; rw [if_pos hku4]
    have hcy : cost y ≤ 5 := by dsimp only [cost]; split_ifs <;> omega
    omega
  push Not at hU4
  have hk3 : ∀ a ∈ W, k a ≤ 3 := fun a ha => by have := hU4 a ha; omega
  have hdegW3 : ∀ a ∈ W, (W.filter (G.Adj a)).card ≤ 3 := fun a ha => (hdegW_le_k a).trans (hk3 a ha)
  -- Define K = vertices of W with deg_W = 3
  let K := W.filter (fun a => 3 ≤ (W.filter (G.Adj a)).card)
  have hKW : K ⊆ W := filter_subset _ _
  have hKcl : G.IsClique (K : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hna
    have hxW := (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    have hkx : 3 ≤ k x := (mem_filter.mp hx).2.trans (hdegW_le_k x)
    have hky : 3 ≤ k y := (mem_filter.mp hy).2.trans (hdegW_le_k y)
    have hc := hno x hxW y hyW hxy hna (by omega) (by omega)
    have hcx : cost x ≤ 4 := by dsimp only [cost]; split_ifs <;> omega
    have hcy : cost y ≤ 4 := by dsimp only [cost]; split_ifs <;> omega
    omega
  have hKdeg3 : ∀ x ∈ K, (W.filter (G.Adj x)).card = 3 := fun x hx => by
    have := (mem_filter.mp hx).2; have := hdegW3 x (hKW hx); omega
  have hKdeg1 : ∀ x ∈ K, 1 ≤ (W.filter (G.Adj x)).card := fun x hx => by have := hKdeg3 x hx; omega
  have hLdeg2 : ∀ v ∈ W \ K, (W.filter (G.Adj v)).card ≤ 2 := fun v hv => by
    by_contra hgt; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩)
  have hKle4 : K.card ≤ 4 := by
    by_contra hgt
    obtain ⟨x, hxK⟩ := card_pos.mp (by omega : 0 < K.card)
    have hsub : K.erase x ⊆ W.filter (G.Adj x) := fun y hy =>
      mem_filter.mpr ⟨hKW (mem_of_mem_erase hy), hKcl hxK (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hxK, hKdeg3 x hxK] at hc
    omega
  let W₀ := nonIso G W
  have hW₀le8 : W₀.card ≤ 8 := by
    have hsub : W₀ ⊆ N.filter (fun a => ∃ b ∈ N, G.Adj a b) := fun a ha => by
      obtain ⟨haW, b, hbW, hab⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hWN haW, b, hWN hbW, hab⟩
    exact (card_le_card hsub).trans hp8
  let L := W₀ \ K
  let L₁ := L.filter (fun v => (K.filter (G.Adj v)).card ≤ 1)
  have hL₁deg2 : ∀ v ∈ L₁, (L₁.filter (G.Adj v)).card ≤ 2 := fun v hv =>
    (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans (sdiff_subset.trans (filter_subset _ _))))).trans
      (hLdeg2 v (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1, (mem_sdiff.mp (mem_filter.mp hv).1).2⟩))
  -- Any v ∈ L₁ adjacent to K has deg_{L₁}(v) ≤ 1
  have hL₁_bdry_deg1 : ∀ v ∈ L₁, (∃ x ∈ K, G.Adj x v) → (L₁.filter (G.Adj v)).card ≤ 1 := by
    intro v hv ⟨x, hxK, hxv⟩
    have hvL := (mem_filter.mp hv).1
    have hvW : v ∈ W := (mem_filter.mp (mem_sdiff.mp hvL).1).1
    have hsub : insert x (L₁.filter (G.Adj v)) ⊆ W.filter (G.Adj v) :=
      insert_subset (mem_filter.mpr ⟨hKW hxK, hxv.symm⟩)
        (filter_subset_filter _ ((filter_subset _ _).trans (sdiff_subset.trans (filter_subset _ _))))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hxK)] at hc
    exact Nat.le_of_succ_le_succ (hc.trans (hLdeg2 v (mem_sdiff.mpr ⟨hvW, (mem_sdiff.mp hvL).2⟩)))
  -- Helper: given S_K ⊆ K, build F and Q on L₁, verify Disjoint and bdry deg ≤ 1
  have hFQ_disj : ∀ S_K ⊆ K,
      Disjoint (L₁.filter (fun v => ∃ x ∈ S_K, R.Adj x v))
               (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v)) := by
    intro S_K hSK
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨hvL₁, x, hxSK, hRxv⟩ := mem_filter.mp h1
    obtain ⟨_, y, hyKS, hyv, _⟩ := mem_filter.mp h2
    have hxy : x ≠ y := fun h => (mem_sdiff.mp hyKS).2 (h ▸ hxSK)
    have h2K : 2 ≤ (K.filter (G.Adj v)).card :=
      one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hSK hxSK, (hRG hRxv).symm⟩,
                       y, mem_filter.mpr ⟨(mem_sdiff.mp hyKS).1, hyv.symm⟩, hxy⟩
    have := (mem_filter.mp hvL₁).2; omega
  have try_SK_le1 : ∀ S_K ⊆ K, R.IsIndepSet (S_K : Set (Fin n)) →
      (2 ≤ K.card → (∃ x ∈ K, x ∈ S_K) ∨ (∃ x ∈ K, ∃ y ∈ K, R.Adj x y)) →
      (∀ v ∈ L, 2 ≤ (K.filter (G.Adj v)).card → ∃ x ∈ K, G.Adj x v ∧ x ∈ S_K) →
      ((L₁.filter (fun v => ∃ x ∈ S_K, R.Adj x v)) ∪
       (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v))).card ≤ 1 → False := by
    intro S_K hSK hSKind hKhit hL2hit hFQ1
    let F := L₁.filter (fun v => ∃ x ∈ S_K, R.Adj x v)
    let Q := L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v)
    have hdeg1 : ∀ v ∈ F ∪ Q, (L₁.filter (G.Adj v)).card ≤ 1 := by
      intro v hv
      rcases mem_union.mp hv with hF | hQ
      · obtain ⟨hvL₁, x, hxSK, hRxv⟩ := mem_filter.mp hF
        exact hL₁_bdry_deg1 v hvL₁ ⟨x, hSK hxSK, hRG hRxv⟩
      · obtain ⟨hvL₁, x, hxKS, hxv, _⟩ := mem_filter.mp hQ
        exact hL₁_bdry_deg1 v hvL₁ ⟨x, (mem_sdiff.mp hxKS).1, hxv⟩
    obtain ⟨A_L, hAL⟩ := solve_le_one_constraint G R hRG L₁.card L₁ F Q rfl
      hL₁deg2 (filter_subset _ _) (filter_subset _ _) (hFQ_disj S_K hSK) hdeg1 hFQ1
    exact hnotU (extend_from_clique G R hRG W K S_K A_L hKW hKcl hKdeg1 hLdeg2 hSK hSKind hKhit
      (fun v hv h2 => hL2hit v hv h2) hAL)
  -- Now split on K.card ∈ {0, 1, 2, 3, 4}
  by_cases hK0 : K.card = 0
  · have hKemp : K = ∅ := card_eq_zero.mp hK0
    exact try_SK_le1 ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet])
      (by omega) (fun v _ h2 => by simp [hKemp] at h2) (by simp [hKemp])
  by_cases hK1 : K.card = 1
  · obtain ⟨a, hKa⟩ := card_eq_one.mp hK1
    have hL2no : ∀ v ∈ L, ¬ 2 ≤ (K.filter (G.Adj v)).card := fun v _ h2 => by
      have := card_le_card (filter_subset (G.Adj v) K); omega
    let NR := L₁.filter (R.Adj a)
    let NNR := L₁.filter (fun v => G.Adj a v ∧ ¬ R.Adj a v)
    have hdisjRN : Disjoint NR NNR := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hsum3 : NR.card + NNR.card ≤ 3 := by
      rw [← card_union_of_disjoint hdisjRN]
      have hsub : NR ∪ NNR ⊆ W.filter (G.Adj a) := by
        intro v hv
        rcases mem_union.mp hv with h1 | h2
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).1).1).1, hRG (mem_filter.mp h1).2⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).1).1).1, (mem_filter.mp h2).2.1⟩
      exact (card_le_card hsub).trans (by have := hKdeg3 a (hKa ▸ mem_singleton_self a); omega)
    by_cases hNR1 : NR.card ≤ 1
    · refine try_SK_le1 {a} (by rw [hKa]) (by simp [SimpleGraph.IsIndepSet]) (by omega)
        (fun v hv h2 => (hL2no v hv h2).elim) ?_
      have heq : (L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v)) = NR := by
        ext v; simp [hKa, NR]
      rw [heq]; exact hNR1
    · refine try_SK_le1 ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet]) (by omega)
        (fun v hv h2 => (hL2no v hv h2).elim) ?_
      have heq : (L₁.filter (fun v => ∃ x ∈ (∅ : Finset (Fin n)), R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ ∅, G.Adj x v ∧ ¬ R.Adj x v)) = NNR := by
        ext v; simp [hKa, NNR]
      rw [heq]; omega
  by_cases hK4 : K.card = 4
  · -- Every x ∈ K already has 3 neighbors inside K, so NO edges from K to W \ K!
    have hnoKL : ∀ x ∈ K, ∀ v ∈ L, ¬ G.Adj x v := by
      intro x hxK v hvL hxv
      have hvW : v ∈ W := (mem_filter.mp (mem_sdiff.mp hvL).1).1
      have hsub : insert v (K.erase x) ⊆ W.filter (G.Adj x) :=
        insert_subset (mem_filter.mpr ⟨hvW, hxv⟩)
          (fun y hy => mem_filter.mpr ⟨hKW (mem_of_mem_erase hy), hKcl hxK (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hvL).2 (mem_of_mem_erase h)),
        card_erase_of_mem hxK, hK4, hKdeg3 x hxK] at hc
      omega
    obtain ⟨a, haK⟩ := card_pos.mp (by omega : 0 < K.card)
    refine try_SK_le1 {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
      (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩)
      (fun v hv h2 => by
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (K.filter (G.Adj v)).card)
        exact (hnoKL x (mem_filter.mp hx).1 v hv (mem_filter.mp hx).2.symm).elim) ?_
    have heq : (L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v)) ∪
        (L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v)) = ∅ := by
      ext v; simp only [mem_union, mem_filter, notMem_empty, iff_false, not_or, not_and, not_exists]
      refine ⟨fun hv x hx hR => hnoKL x (mem_singleton.mp hx ▸ haK) v (mem_filter.mp hv).1 (hRG hR),
              fun hv x hx hG _ => hnoKL x (mem_sdiff.mp hx).1 v (mem_filter.mp hv).1 hG⟩
    rw [heq]; simp
  by_cases hK3 : K.card = 3
  · obtain ⟨a, b, c, hab, hac, hbc, hKeq⟩ := card_eq_three.mp hK3
    have haK : a ∈ K := by simp [hKeq]
    have hbK : b ∈ K := by simp [hKeq]
    have hcK : c ∈ K := by simp [hKeq]
    -- Every x ∈ K has at most 1 neighbor in L
    have hdegL1 : ∀ x ∈ K, (L.filter (G.Adj x)).card ≤ 1 := by
      intro x hxK
      have hsub : (K.erase x) ∪ (L.filter (G.Adj x)) ⊆ W.filter (G.Adj x) :=
        union_subset
          (fun y hy => mem_filter.mpr ⟨hKW (mem_of_mem_erase hy), hKcl hxK (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩)
          (fun y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1, (mem_filter.mp hy).2⟩)
      have hdisj : Disjoint (K.erase x) (L.filter (G.Adj x)) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_of_mem_erase hy1)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hxK, hK3, hKdeg3 x hxK] at hc
      omega
    -- Subcase: ∃ v ∈ L with ≥ 2 neighbors in K
    by_cases hL2 : ∃ v ∈ L, 2 ≤ (K.filter (G.Adj v)).card
    · obtain ⟨v, hvL, hv2⟩ := hL2
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (K.filter (G.Adj v)).card)
      have hxK := (mem_filter.mp hx).1; have hxv := (mem_filter.mp hx).2.symm
      have hyK := (mem_filter.mp hy).1; have hyv := (mem_filter.mp hy).2.symm
      -- x and y have NO neighbors in L₁ (since v ∈ L \ L₁ is already their unique neighbor in L!)
      have hnoL₁ : ∀ p ∈ ({x, y} : Finset (Fin n)), ∀ w ∈ L₁, ¬ G.Adj p w := by
        intro p hp w hw hpw
        have hpK : p ∈ K := by rcases mem_insert.mp hp with rfl | hp; exact hxK; rw [mem_singleton.mp hp]; exact hyK
        have hpv : G.Adj p v := by rcases mem_insert.mp hp with rfl | hp; exact hxv; rw [mem_singleton.mp hp]; exact hyv
        have hwne : w ≠ v := fun h => by have := (mem_filter.mp hw).2; rw [h] at this; omega
        have h2 : 2 ≤ (L.filter (G.Adj p)).card :=
          one_lt_card.mpr ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, hpw⟩, v, mem_filter.mpr ⟨hvL, hpv⟩, hwne⟩
        have := hdegL1 p hpK; omega
      -- And any w ∈ L with ≥ 2 neighbors in K must be adjacent to x or y (since K has only 3 vertices)!
      have hw_hit : ∀ w ∈ L, 2 ≤ (K.filter (G.Adj w)).card → w = v := by
        intro w hwL hw2
        by_contra hne
        -- K \ {x, y} has size 1, so w must be adjacent to x or y, giving deg_L ≥ 2!
        have hex : ∃ p ∈ ({x, y} : Finset (Fin n)), G.Adj p w := by
          by_contra hall; push Not at hall
          have hsub : K.filter (G.Adj w) ⊆ K \ {x, y} := fun z hz =>
            mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hzxy => hall z hzxy (mem_filter.mp hz).2.symm⟩
          have hc := card_le_card hsub
          rw [card_sdiff_of_subset (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exact hxK; rw [mem_singleton.mp hz]; exact hyK),
            card_pair hxy, hK3] at hc
          omega
        obtain ⟨p, hp, hpw⟩ := hex
        have hpK : p ∈ K := by rcases mem_insert.mp hp with rfl | hp; exact hxK; rw [mem_singleton.mp hp]; exact hyK
        have hpv : G.Adj p v := by rcases mem_insert.mp hp with rfl | hp; exact hxv; rw [mem_singleton.mp hp]; exact hyv
        have h2 : 2 ≤ (L.filter (G.Adj p)).card :=
          one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hwL, hpw⟩, v, mem_filter.mpr ⟨hvL, hpv⟩, hne⟩
        have := hdegL1 p hpK; omega
      -- Take S_K = {x}: hits K, hits v (the only vertex in L₂), F = ∅, Q has ≤ 1 vertex (neighbor of third vertex z ∈ K \ {x, y})
      refine try_SK_le1 {x} (singleton_subset_iff.mpr hxK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨x, hxK, mem_singleton_self x⟩)
        (fun w hwL hw2 => ⟨x, hxK, (hw_hit w hwL hw2) ▸ hxv, mem_singleton_self x⟩) ?_
      -- Remaining vertex z ∈ K \ {x, y}
      have hcardKxy : (K \ {x, y}).card = 1 := by
        rw [card_sdiff_of_subset (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exact hxK; rw [mem_singleton.mp hz]; exact hyK),
          card_pair hxy, hK3]
      obtain ⟨z, hzEq⟩ := card_eq_one.mp hcardKxy
      have hzK : z ∈ K := (mem_sdiff.mp (hzEq ▸ mem_singleton_self z)).1
      have hsubQ : (L₁.filter (fun w => ∃ p ∈ ({x} : Finset (Fin n)), R.Adj p w)) ∪
          (L₁.filter (fun w => ∃ p ∈ K \ {x}, G.Adj p w ∧ ¬ R.Adj p w)) ⊆ L.filter (G.Adj z) := by
        intro w hw
        rcases mem_union.mp hw with h1 | h2
        · obtain ⟨hwL₁, p, hpx, hRpw⟩ := mem_filter.mp h1
          exact (hnoL₁ x (mem_insert_self _ _) w hwL₁ (hRG (mem_singleton.mp hpx ▸ hRpw))).elim
        · obtain ⟨hwL₁, p, hpKx, hpw, _⟩ := mem_filter.mp h2
          have hpz : p = z := by
            have hpnoty : p ≠ y := fun h => hnoL₁ y (mem_insert_of_mem (mem_singleton_self _)) w hwL₁ (h ▸ hpw)
            have hpnotx : p ≠ x := fun h => (mem_sdiff.mp hpKx).2 (h ▸ mem_singleton_self _)
            have : p ∈ K \ {x, y} := mem_sdiff.mpr ⟨(mem_sdiff.mp hpKx).1, by simp [hpnotx, hpnoty]⟩
            rw [hzEq] at this; exact mem_singleton.mp this
          exact mem_filter.mpr ⟨(mem_filter.mp hwL₁).1, hpz ▸ hpw⟩
      exact (card_le_card hsubQ).trans (hdegL1 z hzK)
    · -- L₂ = ∅: every x ∈ K has ≤ 1 neighbor in L₁
      push Not at hL2
      have hL2vac : ∀ v ∈ L, 2 ≤ (K.filter (G.Adj v)).card → False := fun v hv h2 => by have := hL2 v hv; omega
      let K_NR := K.filter (fun x => ∃ v ∈ L₁, G.Adj x v ∧ ¬ R.Adj x v)
      have hKNR_noR : ∀ x ∈ K_NR, ∀ v ∈ L₁, ¬ R.Adj x v := by
        intro x hx v hv hRxv
        obtain ⟨hxK, w, hwL₁, hxw, hnRxw⟩ := mem_filter.mp hx
        have hvw : v ≠ w := fun h => hnRxw (h ▸ hRxv)
        have h2 : 2 ≤ (L.filter (G.Adj x)).card :=
          one_lt_card.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp hv).1, hRG hRxv⟩,
                           w, mem_filter.mpr ⟨(mem_filter.mp hwL₁).1, hxw⟩, hvw⟩
        have := hdegL1 x hxK; omega
      have hQ_bound : ∀ S_K ⊆ K,
          (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v)).card ≤ (K_NR \ S_K).card := by
        intro S_K hSK
        -- Each v in Q has a unique x ∈ K_NR \ S_K adjacent to it (since v ∈ L₁), and each x ∈ K_NR \ S_K has ≤ 1 neighbor in L₁!
        -- Prove via card_le_card_of_injOn or sum! Even simpler: sum over x ∈ K_NR \ S_K of (L.filter (G.Adj x)).card ≤ (K_NR \ S_K).card
        have hsub : L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v) ⊆
            (K_NR \ S_K).biUnion (fun x => L.filter (G.Adj x)) := by
          intro v hv
          obtain ⟨hvL₁, x, hxKS, hxv, hnRxv⟩ := mem_filter.mp hv
          refine mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hxKS).1, v, hvL₁, hxv, hnRxv⟩,
            (mem_sdiff.mp hxKS).2⟩, mem_filter.mpr ⟨(mem_filter.mp hvL₁).1, hxv⟩⟩
        calc (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v)).card
            ≤ ((K_NR \ S_K).biUnion (fun x => L.filter (G.Adj x))).card := card_le_card hsub
          _ ≤ ∑ x ∈ K_NR \ S_K, (L.filter (G.Adj x)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ K_NR \ S_K, 1 := sum_le_sum fun x hx => hdegL1 x (mem_filter.mp (mem_sdiff.mp hx).1).1
          _ = (K_NR \ S_K).card := by simp
      by_cases hKNR0 : K_NR.card = 0
      · -- All edges from K to L₁ are R-edges! Pick S_K = {a}, |F| ≤ 1, Q = ∅
        refine try_SK_le1 {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩)
          (fun v hv h2 => (hL2vac v hv h2).elim) ?_
        have hQ0 : (L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v)).card = 0 := by
          have := hQ_bound {a} (singleton_subset_iff.mpr haK)
          have : (K_NR \ {a}).card ≤ K_NR.card := card_le_card sdiff_subset
          omega
        have hF1 : (L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v)).card ≤ 1 := by
          have hsub : L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v) ⊆ L.filter (G.Adj a) := by
            intro v hv; obtain ⟨hvL₁, x, hxa, hRxv⟩ := mem_filter.mp hv
            exact mem_filter.mpr ⟨(mem_filter.mp hvL₁).1, hRG (mem_singleton.mp hxa ▸ hRxv)⟩
          exact (card_le_card hsub).trans (hdegL1 a haK)
        have := card_union_le (L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v))
          (L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v))
        omega
      by_cases hKNR2 : K_NR.card ≤ 2
      · -- Pick x ∈ K_NR, take S_K = {x}: F = ∅ (by hKNR_noR), |Q| ≤ |K_NR \ {x}| ≤ 1!
        obtain ⟨x, hxNR⟩ := card_pos.mp (by omega : 0 < K_NR.card)
        have hxK : x ∈ K := (mem_filter.mp hxNR).1
        refine try_SK_le1 {x} (singleton_subset_iff.mpr hxK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨x, hxK, mem_singleton_self x⟩)
          (fun v hv h2 => (hL2vac v hv h2).elim) ?_
        have hF0 : (L₁.filter (fun v => ∃ y ∈ ({x} : Finset (Fin n)), R.Adj y v)).card = 0 := by
          rw [card_eq_zero]; ext v; simp only [mem_filter, notMem_empty, iff_false, not_and, not_exists]
          intro hv y hy hR; exact hKNR_noR x hxNR v hv (mem_singleton.mp hy ▸ hR)
        have hQ1 := hQ_bound {x} (singleton_subset_iff.mpr hxK)
        have hdiff : (K_NR \ {x}).card = K_NR.card - 1 := by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hxNR), card_singleton]
        have := card_union_le (L₁.filter (fun v => ∃ y ∈ ({x} : Finset (Fin n)), R.Adj y v))
          (L₁.filter (fun v => ∃ y ∈ K \ {x}, G.Adj y v ∧ ¬ R.Adj y v))
        omega
      · -- K_NR.card = 3, so K_NR = K = {a, b, c}! Since R.CliqueFree 3, some pair x ≠ y in K has ¬ R.Adj x y!
        have hKNReq : K_NR = K := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hexPair : ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ¬ R.Adj x y := by
          by_contra hall; push Not at hall
          exact hRtf {a, b, c} (is3Clique_triple_iff.mpr ⟨hall a haK b hbK hab, hall a haK c hcK hac, hall b hbK c hcK hbc⟩)
        obtain ⟨x, hxK, y, hyK, hxy, hnRxy⟩ := hexPair
        have hxyK : ({x, y} : Finset (Fin n)) ⊆ K := by
          intro w hw; rcases mem_insert.mp hw with rfl | hw; exact hxK; rw [mem_singleton.mp hw]; exact hyK
        have hxyInd : R.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
          intro p hp q hq hpq
          simp only [mem_coe, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact (hpq rfl).elim
          · exact hnRxy
          · exact fun h => hnRxy h.symm
          · exact (hpq rfl).elim
        refine try_SK_le1 {x, y} hxyK hxyInd (fun _ => Or.inl ⟨x, hxK, mem_insert_self _ _⟩)
          (fun v hv h2 => (hL2vac v hv h2).elim) ?_
        have hF0 : (L₁.filter (fun v => ∃ z ∈ ({x, y} : Finset (Fin n)), R.Adj z v)).card = 0 := by
          rw [card_eq_zero]; ext v; simp only [mem_filter, notMem_empty, iff_false, not_and, not_exists]
          intro hv z hz hR; exact hKNR_noR z (hKNReq ▸ hxyK hz) v hv hR
        have hQ1 := hQ_bound {x, y} hxyK
        have hdiff : (K_NR \ {x, y}).card = 1 := by
          rw [hKNReq, card_sdiff_of_subset hxyK, card_pair hxy, hK3]
        have := card_union_le (L₁.filter (fun v => ∃ z ∈ ({x, y} : Finset (Fin n)), R.Adj z v))
          (L₁.filter (fun v => ∃ z ∈ K \ {x, y}, G.Adj z v ∧ ¬ R.Adj z v))
        omega
  -- Final case: K.card = 2!
  have hK2 : K.card = 2 := by omega
  obtain ⟨a, b, hab_ne, hKeq⟩ := card_eq_two.mp hK2
  have haK : a ∈ K := by simp [hKeq]
  have hbK : b ∈ K := by simp [hKeq]
  have hab : G.Adj a b := hKcl haK hbK hab_ne
  -- Each of a, b has ≤ 2 neighbors in L
  have hdegL2 : ∀ x ∈ K, (L.filter (G.Adj x)).card ≤ 2 := by
    intro x hxK
    have hsub : (K.erase x) ∪ (L.filter (G.Adj x)) ⊆ W.filter (G.Adj x) :=
      union_subset
        (fun y hy => mem_filter.mpr ⟨hKW (mem_of_mem_erase hy), hKcl hxK (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩)
        (fun y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1, (mem_filter.mp hy).2⟩)
    have hdisj : Disjoint (K.erase x) (L.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_of_mem_erase hy1)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hxK, hK2, hKdeg3 x hxK] at hc
    omega
  -- Partition L₁ neighbors of a and b into R and non-R
  let aR := L₁.filter (R.Adj a)
  let aN := L₁.filter (fun v => G.Adj a v ∧ ¬ R.Adj a v)
  let bR := L₁.filter (R.Adj b)
  let bN := L₁.filter (fun v => G.Adj b v ∧ ¬ R.Adj b v)
  have ha_disj : Disjoint aR aN := by rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have hb_disj : Disjoint bR bN := by rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have ha_union : aR ∪ aN = L₁.filter (G.Adj a) := by
    ext v; simp only [aR, aN, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩); exact ⟨h1, hRG h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; by_cases hr : R.Adj a v; exact Or.inl ⟨h1, hr⟩; exact Or.inr ⟨h1, h2, hr⟩
  have hb_union : bR ∪ bN = L₁.filter (G.Adj b) := by
    ext v; simp only [bR, bN, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩); exact ⟨h1, hRG h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; by_cases hr : R.Adj b v; exact Or.inl ⟨h1, hr⟩; exact Or.inr ⟨h1, h2, hr⟩
  have hK_sdiff_a : K \ {a} = {b} := by
    ext z; simp only [hKeq, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩; exact (hne rfl).elim; rfl
    · rintro rfl; exact ⟨Or.inr rfl, hab_ne.symm⟩
  have hK_sdiff_b : K \ {b} = {a} := by
    ext z; simp only [hKeq, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩; rfl; exact (hne rfl).elim
    · rintro rfl; exact ⟨Or.inl rfl, hab_ne⟩
  have hFQa : (L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v)) ∪
      (L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v)) = aR ∪ bN := by
    rw [hK_sdiff_a]; ext v; simp [aR, bN]
  have hFQb : (L₁.filter (fun v => ∃ x ∈ ({b} : Finset (Fin n)), R.Adj x v)) ∪
      (L₁.filter (fun v => ∃ x ∈ K \ {b}, G.Adj x v ∧ ¬ R.Adj x v)) = bR ∪ aN := by
    rw [hK_sdiff_b]; ext v; simp [bR, aN]
  have hL2_both : ∀ v ∈ L, 2 ≤ (K.filter (G.Adj v)).card → G.Adj a v ∧ G.Adj b v := by
    intro v _ hv2
    have hsub : K.filter (G.Adj v) ⊆ K := filter_subset _ _
    have heq : K.filter (G.Adj v) = K := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨(mem_filter.mp (heq ▸ haK)).2.symm, (mem_filter.mp (heq ▸ hbK)).2.symm⟩
  -- Check if S_K = {a} or S_K = {b} already has |F ∪ Q| ≤ 1
  by_cases ha_le1 : (aR ∪ bN).card ≤ 1
  · exact try_SK_le1 {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
      (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩)
      (fun v hv h2 => ⟨a, haK, (hL2_both v hv h2).1, mem_singleton_self a⟩)
      (hFQa ▸ ha_le1)
  by_cases hb_le1 : (bR ∪ aN).card ≤ 1
  · exact try_SK_le1 {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
      (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩)
      (fun v hv h2 => ⟨b, hbK, (hL2_both v hv h2).2, mem_singleton_self b⟩)
      (hFQb ▸ hb_le1)
  -- Otherwise both (aR ∪ bN).card ≥ 2 and (bR ∪ aN).card ≥ 2!
  -- First, this forces aR.card + aN.card = 2 and bR.card + bN.card = 2, hence L₂ = ∅ and L₁ = L!
  have ha_le2 : aR.card + aN.card ≤ 2 := by
    rw [← card_union_of_disjoint ha_disj, ha_union]
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdegL2 a haK)
  have hb_le2 : bR.card + bN.card ≤ 2 := by
    rw [← card_union_of_disjoint hb_disj, hb_union]
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdegL2 b hbK)
  have hab_disj_L₁ : Disjoint (L₁.filter (G.Adj a)) (L₁.filter (G.Adj b)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hvL₁ := (mem_filter.mp h1).1
    have h2K : 2 ≤ (K.filter (G.Adj v)).card :=
      one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haK, (mem_filter.mp h1).2.symm⟩,
                       b, mem_filter.mpr ⟨hbK, (mem_filter.mp h2).2.symm⟩, hab_ne⟩
    have := (mem_filter.mp hvL₁).2; omega
  have haR_bN_disj : Disjoint aR bN :=
    hab_disj_L₁.mono (ha_union ▸ subset_union_left) (hb_union ▸ subset_union_right)
  have hbR_aN_disj : Disjoint bR aN :=
    hab_disj_L₁.symm.mono (hb_union ▸ subset_union_left) (ha_union ▸ subset_union_right)
  have haR_bR_disj : Disjoint aR bR :=
    hab_disj_L₁.mono (ha_union ▸ subset_union_left) (hb_union ▸ subset_union_left)
  have haN_bN_disj : Disjoint aN bN :=
    hab_disj_L₁.mono (ha_union ▸ subset_union_right) (hb_union ▸ subset_union_right)
  have hsum_aRbN : 2 ≤ aR.card + bN.card := by rw [← card_union_of_disjoint haR_bN_disj]; omega
  have hsum_bRaN : 2 ≤ bR.card + aN.card := by rw [← card_union_of_disjoint hbR_aN_disj]; omega
  have ha_eq2 : (L₁.filter (G.Adj a)).card = 2 := by rw [← ha_union, card_union_of_disjoint ha_disj]; omega
  have hb_eq2 : (L₁.filter (G.Adj b)).card = 2 := by rw [← hb_union, card_union_of_disjoint hb_disj]; omega
  -- So L₂ = ∅ (any v ∈ L₂ would add a 3rd L-neighbor to a!)
  have hL₂_empty : ∀ v ∈ L, (K.filter (G.Adj v)).card ≤ 1 := by
    intro v hvL
    by_contra hgt
    have hav : G.Adj a v := (hL2_both v hvL (by omega)).1
    have hvnotL₁ : v ∉ L₁ := fun h => by have := (mem_filter.mp h).2; omega
    have hsub : insert v (L₁.filter (G.Adj a)) ⊆ L.filter (G.Adj a) :=
      insert_subset (mem_filter.mpr ⟨hvL, hav⟩) (filter_subset_filter _ (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hvnotL₁ (mem_filter.mp h).1), ha_eq2] at hc
    have := hdegL2 a haK; omega
  have hL₁eqL : L₁ = L := eq_of_subset_of_card_le (filter_subset _ _) (by
    have : L ⊆ L₁ := fun v hv => mem_filter.mpr ⟨hv, hL₂_empty v hv⟩
    exact card_le_card this)
  have hL₁card6 : L₁.card ≤ 6 := by
    rw [hL₁eqL]
    have hKW₀ : K ⊆ W₀ := fun x hx => by
      obtain ⟨w, hw⟩ := card_pos.mp (by have := hKdeg1 x hx; omega : 0 < (W.filter (G.Adj x)).card)
      exact mem_filter.mpr ⟨hKW hx, w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    rw [card_sdiff_of_subset hKW₀, hK2]; omega
  have hL2vac : ∀ v ∈ L, 2 ≤ (K.filter (G.Adj v)).card → False := fun v hv h2 => by have := hL₂_empty v hv; omega
  -- Helper to call extend_from_clique from any SolvableFQ on L₁
  have fail_SK : ∀ S_K ⊆ K, R.IsIndepSet (S_K : Set (Fin n)) →
      (2 ≤ K.card → (∃ x ∈ K, x ∈ S_K) ∨ (∃ x ∈ K, ∃ y ∈ K, R.Adj x y)) →
      SolvableFQ G R L₁
        (L₁.filter (fun v => ∃ x ∈ S_K, R.Adj x v))
        (L₁.filter (fun v => ∃ x ∈ K \ S_K, G.Adj x v ∧ ¬ R.Adj x v)) → False := by
    intro S_K hSK hSKind hKhit ⟨A_L, hAL⟩
    exact hnotU (extend_from_clique G R hRG W K S_K A_L hKW hKcl hKdeg1 hLdeg2 hSK hSKind hKhit
      (fun v hv h2 => (hL2vac v hv h2).elim) hAL)
  have hSK_ab_ind : ¬ R.Adj a b → R.IsIndepSet (K : Set (Fin n)) := fun hnR => by
    intro x hx y hy hxy
    simp only [hKeq, mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnR
    · exact fun h => hnR h.symm
    · exact (hxy rfl).elim
  -- Now split into the 3 exact numerical cases: (aR=1,bR=1), (aR=2,bR=2), (aR=0,bR=0)
  by_cases hcase1 : aR.card = 1
  · -- Case 1: aR={u₁}, aN={u₂}, bN={w₁}, bR={w₂}
    have haN1 : aN.card = 1 := by omega
    have hbN1 : bN.card = 1 := by omega
    have hbR1 : bR.card = 1 := by omega
    obtain ⟨u₁, hu₁Eq⟩ := card_eq_one.mp hcase1
    obtain ⟨u₂, hu₂Eq⟩ := card_eq_one.mp haN1
    obtain ⟨w₁, hw₁Eq⟩ := card_eq_one.mp hbN1
    obtain ⟨w₂, hw₂Eq⟩ := card_eq_one.mp hbR1
    have hu₁Mem : u₁ ∈ aR := hu₁Eq ▸ mem_singleton_self _
    have hu₂Mem : u₂ ∈ aN := hu₂Eq ▸ mem_singleton_self _
    have hw₁Mem : w₁ ∈ bN := hw₁Eq ▸ mem_singleton_self _
    have hw₂Mem : w₂ ∈ bR := hw₂Eq ▸ mem_singleton_self _
    have hu₁L₁ : u₁ ∈ L₁ := (mem_filter.mp hu₁Mem).1
    have hu₂L₁ : u₂ ∈ L₁ := (mem_filter.mp hu₂Mem).1
    have hw₁L₁ : w₁ ∈ L₁ := (mem_filter.mp hw₁Mem).1
    have hw₂L₁ : w₂ ∈ L₁ := (mem_filter.mp hw₂Mem).1
    have hu₁d : (L₁.filter (G.Adj u₁)).card ≤ 1 := hL₁_bdry_deg1 u₁ hu₁L₁ ⟨a, haK, hRG (mem_filter.mp hu₁Mem).2⟩
    have hu₂d : (L₁.filter (G.Adj u₂)).card ≤ 1 := hL₁_bdry_deg1 u₂ hu₂L₁ ⟨a, haK, (mem_filter.mp hu₂Mem).2.1⟩
    have hw₁d : (L₁.filter (G.Adj w₁)).card ≤ 1 := hL₁_bdry_deg1 w₁ hw₁L₁ ⟨b, hbK, (mem_filter.mp hw₁Mem).2.1⟩
    have hw₂d : (L₁.filter (G.Adj w₂)).card ≤ 1 := hL₁_bdry_deg1 w₂ hw₂L₁ ⟨b, hbK, hRG (mem_filter.mp hw₂Mem).2⟩
    have hu₁w₁ : u₁ ≠ w₁ := fun h => disjoint_left.mp haR_bN_disj hu₁Mem (h ▸ hw₁Mem)
    have hw₂u₂ : w₂ ≠ u₂ := fun h => disjoint_left.mp hbR_aN_disj hw₂Mem (h ▸ hu₂Mem)
    have hu₁w₂ : u₁ ≠ w₂ := fun h => disjoint_left.mp haR_bR_disj hu₁Mem (h ▸ hw₂Mem)
    have hu₂w₁ : u₂ ≠ w₁ := fun h => disjoint_left.mp haN_bN_disj hu₂Mem (h ▸ hw₁Mem)
    have hu₁u₂ : u₁ ≠ u₂ := fun h => disjoint_left.mp ha_disj hu₁Mem (h ▸ hu₂Mem)
    have hw₁w₂ : w₁ ≠ w₂ := fun h => disjoint_left.mp hb_disj hw₂Mem (h ▸ hw₁Mem)
    -- If w₁ ∉ compIn G L₁ u₁: S_K = {a} (F = {u₁}, Q = {w₁}) succeeds!
    have hw₁_in : w₁ ∈ compIn G L₁ u₁ := by
      by_contra hnot
      refine fail_SK {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩) ?_
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hu₁L₁ hw₁L₁ hu₁w₁ hu₁d hw₁d
        (hFQ_disj {a} (singleton_subset_iff.mpr haK))
        (by rw [hFQa, hu₁Eq, hw₁Eq]; ext z; simp) hnot
    -- If u₂ ∉ compIn G L₁ w₂: S_K = {b} (F = {w₂}, Q = {u₂}) succeeds!
    have hu₂_in : u₂ ∈ compIn G L₁ w₂ := by
      by_contra hnot
      refine fail_SK {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩) ?_
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hw₂L₁ hu₂L₁ hw₂u₂ hw₂d hu₂d
        (hFQ_disj {b} (singleton_subset_iff.mpr hbK))
        (by rw [hFQb, hw₂Eq, hu₂Eq]; ext z; simp [or_comm]) hnot
    -- Then w₂ ∉ compIn G L₁ u₁ (else u₁, w₁, w₂ are 3 deg≤1 vertices in compIn G L₁ u₁, contradicting ≤ 2!)
    have hw₂_notin : w₂ ∉ compIn G L₁ u₁ := by
      intro hmem
      have hsub3 : ({u₁, w₁, w₂} : Finset (Fin n)) ⊆ (compIn G L₁ u₁).filter (fun v => (L₁.filter (G.Adj v)).card ≤ 1) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu₁L₁, .refl⟩, hu₁d⟩
        · exact mem_filter.mpr ⟨hw₁_in, hw₁d⟩
        · exact mem_filter.mpr ⟨hmem, hw₂d⟩
      have hc := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hu₁w₁, hu₁w₂]), card_pair hw₁w₂] at hc
      have hle2 := compIn_card_deg_le_one G L₁.card L₁ u₁ rfl hL₁deg2 hu₁L₁ hu₁d
      omega
    -- And symmetrically w₁ ∉ compIn G L₁ u₂!
    have hw₁_notin_u₂ : w₁ ∉ compIn G L₁ u₂ := by
      intro hmem
      have hu₁_reach_w₁ : ReachIn G L₁ u₁ w₁ := (mem_filter.mp hw₁_in).2
      have hw₂_reach_u₂ : ReachIn G L₁ w₂ u₂ := (mem_filter.mp hu₂_in).2
      have hu₂_reach_w₁ : ReachIn G L₁ u₂ w₁ := (mem_filter.mp hmem).2
      have hu₁_reach_w₂ : ReachIn G L₁ u₁ w₂ :=
        hu₁_reach_w₁.trans ((reachIn_symm G L₁ hu₂_reach_w₁).trans (reachIn_symm G L₁ hw₂_reach_u₂))
      exact hw₂_notin (mem_filter.mpr ⟨hw₂L₁, hu₁_reach_w₂⟩)
    by_cases hRab : R.Adj a b
    · -- S_K = ∅: F = ∅, Q = aN ∪ bN = {u₂, w₁}!
      refine fail_SK ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inr ⟨a, haK, b, hbK, hRab⟩) ?_
      have hFQ0 : (L₁.filter (fun v => ∃ x ∈ (∅ : Finset (Fin n)), R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ ∅, G.Adj x v ∧ ¬ R.Adj x v)) = {u₂, w₁} := by
        ext v; simp only [mem_union, mem_filter, notMem_empty, false_and, exists_false, and_false,
          false_or, sdiff_empty, hKeq, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvL₁, x, rfl | rfl, hxv, hnR⟩
          · exact Or.inl (mem_singleton.mp (hu₂Eq ▸ mem_filter.mpr ⟨hvL₁, hxv, hnR⟩))
          · exact Or.inr (mem_singleton.mp (hw₁Eq ▸ mem_filter.mpr ⟨hvL₁, hxv, hnR⟩))
        · rintro (rfl | rfl)
          · exact ⟨hu₂L₁, a, Or.inl rfl, (mem_filter.mp hu₂Mem).2⟩
          · exact ⟨hw₁L₁, b, Or.inr rfl, (mem_filter.mp hw₁Mem).2⟩
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hu₂L₁ hw₁L₁ hu₂w₁ hu₂d hw₁d
        (hFQ_disj ∅ (empty_subset _)) hFQ0 hw₁_notin_u₂
    · -- S_K = K = {a, b}: F = aR ∪ bR = {u₁, w₂}, Q = ∅!
      refine fail_SK K Subset.rfl (hSK_ab_ind hRab) (fun _ => Or.inl ⟨a, haK, haK⟩) ?_
      have hFQK : (L₁.filter (fun v => ∃ x ∈ K, R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ K, G.Adj x v ∧ ¬ R.Adj x v)) = {u₁, w₂} := by
        rw [sdiff_self, Finset.bot_eq_empty]
        ext v; simp only [mem_union, mem_filter, notMem_empty, false_and, exists_false,
          and_false, or_false, hKeq, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvL₁, x, rfl | rfl, hRxv⟩
          · exact Or.inl (mem_singleton.mp (hu₁Eq ▸ mem_filter.mpr ⟨hvL₁, hRxv⟩))
          · exact Or.inr (mem_singleton.mp (hw₂Eq ▸ mem_filter.mpr ⟨hvL₁, hRxv⟩))
        · rintro (rfl | rfl)
          · exact ⟨hu₁L₁, a, Or.inl rfl, (mem_filter.mp hu₁Mem).2⟩
          · exact ⟨hw₂L₁, b, Or.inr rfl, (mem_filter.mp hw₂Mem).2⟩
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hu₁L₁ hw₂L₁ hu₁w₂ hu₁d hw₂d
        (hFQ_disj K Subset.rfl) hFQK hw₂_notin
  by_cases hcase2 : aR.card = 2
  · -- Case 2: aR.card = 2, aN = ∅, bR.card = 2, bN = ∅
    have haN0 : aN.card = 0 := by omega
    have hbN0 : bN.card = 0 := by omega
    have hbR2 : bR.card = 2 := by omega
    by_cases hRab : R.Adj a b
    · -- S_K = ∅ gives F = ∅, Q = aN ∪ bN = ∅!
      refine try_SK_le1 ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inr ⟨a, haK, b, hbK, hRab⟩) (fun v hv h2 => (hL2vac v hv h2).elim) ?_
      have heq : (L₁.filter (fun v => ∃ x ∈ (∅ : Finset (Fin n)), R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ ∅, G.Adj x v ∧ ¬ R.Adj x v)) = aN ∪ bN := by
        ext v; simp only [mem_union, mem_filter, notMem_empty, false_and, exists_false, and_false,
          false_or, sdiff_empty, hKeq, mem_insert, mem_singleton, aN, bN]
        constructor
        · rintro ⟨hvL₁, x, rfl | rfl, h⟩; exact Or.inl ⟨hvL₁, h⟩; exact Or.inr ⟨hvL₁, h⟩
        · rintro (⟨hvL₁, h⟩ | ⟨hvL₁, h⟩); exact ⟨hvL₁, a, Or.inl rfl, h⟩; exact ⟨hvL₁, b, Or.inr rfl, h⟩
      rw [heq, card_eq_zero.mp haN0, card_eq_zero.mp hbN0]; simp
    -- ¬ R.Adj a b: unpack aR = {u₁, u₂}, bR = {w₁, w₂}
    obtain ⟨u₁, u₂, hu₁u₂, huEq⟩ := card_eq_two.mp hcase2
    obtain ⟨w₁, w₂, hw₁w₂, hwEq⟩ := card_eq_two.mp hbR2
    have hu₁Mem : u₁ ∈ aR := huEq ▸ mem_insert_self _ _
    have hu₂Mem : u₂ ∈ aR := huEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hw₁Mem : w₁ ∈ bR := hwEq ▸ mem_insert_self _ _
    have hw₂Mem : w₂ ∈ bR := hwEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hu₁L₁ : u₁ ∈ L₁ := (mem_filter.mp hu₁Mem).1
    have hu₂L₁ : u₂ ∈ L₁ := (mem_filter.mp hu₂Mem).1
    have hw₁L₁ : w₁ ∈ L₁ := (mem_filter.mp hw₁Mem).1
    have hw₂L₁ : w₂ ∈ L₁ := (mem_filter.mp hw₂Mem).1
    have hu₁d : (L₁.filter (G.Adj u₁)).card ≤ 1 := hL₁_bdry_deg1 u₁ hu₁L₁ ⟨a, haK, hRG (mem_filter.mp hu₁Mem).2⟩
    have hu₂d : (L₁.filter (G.Adj u₂)).card ≤ 1 := hL₁_bdry_deg1 u₂ hu₂L₁ ⟨a, haK, hRG (mem_filter.mp hu₂Mem).2⟩
    have hw₁d : (L₁.filter (G.Adj w₁)).card ≤ 1 := hL₁_bdry_deg1 w₁ hw₁L₁ ⟨b, hbK, hRG (mem_filter.mp hw₁Mem).2⟩
    have hw₂d : (L₁.filter (G.Adj w₂)).card ≤ 1 := hL₁_bdry_deg1 w₂ hw₂L₁ ⟨b, hbK, hRG (mem_filter.mp hw₂Mem).2⟩
    -- Check triangle shortcuts first!
    have ha_noOther : ∀ v ∈ L, G.Adj a v → v = u₁ ∨ v = u₂ := fun v hvL hav => by
      have hvL₁ : v ∈ L₁ := hL₁eqL ▸ hvL
      have hv_in : v ∈ aR ∪ aN := ha_union ▸ mem_filter.mpr ⟨hvL₁, hav⟩
      rw [card_eq_zero.mp haN0, union_empty, huEq] at hv_in
      simpa using hv_in
    have hb_noOther : ∀ v ∈ L, G.Adj b v → v = w₁ ∨ v = w₂ := fun v hvL hbv => by
      have hvL₁ : v ∈ L₁ := hL₁eqL ▸ hvL
      have hv_in : v ∈ bR ∪ bN := hb_union ▸ mem_filter.mpr ⟨hvL₁, hbv⟩
      rw [card_eq_zero.mp hbN0, union_empty, hwEq] at hv_in
      simpa using hv_in
    have ha_allR : ∀ v ∈ L, G.Adj a v → R.Adj a v := fun v hvL hav => by
      rcases ha_noOther v hvL hav with rfl | rfl
      · exact (mem_filter.mp hu₁Mem).2
      · exact (mem_filter.mp hu₂Mem).2
    have hb_allR : ∀ v ∈ L, G.Adj b v → R.Adj b v := fun v hvL hbv => by
      rcases hb_noOther v hvL hbv with rfl | rfl
      · exact (mem_filter.mp hw₁Mem).2
      · exact (mem_filter.mp hw₂Mem).2
    by_cases hadj_u : G.Adj u₁ u₂
    · exact hnotU (extend_k2_tri_edge G R hRG W K a b u₁ u₂ hKeq hKW hab hLdeg2
        (mem_filter.mp hu₁L₁).1 (mem_filter.mp hu₂L₁).1
        (hRG (mem_filter.mp hu₁Mem).2) (hRG (mem_filter.mp hu₂Mem).2) hadj_u
        ha_noOther (Or.inl hb_allR))
    by_cases hadj_w : G.Adj w₁ w₂
    · have hKeq' : K = {b, a} := by rw [hKeq, pair_comm]
      exact hnotU (extend_k2_tri_edge G R hRG W K b a w₁ w₂ hKeq' hKW hab.symm hLdeg2
        (mem_filter.mp hw₁L₁).1 (mem_filter.mp hw₂L₁).1
        (hRG (mem_filter.mp hw₁Mem).2) (hRG (mem_filter.mp hw₂Mem).2) hadj_w
        hb_noOther (Or.inl ha_allR))
    -- Now ¬ G.Adj u₁ u₂ and ¬ G.Adj w₁ w₂!
    have hFQa_eq : L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v) = {u₁, u₂} := by
      rw [← huEq]; ext v; simp [aR]
    have hQa_eq : L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v) = ∅ := by
      rw [hK_sdiff_a, ← card_eq_zero.mp hbN0]; ext v; simp [bN]
    have hFQb_eq : L₁.filter (fun v => ∃ x ∈ ({b} : Finset (Fin n)), R.Adj x v) = {w₁, w₂} := by
      rw [← hwEq]; ext v; simp [bR]
    have hQb_eq : L₁.filter (fun v => ∃ x ∈ K \ {b}, G.Adj x v ∧ ¬ R.Adj x v) = ∅ := by
      rw [hK_sdiff_b, ← card_eq_zero.mp haN0]; ext v; simp [aN]
    have hu₂_in : u₂ ∈ compIn G L₁ u₁ := by
      by_contra hnot
      refine fail_SK {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩) ?_
      rw [hFQa_eq, hQa_eq]
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hu₁L₁ hu₂L₁ hu₁u₂ hu₁d hu₂d
        (disjoint_empty_right _) (union_empty _) hnot
    have hw₂_in : w₂ ∈ compIn G L₁ w₁ := by
      by_contra hnot
      refine fail_SK {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩) ?_
      rw [hFQb_eq, hQb_eq]
      exact solve_two_disjoint_comp G R hRG hL₁deg2 hw₁L₁ hw₂L₁ hw₁w₂ hw₁d hw₂d
        (disjoint_empty_right _) (union_empty _) hnot
    have hCu4 : 4 ≤ (compIn G L₁ u₁).card := by
      by_contra hlt
      refine fail_SK {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩) ?_
      rw [hFQa_eq, hQa_eq]
      exact (solve_two_same_short G R hRG hL₁deg2 hu₁L₁ hu₂L₁ hu₁u₂ hadj_u hu₁d hu₂_in (by omega)).1
    have hCw4 : 4 ≤ (compIn G L₁ w₁).card := by
      by_contra hlt
      refine fail_SK {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
        (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩) ?_
      rw [hFQb_eq, hQb_eq]
      exact (solve_two_same_short G R hRG hL₁deg2 hw₁L₁ hw₂L₁ hw₁w₂ hadj_w hw₁d hw₂_in (by omega)).1
    have hdisjC : Disjoint (compIn G L₁ u₁) (compIn G L₁ w₁) := by
      rw [Finset.disjoint_left]
      intro z hzu hzw
      have hw₁_in_u : w₁ ∈ compIn G L₁ u₁ :=
        mem_filter.mpr ⟨hw₁L₁, (mem_filter.mp hzu).2.trans (reachIn_symm G L₁ (mem_filter.mp hzw).2)⟩
      have hu₁w₁ : u₁ ≠ w₁ := fun h => disjoint_left.mp haR_bR_disj hu₁Mem (h ▸ hw₁Mem)
      have hu₂w₁ : u₂ ≠ w₁ := fun h => disjoint_left.mp haR_bR_disj hu₂Mem (h ▸ hw₁Mem)
      have hsub3 : ({u₁, u₂, w₁} : Finset (Fin n)) ⊆ (compIn G L₁ u₁).filter (fun v => (L₁.filter (G.Adj v)).card ≤ 1) := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu₁L₁, .refl⟩, hu₁d⟩
        · exact mem_filter.mpr ⟨hu₂_in, hu₂d⟩
        · exact mem_filter.mpr ⟨hw₁_in_u, hw₁d⟩
      have hc := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hu₁u₂, hu₁w₁]), card_pair hu₂w₁] at hc
      have hle2 := compIn_card_deg_le_one G L₁.card L₁ u₁ rfl hL₁deg2 hu₁L₁ hu₁d
      omega
    have hsubL₁ : compIn G L₁ u₁ ∪ compIn G L₁ w₁ ⊆ L₁ := union_subset (filter_subset _ _) (filter_subset _ _)
    have hle6 := (card_le_card hsubL₁).trans hL₁card6
    rw [card_union_of_disjoint hdisjC] at hle6
    omega
  · -- Case 3: aR = ∅, aN.card = 2, bR = ∅, bN.card = 2
    have haR0 : aR.card = 0 := by omega
    have hbR0 : bR.card = 0 := by omega
    have haN2 : aN.card = 2 := by omega
    have hbN2 : bN.card = 2 := by omega
    by_cases hRab : R.Adj a b
    · -- R.Adj a b: unpack aN = {u₁, u₂}, bN = {w₁, w₂}
      obtain ⟨u₁, u₂, hu₁u₂, huEq⟩ := card_eq_two.mp haN2
      obtain ⟨w₁, w₂, hw₁w₂, hwEq⟩ := card_eq_two.mp hbN2
      have hu₁Mem : u₁ ∈ aN := huEq ▸ mem_insert_self _ _
      have hu₂Mem : u₂ ∈ aN := huEq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hw₁Mem : w₁ ∈ bN := hwEq ▸ mem_insert_self _ _
      have hw₂Mem : w₂ ∈ bN := hwEq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hu₁L₁ : u₁ ∈ L₁ := (mem_filter.mp hu₁Mem).1
      have hu₂L₁ : u₂ ∈ L₁ := (mem_filter.mp hu₂Mem).1
      have hw₁L₁ : w₁ ∈ L₁ := (mem_filter.mp hw₁Mem).1
      have hw₂L₁ : w₂ ∈ L₁ := (mem_filter.mp hw₂Mem).1
      have hu₁d : (L₁.filter (G.Adj u₁)).card ≤ 1 := hL₁_bdry_deg1 u₁ hu₁L₁ ⟨a, haK, (mem_filter.mp hu₁Mem).2.1⟩
      have hu₂d : (L₁.filter (G.Adj u₂)).card ≤ 1 := hL₁_bdry_deg1 u₂ hu₂L₁ ⟨a, haK, (mem_filter.mp hu₂Mem).2.1⟩
      have hw₁d : (L₁.filter (G.Adj w₁)).card ≤ 1 := hL₁_bdry_deg1 w₁ hw₁L₁ ⟨b, hbK, (mem_filter.mp hw₁Mem).2.1⟩
      have hw₂d : (L₁.filter (G.Adj w₂)).card ≤ 1 := hL₁_bdry_deg1 w₂ hw₂L₁ ⟨b, hbK, (mem_filter.mp hw₂Mem).2.1⟩
      have ha_noOther : ∀ v ∈ L, G.Adj a v → v = u₁ ∨ v = u₂ := fun v hvL hav => by
        have hvL₁ : v ∈ L₁ := hL₁eqL ▸ hvL
        have hv_in : v ∈ aR ∪ aN := ha_union ▸ mem_filter.mpr ⟨hvL₁, hav⟩
        rw [card_eq_zero.mp haR0, empty_union, huEq] at hv_in
        simpa using hv_in
      have hb_noOther : ∀ v ∈ L, G.Adj b v → v = w₁ ∨ v = w₂ := fun v hvL hbv => by
        have hvL₁ : v ∈ L₁ := hL₁eqL ▸ hvL
        have hv_in : v ∈ bR ∪ bN := hb_union ▸ mem_filter.mpr ⟨hvL₁, hbv⟩
        rw [card_eq_zero.mp hbR0, empty_union, hwEq] at hv_in
        simpa using hv_in
      have ha_allNR : ∀ v ∈ L, G.Adj a v → ¬ R.Adj a v := fun v hvL hav => by
        rcases ha_noOther v hvL hav with rfl | rfl
        · exact (mem_filter.mp hu₁Mem).2.2
        · exact (mem_filter.mp hu₂Mem).2.2
      have hb_allNR : ∀ v ∈ L, G.Adj b v → ¬ R.Adj b v := fun v hvL hbv => by
        rcases hb_noOther v hvL hbv with rfl | rfl
        · exact (mem_filter.mp hw₁Mem).2.2
        · exact (mem_filter.mp hw₂Mem).2.2
      by_cases hadj_u : G.Adj u₁ u₂
      · exact hnotU (extend_k2_tri_edge G R hRG W K a b u₁ u₂ hKeq hKW hab hLdeg2
          (mem_filter.mp hu₁L₁).1 (mem_filter.mp hu₂L₁).1
          (mem_filter.mp hu₁Mem).2.1 (mem_filter.mp hu₂Mem).2.1 hadj_u
          ha_noOther (Or.inr ⟨hRab, hb_allNR⟩))
      by_cases hadj_w : G.Adj w₁ w₂
      · have hKeq' : K = {b, a} := by rw [hKeq, pair_comm]
        exact hnotU (extend_k2_tri_edge G R hRG W K b a w₁ w₂ hKeq' hKW hab.symm hLdeg2
          (mem_filter.mp hw₁L₁).1 (mem_filter.mp hw₂L₁).1
          (mem_filter.mp hw₁Mem).2.1 (mem_filter.mp hw₂Mem).2.1 hadj_w
          hb_noOther (Or.inr ⟨hRab.symm, ha_allNR⟩))
      have hFa_eq : L₁.filter (fun v => ∃ x ∈ ({a} : Finset (Fin n)), R.Adj x v) = ∅ := by
        rw [← card_eq_zero.mp haR0]; ext v; simp [aR]
      have hQa_eq : L₁.filter (fun v => ∃ x ∈ K \ {a}, G.Adj x v ∧ ¬ R.Adj x v) = {w₁, w₂} := by
        rw [hK_sdiff_a, ← hwEq]; ext v; simp [bN]
      have hFb_eq : L₁.filter (fun v => ∃ x ∈ ({b} : Finset (Fin n)), R.Adj x v) = ∅ := by
        rw [← card_eq_zero.mp hbR0]; ext v; simp [bR]
      have hQb_eq : L₁.filter (fun v => ∃ x ∈ K \ {b}, G.Adj x v ∧ ¬ R.Adj x v) = {u₁, u₂} := by
        rw [hK_sdiff_b, ← huEq]; ext v; simp [aN]
      have hw₂_in : w₂ ∈ compIn G L₁ w₁ := by
        by_contra hnot
        refine fail_SK {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩) ?_
        rw [hFa_eq, hQa_eq]
        exact solve_two_disjoint_comp G R hRG hL₁deg2 hw₁L₁ hw₂L₁ hw₁w₂ hw₁d hw₂d
          (disjoint_empty_left _) (empty_union _) hnot
      have hu₂_in : u₂ ∈ compIn G L₁ u₁ := by
        by_contra hnot
        refine fail_SK {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩) ?_
        rw [hFb_eq, hQb_eq]
        exact solve_two_disjoint_comp G R hRG hL₁deg2 hu₁L₁ hu₂L₁ hu₁u₂ hu₁d hu₂d
          (disjoint_empty_left _) (empty_union _) hnot
      have hCw4 : 4 ≤ (compIn G L₁ w₁).card := by
        by_contra hlt
        refine fail_SK {a} (singleton_subset_iff.mpr haK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨a, haK, mem_singleton_self a⟩) ?_
        rw [hFa_eq, hQa_eq]
        exact (solve_two_same_short G R hRG hL₁deg2 hw₁L₁ hw₂L₁ hw₁w₂ hadj_w hw₁d hw₂_in (by omega)).2
      have hCu4 : 4 ≤ (compIn G L₁ u₁).card := by
        by_contra hlt
        refine fail_SK {b} (singleton_subset_iff.mpr hbK) (by simp [SimpleGraph.IsIndepSet])
          (fun _ => Or.inl ⟨b, hbK, mem_singleton_self b⟩) ?_
        rw [hFb_eq, hQb_eq]
        exact (solve_two_same_short G R hRG hL₁deg2 hu₁L₁ hu₂L₁ hu₁u₂ hadj_u hu₁d hu₂_in (by omega)).2
      have hdisjC : Disjoint (compIn G L₁ u₁) (compIn G L₁ w₁) := by
        rw [Finset.disjoint_left]
        intro z hzu hzw
        have hw₁_in_u : w₁ ∈ compIn G L₁ u₁ :=
          mem_filter.mpr ⟨hw₁L₁, (mem_filter.mp hzu).2.trans (reachIn_symm G L₁ (mem_filter.mp hzw).2)⟩
        have hu₁w₁ : u₁ ≠ w₁ := fun h => disjoint_left.mp haN_bN_disj hu₁Mem (h ▸ hw₁Mem)
        have hu₂w₁ : u₂ ≠ w₁ := fun h => disjoint_left.mp haN_bN_disj hu₂Mem (h ▸ hw₁Mem)
        have hsub3 : ({u₁, u₂, w₁} : Finset (Fin n)) ⊆ (compIn G L₁ u₁).filter (fun v => (L₁.filter (G.Adj v)).card ≤ 1) := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu₁L₁, .refl⟩, hu₁d⟩
          · exact mem_filter.mpr ⟨hu₂_in, hu₂d⟩
          · exact mem_filter.mpr ⟨hw₁_in_u, hw₁d⟩
        have hc := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hu₁u₂, hu₁w₁]), card_pair hu₂w₁] at hc
        have hle2 := compIn_card_deg_le_one G L₁.card L₁ u₁ rfl hL₁deg2 hu₁L₁ hu₁d
        omega
      have hsubL₁ : compIn G L₁ u₁ ∪ compIn G L₁ w₁ ⊆ L₁ := union_subset (filter_subset _ _) (filter_subset _ _)
      have hle6 := (card_le_card hsubL₁).trans hL₁card6
      rw [card_union_of_disjoint hdisjC] at hle6
      omega
    · -- ¬ R.Adj a b: S_K = K = {a, b} gives F = aR ∪ bR = ∅, Q = ∅!
      refine try_SK_le1 K Subset.rfl (hSK_ab_ind hRab) (fun _ => Or.inl ⟨a, haK, haK⟩)
        (fun v hv h2 => (hL2vac v hv h2).elim) ?_
      have heq : (L₁.filter (fun v => ∃ x ∈ K, R.Adj x v)) ∪
          (L₁.filter (fun v => ∃ x ∈ K \ K, G.Adj x v ∧ ¬ R.Adj x v)) = aR ∪ bR := by
        rw [sdiff_self, Finset.bot_eq_empty]
        ext v; simp only [mem_union, mem_filter, notMem_empty, false_and, exists_false,
          and_false, or_false, hKeq, mem_insert, mem_singleton, aR, bR]
        constructor
        · rintro ⟨hvL₁, x, rfl | rfl, h⟩; exact Or.inl ⟨hvL₁, h⟩; exact Or.inr ⟨hvL₁, h⟩
        · rintro (⟨hvL₁, h⟩ | ⟨hvL₁, h⟩); exact ⟨hvL₁, a, Or.inl rfl, h⟩; exact ⟨hvL₁, b, Or.inr rfl, h⟩
      rw [heq, card_eq_zero.mp haR0, card_eq_zero.mp hbR0]; simp

end Erdos151R3H3

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3.H3 :=
  ⟨Erdos151R3H3.clause1, Erdos151R3H3.clause2, Erdos151R3H3.clause3⟩
