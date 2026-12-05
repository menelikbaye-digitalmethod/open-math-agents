import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1
import Mathlib

/-!
# Barcalkin and German (1979): Vizing's inequality when `γ(G) = 2`

Credit: @mht77

This is a known result. Let `A` be a largest clique of `G` and `G'` the graph obtained from `G`
by making both `A` and its complement complete. A vertex of `A` has a non-neighbour (no vertex
dominates `G`), which lies outside `A`; a vertex outside `A` has a non-neighbour in `A` (else `A`
would grow). Both stay non-adjacent in `G'`, so `γ(G') ≥ 2`, and `G'` splits into two cliques.

Barcalkin and German's projection argument then gives `2 γ(H) ≤ |D|` for every dominating set
`D` of `G' □ H`, and every dominating set of `G □ H` dominates `G' □ H`.

The projection argument (copied from the Barcalkin–German step of this problem): let `c` split
the vertices of `G` into `k ≤ γ(G)` cliques and let `D` dominate `G □ H`. For a colour `i` let
`P i` be the projection to `H` of the part of `D` over the clique `i`, and `R i` the vertices of
`H` that lie in `P i` or have no neighbour in `P i`. Each `R i` dominates `H`. For a vertex `y`
of `H`, the colours `i` with `y ∈ R i` are at most as many as the points of `D` in the row of
`y`. Summing over `y` gives `k γ(H) ≤ ∑ |R i| ≤ |D|`.
-/

open SimpleGraph Finset

namespace OMA

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def vzP {k : ℕ} (D : Finset (α × β)) (c : α → Fin k) (i : Fin k) : Finset β :=
  (D.filter (fun p => c p.1 = i)).image Prod.snd

def vzR {k : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj] (D : Finset (α × β)) (c : α → Fin k)
    (i : Fin k) : Finset β :=
  univ.filter (fun y => y ∈ vzP D c i ∨ ∀ z ∈ vzP D c i, ¬ H.Adj y z)

lemma vz_bg_key (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj]
    (D : Finset (α × β)) (hD : (G □ H).IsDominating (D : Set (α × β)))
    (k : ℕ) (hk : k ≤ G.dominationNumber)
    (c : α → Fin k) (hc : ∀ x y, x ≠ y → c x = c y → G.Adj x y) :
    k * H.dominationNumber ≤ D.card := by
  have s1 (i : Fin k) : H.dominationNumber ≤ (vzR H D c i).card := by
    refine dominationNumber_le_of_isDominating H _ fun y => ?_
    by_cases h : y ∈ vzR H D c i
    · exact .inl (mem_coe.2 h)
    · simp only [vzR, mem_filter, mem_univ, true_and, not_or, not_forall, not_not] at h
      obtain ⟨-, z, hz, hyz⟩ := h
      exact .inr ⟨z, mem_coe.2 (mem_filter.2 ⟨mem_univ _, .inl hz⟩), hyz⟩
  have s3 (y : β) : (univ.filter (fun i => y ∈ vzR H D c i)).card ≤
      (D.filter (fun p => p.2 = y)).card := by
    set F := D.filter (fun p => p.2 = y)
    set W := univ.filter (fun i => y ∈ vzR H D c i)
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x0⟩⟩
    · have h0 : G.dominationNumber = 0 := Nat.le_zero.1
        (dominationNumber_le_of_isDominating G ∅ fun v => (IsEmpty.false v).elim)
      have := card_le_univ W
      rw [Fintype.card_fin] at this
      omega
    let s : Fin k → α := fun i => if h : ∃ x, c x = i then h.choose else x0
    have hdom : G.IsDominating (↑(F.image Prod.fst ∪ (univ \ W).image s) : Set α) := fun x => by
      by_cases hx : c x ∈ W
      · have hR := (mem_filter.1 (mem_filter.1 hx).2).2
        by_cases hyP : y ∈ vzP D c (c x)
        · obtain ⟨⟨w, z⟩, hw, hzy⟩ := mem_image.1 hyP
          obtain ⟨hwD, hcw⟩ := mem_filter.1 hw
          have hwF : w ∈ F.image Prod.fst := mem_image.2 ⟨(w, z), mem_filter.2 ⟨hwD, hzy⟩, rfl⟩
          by_cases hxw : x = w
          · subst hxw
            exact .inl (mem_coe.2 (mem_union_left _ hwF))
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ hwF), hc x w hxw hcw.symm⟩
        · have hA := hR.resolve_left hyP
          rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
          · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
          · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
            · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
                ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
            · exact (hA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw,
                congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · have hex : ∃ x', c x' = c x := ⟨x, rfl⟩
        have hs : s (c x) = hex.choose := dif_pos hex
        have hcs : c (s (c x)) = c x := hs ▸ hex.choose_spec
        have hmem : s (c x) ∈ (univ \ W).image s :=
          mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hx⟩)
        by_cases hxs : x = s (c x)
        · refine .inl (mem_coe.2 (mem_union_right _ ?_))
          rw [hxs]
          exact hmem
        · exact .inr ⟨_, mem_coe.2 (mem_union_right _ hmem), hc x _ hxs hcs.symm⟩
    have h1 := dominationNumber_le_of_isDominating G _ hdom
    have h2 := card_union_le (F.image Prod.fst) ((univ \ W).image s)
    have h3 : ((univ \ W).image s).card ≤ (univ \ W).card := card_image_le
    have h4 : (univ \ W).card + W.card = (univ : Finset (Fin k)).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h5 : (F.image Prod.fst).card ≤ F.card := card_image_le
    rw [card_univ, Fintype.card_fin] at h4
    omega
  have e (i : Fin k) :
      (vzR H D c i).card = (univ.filter (fun y => y ∈ vzR H D c i)).card := by
    rw [filter_mem_eq_inter, univ_inter]
  have s4 : ∑ i, (vzR H D c i).card ≤ D.card := by
    rw [sum_congr rfl fun i _ => e i]
    exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge)
  have h := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => s1 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- A graph with domination number two has no dominating vertex, so after making a largest
clique and its complement complete, still no vertex dominates. -/
lemma vz_two_le (G : SimpleGraph α) (hG : G.dominationNumber = 2) (A : Finset α)
    (hA : G.IsClique (A : Set α))
    (hmax : ∀ w, w ∉ A → ¬ G.IsClique (insert w A : Set α)) :
    2 ≤ (SimpleGraph.fromRel fun x y => G.Adj x y ∨ (x ∈ A ↔ y ∈ A)).dominationNumber := by
  set G' := SimpleGraph.fromRel fun x y => G.Adj x y ∨ (x ∈ A ↔ y ∈ A)
  have key : ∀ w, ∃ y, y ≠ w ∧ ¬ G'.Adj y w := by
    intro w
    by_cases hw : w ∈ A
    · by_contra hcon
      push Not at hcon
      have hdom : G.IsDominating (({w} : Finset α) : Set α) := by
        intro y
        by_cases hyw : y = w
        · exact .inl (by simp [hyw])
        · refine .inr ⟨w, by simp, ?_⟩
          by_contra hn
          have hyA : y ∉ A := fun hy => hn (hA hy hw hyw)
          have := hcon y hyw
          rw [fromRel_adj] at this
          obtain ⟨-, h⟩ := this
          rcases h with (h | h) | (h | h)
          · exact hn h
          · exact hyA (h.2 hw)
          · exact hn h.symm
          · exact hyA (h.1 hw)
      have := dominationNumber_le_of_isDominating G _ hdom
      simp at this
      omega
    · have hnc := hmax w hw
      rw [isClique_insert] at hnc
      push Not at hnc
      obtain ⟨y, hyA, hwy, hn⟩ := hnc hA
      refine ⟨y, hwy.symm, ?_⟩
      rw [fromRel_adj]
      rintro ⟨-, (h | h) | (h | h)⟩
      · exact hn h.symm
      · exact hw (h.1 hyA)
      · exact hn h
      · exact hw (h.2 hyA)
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber G'
  by_contra hlt
  have hc1 : D.card ≤ 1 := by omega
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := dominationNumber_le_of_isDominating G ∅ fun v => (IsEmpty.false v).elim
    simp at this
    omega
  rcases Finset.card_le_one_iff_subset_singleton.1 hc1 with ⟨w, hw⟩
  obtain ⟨y, hyw, hyn⟩ := key w
  rcases hD y with h | ⟨w', hw', hadj⟩
  · exact hyw (Finset.mem_singleton.1 (hw (mem_coe.1 h)))
  · have : w' = w := Finset.mem_singleton.1 (hw (mem_coe.1 hw'))
    exact hyn (this ▸ hadj)

end OMA

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H1 := by
  intro α β _ _ _ _ G H hG
  classical
  obtain ⟨A, hAmem, hAmax⟩ := (univ.powerset.filter
    (fun s : Finset α => G.IsClique (s : Set α))).exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  have hA : G.IsClique (A : Set α) := (mem_filter.1 hAmem).2
  have hmax : ∀ w, w ∉ A → ¬ G.IsClique (insert w A : Set α) := by
    intro w hw hcl
    have := hAmax (insert w A) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), by
      rw [coe_insert]; exact hcl⟩)
    rw [card_insert_of_notMem hw] at this
    omega
  set G' := SimpleGraph.fromRel fun x y => G.Adj x y ∨ (x ∈ A ↔ y ∈ A)
  have h2 := OMA.vz_two_le G hG A hA hmax
  let c : α → Fin 2 := fun x => if x ∈ A then 0 else 1
  have hc : ∀ x y, x ≠ y → c x = c y → G'.Adj x y := by
    intro x y hxy hcxy
    rw [fromRel_adj]
    refine ⟨hxy, .inl (.inr ?_)⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [c]
  have hle : ∀ x y, G.Adj x y → G'.Adj x y := fun x y h =>
    (fromRel_adj _ x y).2 ⟨h.ne, .inl (.inl h)⟩
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hD' : (G' □ H).IsDominating (D : Set (α × β)) := fun v =>
    (hD v).imp id fun ⟨w, hw, h⟩ => ⟨w, hw, by
      rcases boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact boxProd_adj.2 (.inl ⟨hle _ _ h1, h2⟩)
      · exact boxProd_adj.2 (.inr ⟨h1, h2⟩)⟩
  have := OMA.vz_bg_key G' H D hD' 2 h2 c hc
  rw [hG, ← hDc]
  exact this
