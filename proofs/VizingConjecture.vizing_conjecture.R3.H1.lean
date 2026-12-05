import OMAReductions.R_VizingConjecture_vizing_conjecture_R3
import Mathlib

/-!
# Barcalkin and German (1979): Vizing's inequality for clique-partitionable factors

Credit: @mht77

Let `c` split the vertices of `G` into `k = γ(G)` cliques and let `D` dominate `G □ H`.
For a colour `i` let `P i` be the projection to `H` of the part of `D` over the clique `i`, and
`R i` the vertices of `H` that lie in `P i` or have no neighbour in `P i`. Each `R i` dominates
`H`, so `|R i| ≥ γ(H)`. For a fixed vertex `y` of `H`, let `W` be the colours `i` with
`y ∈ R i`. The first coordinates of the row `D ∩ (G × {y})`, together with one vertex from each
clique whose colour is not in `W`, dominate `G`: a clique meeting the row is dominated by that
vertex of the row, and a vertex `(x, y)` with no neighbour of `P (c x)` above it can only be
dominated inside the row. Hence `k ≤ |D_y| + k - |W|`. Summing `|W| ≤ |D_y|` over `y` gives
`k γ(H) ≤ ∑ |R i| ≤ |D|`.
-/

open SimpleGraph Finset

namespace OMA

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def bgP {k : ℕ} (D : Finset (α × β)) (c : α → Fin k) (i : Fin k) : Finset β :=
  (D.filter (fun p => c p.1 = i)).image Prod.snd

def bgR {k : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj] (D : Finset (α × β)) (c : α → Fin k)
    (i : Fin k) : Finset β :=
  univ.filter (fun y => y ∈ bgP D c i ∨ ∀ z ∈ bgP D c i, ¬ H.Adj y z)

lemma bg_key (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj]
    (D : Finset (α × β)) (hD : (G □ H).IsDominating (D : Set (α × β)))
    (c : α → Fin G.dominationNumber) (hc : ∀ x y, x ≠ y → c x = c y → G.Adj x y) :
    G.dominationNumber * H.dominationNumber ≤ D.card := by
  have s1 (i : Fin G.dominationNumber) : H.dominationNumber ≤ (bgR H D c i).card := by
    refine dominationNumber_le_of_isDominating H _ fun y => ?_
    by_cases h : y ∈ bgR H D c i
    · exact .inl (mem_coe.2 h)
    · simp only [bgR, mem_filter, mem_univ, true_and, not_or, not_forall, not_not] at h
      obtain ⟨-, z, hz, hyz⟩ := h
      exact .inr ⟨z, mem_coe.2 (mem_filter.2 ⟨mem_univ _, .inl hz⟩), hyz⟩
  have s3 (y : β) : (univ.filter (fun i => y ∈ bgR H D c i)).card ≤
      (D.filter (fun p => p.2 = y)).card := by
    set F := D.filter (fun p => p.2 = y)
    set W := univ.filter (fun i => y ∈ bgR H D c i)
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x0⟩⟩
    · have h0 : G.dominationNumber = 0 := Nat.le_zero.1
        (dominationNumber_le_of_isDominating G ∅ fun v => (IsEmpty.false v).elim)
      have := card_le_univ W
      rw [Fintype.card_fin] at this
      omega
    let s : Fin G.dominationNumber → α := fun i => if h : ∃ x, c x = i then h.choose else x0
    have hdom : G.IsDominating (↑(F.image Prod.fst ∪ (univ \ W).image s) : Set α) := fun x => by
      by_cases hx : c x ∈ W
      · have hR := (mem_filter.1 (mem_filter.1 hx).2).2
        by_cases hyP : y ∈ bgP D c (c x)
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
    have h4 : (univ \ W).card + W.card = (univ : Finset (Fin G.dominationNumber)).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h5 : (F.image Prod.fst).card ≤ F.card := card_image_le
    rw [card_univ, Fintype.card_fin] at h4
    omega
  have e (i : Fin G.dominationNumber) :
      (bgR H D c i).card = (univ.filter (fun y => y ∈ bgR H D c i)).card := by
    rw [filter_mem_eq_inter, univ_inter]
  have s4 : ∑ i, (bgR H D c i).card ≤ D.card := by
    rw [sum_congr rfl fun i _ => e i]
    exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge)
  have h := sum_le_sum (s := (univ : Finset (Fin G.dominationNumber))) fun i _ => s1 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end OMA

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3.H1 := by
  intro α β _ _ _ _ G H ⟨c, hc⟩
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  exact hDc ▸ OMA.bg_key G H D hD c hc
