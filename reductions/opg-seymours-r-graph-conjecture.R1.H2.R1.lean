import OMAReductions.R_opg_seymours_r_graph_conjecture_R1
import Mathlib

/-!
Goldberg's conjecture (`OMA.R_opg_seymours_r_graph_conjecture_R1.H2`): bounded-edge-degree theorem and Vizing vs multigraph split.

-- Credit: @lzvxck

Proves `OMA.R_opg_seymours_r_graph_conjecture_R1.H2` unconditionally whenever every adjacent vertex pair `{u, w}`
joined by an edge satisfies `deg(u) + deg(w) ≤ k + 1` (so every edge has strictly fewer than `k` adjacent other
edges in the line graph, yielding a proper `Fin k`-edge-coloring by greedy `Finset` induction), and splits the
remaining `k + 2 ≤ deg(u) + deg(w)` regime into simple graphs (`H1`, Vizing's theorem) and proper multigraphs
with parallel edges (`H2`, Chen–Jing–Zang theorem).
-/

namespace OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1

private lemma greedy_line_colorable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {k : ℕ} (hk : 0 < k) (A : Finset E)
    (hdeg : ∀ e ∈ A,
      ((A.erase e).filter fun f : E => ∃ v : V, v ∈ ends e ∧ v ∈ ends f).card < k) :
    ∃ c : E → Fin k,
      ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  revert hdeg
  refine Finset.induction_on A ?_ ?_
  · intro _
    exact ⟨fun _ => ⟨0, hk⟩, fun e he => by simp at he⟩
  · intro e₀ B he₀ ih hdeg
    have hdegB : ∀ e ∈ B,
        ((B.erase e).filter fun f : E => ∃ v : V, v ∈ ends e ∧ v ∈ ends f).card < k := by
      intro e heB
      have hsub : (B.erase e).filter (fun f : E => ∃ v : V, v ∈ ends e ∧ v ∈ ends f) ⊆
          (((insert e₀ B).erase e).filter fun f : E => ∃ v : V, v ∈ ends e ∧ v ∈ ends f) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfer, hadj⟩
        rcases Finset.mem_erase.mp hfer with ⟨hfne, hfB⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hfne, Finset.mem_insert_of_mem hfB⟩, hadj⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg e (Finset.mem_insert_of_mem heB))
    obtain ⟨c, hc⟩ := ih hdegB
    let N : Finset E := B.filter (fun f : E => ∃ v : V, v ∈ ends e₀ ∧ v ∈ ends f)
    have hN_sub : N ⊆ ((insert e₀ B).erase e₀).filter
        (fun f : E => ∃ v : V, v ∈ ends e₀ ∧ v ∈ ends f) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfB, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem hfB⟩, hadj⟩
      rintro rfl
      exact he₀ hfB
    have hN_lt : N.card < k :=
      lt_of_le_of_lt (Finset.card_le_card hN_sub) (hdeg e₀ (Finset.mem_insert_self e₀ B))
    let U : Finset (Fin k) := N.image c
    have hU_lt : U.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hN_lt
    have hex_col : ∃ col₀ : Fin k, col₀ ∉ U := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ U := fun x _ => hall x
      exact (not_le_of_gt hU_lt) (Finset.card_le_card hsub)
    rcases hex_col with ⟨col₀, hcol₀⟩
    refine ⟨fun e : E => if e = e₀ then col₀ else c e, ?_⟩
    intro e he f hf hef hadj
    dsimp only
    rcases Finset.mem_insert.mp he with rfl | heB <;>
      rcases Finset.mem_insert.mp hf with rfl | hfB
    · exact False.elim (hef rfl)
    · have hf_ne : f ≠ e := fun h => he₀ (h ▸ hfB)
      rw [if_pos rfl, if_neg hf_ne]
      have hfU : c f ∈ U := Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hfB, hadj⟩)
      intro heq
      rw [heq] at hcol₀
      exact hcol₀ hfU
    · rw [if_neg hef, if_pos rfl]
      have hadj_symm : ∃ v : V, v ∈ ends f ∧ v ∈ ends e := by
        rcases hadj with ⟨v, hv1, hv2⟩
        exact ⟨v, hv2, hv1⟩
      have heU : c e ∈ U := Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨heB, hadj_symm⟩)
      intro heq
      rw [← heq] at hcol₀
      exact hcol₀ heU
    · have he_ne : e ≠ e₀ := fun h => he₀ (h ▸ heB)
      have hf_ne : f ≠ e₀ := fun h => he₀ (h ▸ hfB)
      rw [if_neg he_ne, if_neg hf_ne]
      exact hc e heB f hfB hef hadj

private lemma bounded_edge_sum_colorable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e : E, ¬ (ends e).IsDiag) {k : ℕ} (hk : 5 ≤ k)
    (hsum : ∀ u w : V, u ≠ w → (∃ e : E, ends e = s(u, w)) →
      (Finset.univ.filter fun e : E => u ∈ ends e).card +
        (Finset.univ.filter fun e : E => w ∈ ends e).card ≤ k + 1) :
    ∃ c : E → Fin k, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  have : DecidableEq E := Classical.decEq E
  have hcol := greedy_line_colorable ends (by omega : 0 < k) Finset.univ ?_
  · rcases hcol with ⟨c, hc⟩
    exact ⟨c, fun e f hef hadj => hc e (Finset.mem_univ e) f (Finset.mem_univ f) hef hadj⟩
  · intro e _
    have hex_uw : ∀ z : Sym2 V, ∃ u w : V, z = s(u, w) := by
      intro z
      induction z using Sym2.ind with
      | h u w => exact ⟨u, w, rfl⟩
    rcases hex_uw (ends e) with ⟨u, w, he_eq⟩
    have huw : u ≠ w := by
      have hnd := hloop e
      rw [he_eq] at hnd
      simpa using hnd
    let Du : Finset E := Finset.univ.filter (fun f : E => u ∈ ends f)
    let Dw : Finset E := Finset.univ.filter (fun f : E => w ∈ ends f)
    have he_Du : e ∈ Du := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by rw [he_eq]; simp⟩
    have he_Dw : e ∈ Dw := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by rw [he_eq]; simp⟩
    have hDu_pos : 1 ≤ Du.card := Finset.card_pos.mpr ⟨e, he_Du⟩
    have hDw_pos : 1 ≤ Dw.card := Finset.card_pos.mpr ⟨e, he_Dw⟩
    have hDu_er : (Du.erase e).card = Du.card - 1 := Finset.card_erase_of_mem he_Du
    have hDw_er : (Dw.erase e).card = Dw.card - 1 := Finset.card_erase_of_mem he_Dw
    have hN_sub : (((Finset.univ : Finset E).erase e).filter
        fun f : E => ∃ v : V, v ∈ ends e ∧ v ∈ ends f) ⊆ (Du.erase e) ∪ (Dw.erase e) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_er, v, hv_e, hv_f⟩
      have hf_ne : f ≠ e := (Finset.mem_erase.mp hf_er).1
      rw [he_eq, Sym2.mem_iff] at hv_e
      rcases hv_e with rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hf_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hv_f⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hf_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hv_f⟩⟩)
    have hN_le1 := Finset.card_le_card hN_sub
    have hN_le2 : ((Du.erase e) ∪ (Dw.erase e)).card ≤ (Du.erase e).card + (Dw.erase e).card :=
      Finset.card_union_le _ _
    have hdeg_uw : Du.card + Dw.card ≤ k + 1 := hsum u w huw ⟨e, he_eq⟩
    omega

/-- Vizing's theorem for simple loopless graphs (`k ≥ 5`, `Δ + 1 ≤ k`) having an edge with endpoint degree sum `≥ k + 2`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∀ e f : E, e ≠ f → ends e ≠ ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

/-- Goldberg / Chen–Jing–Zang theorem for loopless multigraphs (`k ≥ 5`) with parallel edges and an edge of endpoint degree sum `≥ k + 2`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∃ e f : E, e ≠ f ∧ ends e = ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ ends hloop k hk hdeg hgold
  by_cases hbound : ∀ u w : V, u ≠ w → (∃ e : E, ends e = s(u, w)) →
      (Finset.univ.filter fun e : E => u ∈ ends e).card +
        (Finset.univ.filter fun e : E => w ∈ ends e).card ≤ k + 1
  · exact bounded_edge_sum_colorable ends hloop hk hbound
  · push Not at hbound
    rcases hbound with ⟨u, w, huw, he, hlt⟩
    have hheavy : ∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e : E => u ∈ ends e).card +
          (Finset.univ.filter fun e : E => w ∈ ends e).card :=
      ⟨u, w, huw, he, by omega⟩
    by_cases hsimple : ∀ e f : E, e ≠ f → ends e ≠ ends f
    · exact h1 V E ends hloop k hk hdeg hgold hheavy hsimple
    · push Not at hsimple
      exact h2 V E ends hloop k hk hdeg hgold hheavy hsimple

end OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1
