import OMAStatements.S_mo_347176
import Mathlib

namespace OMA.P_mo_347176
open OMA.S_mo_347176

abbrev E := EuclideanSpace ℝ (Fin 6)

/-- The plane spanned by the two normal vectors of the witness subspace. -/
noncomputable def W : Submodule ℝ E := Submodule.span ℝ {(!₂[0,-1,-1,-1,1,0] : E), (!₂[-1,-1,-1,-2,0,-1] : E)}

lemma finrank_pair_le (a b : E) : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  exact h.trans Finset.card_le_two

lemma sup_0_1 : Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 0 + (-1) * x 5 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,1,0,0,0,0] : E)) + (((1) * x 2 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((1) * x 3 + (1) * x 4 + (-2) * x 5 : ℝ) • (!₂[0,0,0,1,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 4 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_0_2 : Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 0 + (1) * x 2 + (-1) * x 3 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (-1) * x 2 : ℝ) • (!₂[0,1,0,0,0,0] : E)) + (((2) * x 2 + (-1) * x 3 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((1) * x 2 + (-1) * x 3 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-2) * x 2 + (1) * x 3 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 2 + (-1) * x 3 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_0_3 : Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 0 + (-1) * x 3 + (-1) * x 4 + (1) * x 5 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (-1) * x 2 + (1) * x 3 + (1) * x 4 + (-2) * x 5 : ℝ) • (!₂[0,1,0,0,0,0] : E)) + (((1) * x 2 + (-1) * x 3 + (1) * x 5 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((1) * x 2 + (-2) * x 3 + (-1) * x 4 + (3) * x 5 : ℝ) • (!₂[0,1,0,1,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-1) * x 2 + (1) * x 3 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 2 + (-2) * x 3 + (-1) * x 4 + (2) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_1_0 : Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 2 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((1) * x 3 + (1) * x 4 + (-2) * x 5 : ℝ) • (!₂[0,0,0,1,0,0] : E)) + (((1) * x 0 + (-1) * x 5 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,1,0,0,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 4 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_1_2 : Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((-1) * x 1 + (1) * x 2 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((-1) * x 0 + (-1) * x 1 + (1) * x 3 : ℝ) • (!₂[0,0,0,1,0,0] : E)) + (((-1) * x 0 + (1) * x 1 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((-1) * x 0 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 0 + (-1) * x 1 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 0 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_1_3 : Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 5 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((-1) * x 0 + (1) * x 3 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,0,0,1,0,0] : E)) + (((1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((-1) * x 0 + (1) * x 1 + (1) * x 4 : ℝ) • (!₂[0,1,0,1,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-1) * x 1 + (1) * x 5 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 0 + (1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_2_0 : Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((2) * x 2 + (-1) * x 3 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((1) * x 2 + (-1) * x 3 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)) + (((1) * x 0 + (1) * x 2 + (-1) * x 3 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (-1) * x 2 : ℝ) • (!₂[0,1,0,0,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-2) * x 2 + (1) * x 3 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 2 + (-1) * x 3 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_2_1 : Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((-1) * x 0 + (1) * x 1 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((-1) * x 0 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)) + (((-1) * x 1 + (1) * x 2 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((-1) * x 0 + (-1) * x 1 + (1) * x 3 : ℝ) • (!₂[0,0,0,1,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 0 + (-1) * x 1 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 0 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_2_3 : Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((-2) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 3 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)) + (((1) * x 0 + (1) * x 1 + (-1) * x 3 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((1) * x 0 + (2) * x 1 + (-1) * x 2 + (-1) * x 3 : ℝ) • (!₂[0,1,0,1,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 0 + (-1) * x 2 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 1 + (-1) * x 3 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_3_0 : Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 2 + (-1) * x 3 + (1) * x 5 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((1) * x 2 + (-2) * x 3 + (-1) * x 4 + (3) * x 5 : ℝ) • (!₂[0,1,0,1,0,1] : E)) + (((1) * x 0 + (-1) * x 3 + (-1) * x 4 + (1) * x 5 : ℝ) • (!₂[1,0,0,0,0,0] : E) + ((1) * x 1 + (-1) * x 2 + (1) * x 3 + (1) * x 4 + (-2) * x 5 : ℝ) • (!₂[0,1,0,0,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-1) * x 2 + (1) * x 3 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 2 + (-2) * x 3 + (-1) * x 4 + (2) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_3_1 : Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((-1) * x 0 + (1) * x 1 + (1) * x 4 : ℝ) • (!₂[0,1,0,1,0,1] : E)) + (((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 5 : ℝ) • (!₂[0,0,1,0,0,0] : E) + ((-1) * x 0 + (1) * x 3 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[0,0,0,1,0,0] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((-1) * x 1 + (1) * x 5 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((-1) * x 0 + (1) * x 1 + (1) * x 4 + (-1) * x 5 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

lemma sup_3_2 : Submodule.span ℝ {(!₂[1,0,1,0,1,0] : E), (!₂[0,1,0,1,0,1] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,0,0,1,0] : E), (!₂[0,0,0,0,0,1] : E)} ⊔ W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_sup.2 ⟨(((1) * x 0 + (1) * x 1 + (-1) * x 3 : ℝ) • (!₂[1,0,1,0,1,0] : E) + ((1) * x 0 + (2) * x 1 + (-1) * x 2 + (-1) * x 3 : ℝ) • (!₂[0,1,0,1,0,1] : E)) + (((-2) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 3 + (1) * x 4 : ℝ) • (!₂[0,0,0,0,1,0] : E) + ((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 5 : ℝ) • (!₂[0,0,0,0,0,1] : E)),
    Submodule.mem_sup.2 ⟨_, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, _, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    ((1) * x 0 + (-1) * x 2 : ℝ) • (!₂[0,-1,-1,-1,1,0] : E) + ((1) * x 1 + (-1) * x 3 : ℝ) • (!₂[-1,-1,-1,-2,0,-1] : E), Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
  ext m
  fin_cases m <;> simp <;> ring

end OMA.P_mo_347176

open OMA.S_mo_347176 OMA.P_mo_347176 in
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  have hW : Module.finrank ℝ W ≤ 2 := finrank_pair_le _ _
  have h6 : Module.finrank ℝ E = 6 := by simp
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  have hge : 6 ≤ 2 + 2 + Module.finrank ℝ W := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)} ⊔ Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)}) W
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℝ {(!₂[1,0,0,0,0,0] : E), (!₂[0,1,0,0,0,0] : E)}) (Submodule.span ℝ {(!₂[0,0,1,0,0,0] : E), (!₂[0,0,0,1,0,0] : E)})
    have h2b := h2.trans (add_le_add (finrank_pair_le _ _) (finrank_pair_le _ _))
    rw [sup_0_1, finrank_top, h6] at h1
    exact h1.trans (Nat.add_le_add_right h2b _)
  have hW2 : Module.finrank ℝ W = 2 :=
    le_antisymm hW (Nat.le_of_add_le_add_left (show 2 + 2 + 2 ≤ 2 + 2 + _ from hge))
  have h24 : 2 + Module.finrank ℝ Wᗮ = 2 + 4 :=
    (congrArg (fun t => t + Module.finrank ℝ Wᗮ) hW2).symm.trans (hsum.trans h6)
  have h4 : Module.finrank ℝ Wᗮ = 4 := Nat.add_left_cancel h24
  refine ⟨fun z => z, fun z => -z, Wᗮ, differentiable_id, differentiable_id.neg, h4, ?_, ?_⟩
  · intro i j hij
    rw [Submodule.orthogonal_orthogonal]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact sup_0_1
      | exact sup_0_2
      | exact sup_0_3
      | exact sup_1_0
      | exact sup_1_2
      | exact sup_1_3
      | exact sup_2_0
      | exact sup_2_1
      | exact sup_2_3
      | exact sup_3_0
      | exact sup_3_1
      | exact sup_3_2
  · intro z a b hmem
    rw [Submodule.mem_orthogonal] at hmem
    have h1 := hmem (!₂[0,-1,-1,-1,1,0] : E) (Submodule.subset_span (by simp))
    have h2 := hmem (!₂[-1,-1,-1,-2,0,-1] : E) (Submodule.subset_span (by simp))
    simp [PiLp.inner_apply, Fin.sum_univ_six, Complex.exp_re, Complex.exp_im, a, b] at h1 h2
    have hp : 0 < Real.exp z.re + Real.exp (-z.re) := by positivity
    have hc : (Real.exp z.re + Real.exp (-z.re)) * Real.cos z.im = 0 := by linarith
    have hs : (Real.exp z.re + Real.exp (-z.re)) * Real.sin z.im = 0 := by linarith
    have hc0 : Real.cos z.im = 0 := by
      rcases mul_eq_zero.1 hc with h | h
      · linarith
      · exact h
    have hs0 : Real.sin z.im = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · linarith
      · exact h
    have := Real.sin_sq_add_cos_sq z.im
    rw [hc0, hs0] at this
    norm_num at this
