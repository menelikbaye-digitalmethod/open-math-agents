import OMAStatements.S_mo_382508
import Mathlib
open OMA.S_mo_382508
namespace GraphSampler

def test {n : ℕ} (l u d : ℕ) (a : MatrixGraph n) : Prop :=
  (∀ i, l ≤ (graph a).degree i ∧ (graph a).degree i ≤ u) ∧
  ∀ i j : Fin n, ∃ k : Fin d, ((graph a).finsetWalkLength k.val i j).Nonempty

instance {n : ℕ} (l u d : ℕ) (a : MatrixGraph n) : Decidable (test l u d a) := by unfold test; infer_instance

def pool (n l u d : ℕ) : Finset (MatrixGraph n) := Finset.univ.filter (test l u d)

theorem correct {n l u d : ℕ} (a : MatrixGraph n) : a ∈ pool n l u d ↔ Valid l u d a := by
  simp only [pool, Finset.mem_filter, Finset.mem_univ, true_and, test, Valid]
  apply and_congr_right
  intro _
  constructor
  · intro h i j
    obtain ⟨k,p,hp⟩ := h i j
    have he : p.length = k.val := SimpleGraph.mem_finsetWalkLength_iff.mp hp
    exact ⟨p, he ▸ k.isLt⟩
  · intro h i j
    obtain ⟨p,hp⟩ := h i j
    exact ⟨⟨p.length,hp⟩,p,SimpleGraph.mem_finsetWalkLength_iff.mpr rfl⟩
end GraphSampler

theorem OMA.solution : type_of% @OMA.S_mo_382508.main := by
  refine ⟨GraphSampler.pool, ?_⟩
  intro n hn l u d
  refine ⟨fun a => GraphSampler.correct a, ?_⟩
  rintro ⟨a,ha⟩
  have hs : (GraphSampler.pool n l u d).Nonempty := ⟨a,(GraphSampler.correct a).mpr ha⟩
  refine ⟨PMF.uniformOfFinset _ hs, fun b => ?_⟩
  rw [PMF.uniformOfFinset_apply]
  by_cases hb : b ∈ GraphSampler.pool n l u d <;> simp [hb]
