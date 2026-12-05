import OMAStatements.S_mo_504524
import Mathlib

namespace OMA.P_mo_504524

open scoped symmDiff
open OMA.S_mo_504524

def L1 : List (Fin 4) := [0, 1, 2, 3]
def L2 : List (Fin 4) := [0, 1, 3, 2]
def L3 : List (Fin 4) := [0, 2, 1, 3]

def C1 : EdgeFamily (Fin 4) := cycleEdges L1
def C2 : EdgeFamily (Fin 4) := cycleEdges L2
def C3 : EdgeFamily (Fin 4) := cycleEdges L3

def Phi : Set (EdgeFamily (Fin 4)) := {C | C = C1 ∨ C = C2 ∨ C = C3}

def S : Set (EdgeFamily (Fin 4)) := {C | C = ∅ ∨ C = C1 ∨ C = C2 ∨ C = C3}

lemma hdeg (v : Fin 4) : ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard = 3 := by
  have : (⊤ : SimpleGraph (Fin 4)).neighborSet v = ↑((Finset.univ : Finset (Fin 4)).erase v) := by
    ext w
    simp [eq_comm]
  rw [this, Set.ncard_coe_finset]
  simp

lemma edge_top : ∀ a b : Fin 4, a ≠ b → s(a, b) ∈ C1 ∨ s(a, b) ∈ C2 := by decide

lemma cyc_edges (L : List (Fin 4)) (h : ∀ e ∈ cycleEdges L, ¬ e.IsDiag) :
    ∀ e ∈ cycleEdges L, e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
  intro e he
  rw [SimpleGraph.edgeSet_top]
  exact h e he

lemma cyc1 : IsCycle (⊤ : SimpleGraph (Fin 4)) C1 :=
  ⟨L1, by decide, by decide, rfl, cyc_edges L1 (by decide)⟩
lemma cyc2 : IsCycle (⊤ : SimpleGraph (Fin 4)) C2 :=
  ⟨L2, by decide, by decide, rfl, cyc_edges L2 (by decide)⟩
lemma cyc3 : IsCycle (⊤ : SimpleGraph (Fin 4)) C3 :=
  ⟨L3, by decide, by decide, rfl, cyc_edges L3 (by decide)⟩

lemma hcyc : ∀ C ∈ Phi, IsCycle (⊤ : SimpleGraph (Fin 4)) C := by
  rintro C (rfl | rfl | rfl)
  · exact cyc1
  · exact cyc2
  · exact cyc3

lemma hcov : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ∃ C ∈ Phi, e ∈ C := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    intro he
    have hab : a ≠ b := by simpa using he
    rcases edge_top a b hab with h | h
    · exact ⟨C1, Or.inl rfl, h⟩
    · exact ⟨C2, Or.inr (Or.inl rfl), h⟩

lemma clos (C : EdgeFamily (Fin 4)) (h : InClosure Phi C) : C ∈ S := by
  apply h S
  · rintro D (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · rintro A (rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl) <;> show _ ∨ _ ∨ _ ∨ _ <;> decide

lemma single (C : EdgeFamily (Fin 4)) (h : IsCycle (⊤ : SimpleGraph (Fin 4)) C) :
    IsDisjointUnion (⊤ : SimpleGraph (Fin 4)) C := by
  refine ⟨[C], ?_, ?_, ?_⟩
  · intro D hD
    rw [List.mem_singleton] at hD
    rw [hD]; exact h
  · exact List.pairwise_singleton _ _
  · simp

lemma hdu : ∀ C, InClosure Phi C → IsDisjointUnion (⊤ : SimpleGraph (Fin 4)) C := by
  intro C h
  rcases clos C h with rfl | rfl | rfl | rfl
  · exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
  · exact single _ cyc1
  · exact single _ cyc2
  · exact single _ cyc3

lemma ov (C : EdgeFamily (Fin 4)) (h : InClosure Phi C) :
    overlap C C1 = 0 ∨ overlap C C1 = 2 ∨ overlap C C1 = 4 := by
  rcases clos C h with rfl | rfl | rfl | rfl <;> unfold overlap <;> decide

end OMA.P_mo_504524

open OMA.S_mo_504524 OMA.P_mo_504524 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504524.main) := by
  intro h
  obtain ⟨Ω, hΩ, h2, h0⟩ := h (Fin 4) ⊤ hdeg Phi hcyc hcov hdu C1 (Or.inl rfl) (by decide)
  have hnn : ∀ C ∈ Ω, 0 ≤ overlap C C1 * (overlap C C1 - 1) := by
    intro C hC
    rcases ov C (hΩ C hC) with e | e | e <;> rw [e] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  have hk : ∀ C ∈ Ω, overlap C C1 = 0 := by
    intro C hC
    have := hz C hC
    rcases ov C (hΩ C hC) with e | e | e
    · exact e
    · rw [e] at this; norm_num at this
    · rw [e] at this; norm_num at this
  rw [Finset.sum_eq_zero hk] at h2
  norm_num at h2
