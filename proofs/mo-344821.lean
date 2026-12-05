import OMAStatements.S_mo_344821
import Mathlib
open OMA.S_mo_344821
theorem OMA.solution : type_of% @OMA.S_mo_344821.main := by
  intro N a b c ha hab hbc hc S T E
  have hsub : S ⊆ T := by
    intro d hd
    change d ∈ pieri N a (b-1) (c+1) at hd
    change d ∈ pieri N a b c
    simp only [pieri, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨hx, hy, hz, hw, hs⟩ := hd
    have : b ≤ d.1.val := by omega
    exact ⟨this, by omega, hz, hw, by omega⟩
  have hdif : T \ S = E := by
    ext d
    change d ∈ (pieri N a b c) \ (pieri N a (b-1) (c+1)) ↔ d ∈ (pieri N a b c).filter _
    simp only [Finset.mem_sdiff, Finset.mem_filter, pieri, Finset.mem_univ, true_and]
    omega
  refine ⟨hsub, hdif, ?_⟩
  have hsum := Finset.sum_sdiff_eq_sub hsub (f := fun d => ((tableaux d).card : ℤ))
  rw [hdif] at hsum
  linarith
