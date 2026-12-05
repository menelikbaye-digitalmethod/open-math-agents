import OMAStatements.S_oeis_a100759
import Mathlib

namespace OMA.R_oeis_a100759_R1

open OMA.S_oeis_a100759

/-- Every prime lies in some finite initial list of terms. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ k : ℕ, p ∈ seqList k

/-- The list of the first k terms has length k. -/
def H2 : Prop := ∀ k : ℕ, (seqList k).length = k

/-- Initial lists are prefixes of longer ones. -/
def H3 : Prop := ∀ k m : ℕ, k ≤ m → seqList k <+: seqList m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a100759.main := by
  intro h1 h2 h3 p hp
  obtain ⟨k, hk⟩ := h1 p hp
  obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
  have hik' : i < k := by rw [h2] at hi; exact hi
  have hpre := h3 (i + 1) k (by omega)
  have hl : i < (seqList (i + 1)).length := by rw [h2]; omega
  refine ⟨i + 1, by omega, ?_⟩
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hl, hpre.getElem hl]
  exact hik

end OMA.R_oeis_a100759_R1
