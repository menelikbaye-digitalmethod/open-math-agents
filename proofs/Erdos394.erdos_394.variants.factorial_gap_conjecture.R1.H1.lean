import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1
import Mathlib

/-!
The witness m bounds t k (n!) from above; since no positive u ≤ m + 1 works for k - 1 and the
defining set for k - 1 is nonempty (it contains n!), t (k - 1) (n!) ≥ m + 2.
-/

open scoped Nat in
theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hk⟩ := h (N + 1)
  refine ⟨n, ?_, by omega⟩
  intro k hk2 hkn
  obtain ⟨m, hm0, hdvd, hno⟩ := hk k hk2 hkn
  have hle : Erdos394.t k (n !) ≤ m := Nat.sInf_le ⟨hm0, hdvd⟩
  have hne : {m' : ℕ | 0 < m' ∧ n ! ∣ ∏ i ∈ Finset.range (k - 1), (m' + i)}.Nonempty := by
    refine ⟨n !, Nat.factorial_pos n, ?_⟩
    have hmem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    have := Finset.dvd_prod_of_mem (fun i => n ! + i) hmem
    simpa using this
  have hge : m + 2 ≤ Erdos394.t (k - 1) (n !) := by
    refine le_csInf hne ?_
    rintro u ⟨hu0, hudvd⟩
    by_contra hlt
    exact hno u hu0 (by omega) hudvd
  omega
