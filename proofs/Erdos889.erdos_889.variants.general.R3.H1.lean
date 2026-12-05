import OMAReductions.R_Erdos889_erdos_889_variants_general_R3
import Mathlib

-- Step Erdos889.erdos_889.variants.general.R3.H1: hypothesis H1 of reduction Erdos889.erdos_889.variants.general.R3
-- Credit: @muhuuh
-- In ℕ∞, tending to ⊤ means: for every m < ⊤ eventually m < v_l(l, n). Write m as a natural; the core at
-- (l, m + 1) gives some k ≥ l with m + 1 ≤ v(n, k) ≤ v_l(l, n) = ⨆ k ≥ l, v(n, k).

open Filter

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R3.H1 := by
  intro hcore l
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha.ne
  filter_upwards [hcore l (m + 1)] with n hn
  obtain ⟨k, hk, hkv⟩ := hn
  have h1 : ((Erdos889.v n k : ℕ) : ℕ∞) ≤ Erdos889.v_l l n := by
    unfold Erdos889.v_l
    exact le_iSup₂ (f := fun k (_ : k ≥ l) => (Erdos889.v n k : ℕ∞)) k hk
  have h2 : ((m : ℕ) : ℕ∞) < ((Erdos889.v n k : ℕ) : ℕ∞) := by
    exact_mod_cast (by omega : m < Erdos889.v n k)
  exact lt_of_lt_of_le h2 h1
