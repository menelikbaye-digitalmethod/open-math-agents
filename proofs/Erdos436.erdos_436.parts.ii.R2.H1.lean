import OMAReductions.R_Erdos436_erdos_436_parts_ii_R2
import Mathlib

-- Step Erdos436.erdos_436.parts.ii.R2.H1: hypothesis H1 of reduction Erdos436.erdos_436.parts.ii.R2
-- Credit: @muhuuh
-- The eventual bound r(k,3,p) ≤ N over large primes holds eventually in atTop ⊓ 𝓟 {primes},
-- so the limsup is ≤ N < ⊤.

open Filter

theorem OMA.solution : OMA.R_Erdos436_erdos_436_parts_ii_R2.H1 := by
  intro h k hk hodd
  obtain ⟨N, hN⟩ := h k hk hodd
  have hev : ∀ᶠ p in atTop ⊓ 𝓟 {p : ℕ | p.Prime}, Erdos436.r k 3 p ≤ (N : ℕ∞) :=
    Filter.eventually_inf_principal.mpr hN
  have hle : Erdos436.runLimsup k 3 ≤ (N : ℕ∞) := by
    unfold Erdos436.runLimsup
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top N)
