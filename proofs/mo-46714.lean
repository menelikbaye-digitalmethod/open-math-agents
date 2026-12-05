import OMAStatements.S_mo_46714
import Mathlib

/-!
If every finite-index normal subgroup `N` contains a normal subgroup `P` of index `p ^ k`, then
the index of `N` divides `p ^ k` (as `P ≤ N`), so it is itself a power of `p`. Conversely, if
every finite-index normal subgroup has `p`-power index, take `P = N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_46714.main := by
  intro G _ p hp
  constructor
  · intro h N hN hfin
    obtain ⟨P, _, ⟨k, hk⟩, hPN⟩ := h N hN hfin
    have hd : N.index ∣ p ^ k := hk ▸ Subgroup.index_dvd_of_le hPN
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 hd
    exact ⟨j, hj⟩
  · intro h N hN hfin
    exact ⟨N, hN, h N hN hfin, le_rfl⟩
