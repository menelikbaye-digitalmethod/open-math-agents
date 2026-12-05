import OMAStatements.S_mo_483398
import Mathlib

-- Take G = S_3^(N+1): nonabelian, |G| = 6^(N+1) > N+1, and g^6 = 1 for every g,
-- so ord(g) <= 6 <= 10 <= 10 log_2 |G| because |G| >= 2.

open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_483398.main := fun N => by
  have h := Nat.lt_pow_self (n := N+1) (Fintype.one_lt_card (α := Perm (Fin 3)))
  refine ⟨Fin (N+1) → Perm (Fin 3), Pi.group, inferInstance, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin]
  refine ⟨by omega, ⟨fun _ => swap 0 1, fun _ => swap 1 2,
    fun h => by simpa [swap_apply_def] using congr($h 0 0)⟩, fun g => ?_⟩
  have : (orderOf g : ℝ) ≤ 6 := mod_cast orderOf_le_of_pow_eq_one (by simp)
    (funext fun i => (by decide +kernel : ∀ σ : Perm (Fin 3), σ ^ 6 = 1) _)
  linarith [Real.logb_self_eq_one one_lt_two, Real.logb_le_logb_of_le one_lt_two two_pos
    (Nat.ofNat_le_cast.2 (Nat.lt_of_le_of_lt N.succ_pos h))]
