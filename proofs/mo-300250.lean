import OMAStatements.S_mo_300250
import Mathlib
open OMA.S_mo_300250
noncomputable section
theorem OMA.solution : type_of% @OMA.S_mo_300250.main := by
 intro h
 have hz (k i : ℕ) (hi : k ≤ i) : PadicInt.toZModPow k ((2 : Z)^i) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,map_mul,map_pow,map_ofNat]
  have he : (2 : ZMod (2^k))^k = 0 := by exact_mod_cast ZMod.natCast_self (2^k)
  rw [he,zero_mul]
 let a : completed := ⟨fun i => (2:Z)^i, fun k => ⟨k,fun i hi => (hz k i hi).trans (hz k k le_rfl).symm⟩⟩
 obtain ⟨n,G,hG⟩ := h (LinearMap.mulLeft completed a)
 have he : a = inc n (G 1) := by simpa using hG
 have hf := (G 1).property (n+1) (Nat.le_succ n)
 change ((inc n (G 1)).val (n+1)) = ((inc n (G 1)).val n) at hf
 rw [← he] at hf
 change (2:Z)^(n+1) = 2^n at hf
 rw [pow_succ] at hf
 have hn : (2:Z)^n ≠ 0 := pow_ne_zero _ (by norm_num)
 exact hn (by linear_combination hf)
end
