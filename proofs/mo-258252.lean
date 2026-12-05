import OMAStatements.S_mo_258252
import Mathlib

namespace OMA.S_mo_258252

set_option maxRecDepth 1000000 in
lemma fin_check : ∀ d ∈ idoneal65, ∃ m ∈ [4,8,3,7,11,19], ∀ a < m, ∀ b < m, (a*a+d*(b*b)+1) % m ≠ 0 := by
  decide +kernel

end OMA.S_mo_258252

set_option maxRecDepth 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  intro h
  obtain ⟨N, hN⟩ := h
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 35112) (a := 35111) (isUnit_iff_exists_inv.2 ⟨35111, by decide +kernel⟩) N
  obtain ⟨d, hd, x, y, hxy⟩ := hN p hp hpN
  obtain ⟨m, hm, hc⟩ := OMA.S_mo_258252.fin_check d hd
  have hmM : m ∣ 35112 := by
    simp at hm; rcases hm with h|h|h|h|h|h <;> subst h <;> decide
  have h1 : (p+1) % m = 0 := by
    have hh : p % 35112 = 35111 % 35112 := (ZMod.natCast_eq_natCast_iff' p 35111 35112).1 (by rw [hmod]; norm_num)
    have : (p+1) % 35112 = 0 := by omega
    exact Nat.mod_eq_zero_of_dvd ((hmM.trans (Nat.dvd_of_mod_eq_zero this)))
  have hX : p = x.natAbs^2 + d * y.natAbs^2 := by
    have : (p:ℤ) = (x.natAbs:ℤ)^2 + d*(y.natAbs:ℤ)^2 := by
      rw [hxy]; simp [Int.natAbs_sq]
    exact_mod_cast this
  have hmpos : 0 < m := by simp at hm; rcases hm with h|h|h|h|h|h <;> subst h <;> decide
  have e : (x.natAbs^2 + d*y.natAbs^2 + 1) ≡ ((x.natAbs%m)^2 + d*(y.natAbs%m)^2 + 1) [MOD m] := by
    have h1 := Nat.mod_modEq x.natAbs m
    have h2 := Nat.mod_modEq y.natAbs m
    exact ((h1.symm.pow 2).add ((Nat.ModEq.refl d).mul (h2.symm.pow 2))).add_right 1
  have := hc (x.natAbs % m) (Nat.mod_lt _ hmpos) (y.natAbs % m) (Nat.mod_lt _ hmpos)
  apply this
  have e2 : (x.natAbs^2 + d*y.natAbs^2 + 1) % m = ((x.natAbs%m)^2 + d*(y.natAbs%m)^2 + 1) % m := e
  rw [← hX] at e2
  rw [h1] at e2
  rw [← sq, ← sq]; exact e2.symm
