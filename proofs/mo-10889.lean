import OMAStatements.S_mo_10889
import Mathlib

open OMA.S_mo_10889

namespace OMA.P_mo_10889

/-- If the threshold reaches the larger mass, both masses give a collision. -/
private theorem threshold_lt_larger {c d T : ℕ} (hcd : c < d)
    (recover : CanRecover c d T) : T < d := by
  by_contra! hdT
  let x : Fin (T + 1) × Fin (T + 1) := (⟨d, by omega⟩, ⟨0, by omega⟩)
  let y : Fin (T + 1) × Fin (T + 1) := (⟨0, by omega⟩, ⟨c, by omega⟩)
  have hxy : x = y := recover (by simp [x, y, Nat.mul_comm c d])
  have hd : d = 0 := congrArg Fin.val (congrArg Prod.fst hxy)
  omega

/-- For coprime masses, reducing modulo the larger mass recovers the first count. -/
private theorem recover_of_coprime {a b T : ℕ} (hab : a.Coprime b) (hT : T < b) :
    CanRecover a b T := by
  intro x y h
  change a * x.1.val + b * x.2.val = a * y.1.val + b * y.2.val at h
  have hm : a * x.1.val ≡ a * y.1.val [MOD b] := by
    unfold Nat.ModEq
    simpa using congrArg (fun n : ℕ => n % b) h
  have hmod := Nat.ModEq.cancel_left_of_coprime hab.symm.gcd_eq_one hm
  have hx : x.1.val < b := lt_of_lt_of_le x.1.isLt (by omega)
  have hy : y.1.val < b := lt_of_lt_of_le y.1.isLt (by omega)
  have hval : x.1.val = y.1.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hmod
  apply Prod.ext
  · exact Fin.ext hval
  · apply Fin.ext
    rw [hval] at h
    exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel h)

end OMA.P_mo_10889

open OMA.P_mo_10889

theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  intro L M a b hab maximal c d T hcd recover
  rcases hab with ⟨hLa, hab, hbM⟩
  rcases hcd with ⟨_, hcd, hdM⟩
  have topAdmissible : Admissible L M (M - 2) (M - 1) :=
    ⟨by omega, by omega, by omega⟩
  have adjacent : M - 1 = M - 2 + 1 := by omega
  have topCoprime : (M - 2).Coprime (M - 1) := by
    rw [adjacent]
    simp
  have bound : (M - 2) * (M - 1) ≤ a * b := calc
    _ = Nat.lcm (M - 2) (M - 1) := topCoprime.lcm_eq_mul.symm
    _ ≤ Nat.lcm a b := maximal _ _ topAdmissible
    _ ≤ a * b := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b)
  have ha : a = M - 2 := by
    by_contra h
    have strict : a * b < (M - 2) * (M - 1) := calc
      a * b < (M - 2) * b := mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact (not_lt_of_ge bound) strict
  have hb : b = M - 1 := by omega
  have hT := threshold_lt_larger hcd recover
  rw [ha, hb]
  exact recover_of_coprime topCoprime (by omega)
