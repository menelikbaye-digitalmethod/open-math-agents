import OMAStatements.S_oeis_a340880
import Mathlib

open OMA.S_oeis_a340880 Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a340880.main := by
  intro q N _
  have : NeZero N.natAbs := ⟨by simpa⟩
  have L n : R q (n+1) = ((1+q)^n-1) * R q n + (1+q)^(n*(n+1)/2) := by
    simp [R, sum_range_succ, mul_sum]
    congr! 1
    grind [prod_Ico_succ_top]
  have T n := Nat.triangle_succ (n+1)
  let s n := ![((1+q)^n : ZMod N.natAbs), (1+q)^(n*(n+1)/2), R q n]
  obtain ⟨i, j, l, h⟩ := Finite.wellQuasiOrdered Eq s
  have H : ∀ n ≥ i, s (n+(j-i)) = s n := Nat.le_induction (by simp [l.le, h]) fun n _ _ => by
    simp_all [s, pow_add, mul_comm, add_right_comm]
  exact ⟨j, j-i, by omega, by omega, fun n _ =>
    ((CharP.intCast_eq_intCast ..).1 (congrFun (H n (by omega)) 2)).of_dvd Int.dvd_natAbs_self⟩
