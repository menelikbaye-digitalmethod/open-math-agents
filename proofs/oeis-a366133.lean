import OMAStatements.S_oeis_a366133
import Mathlib

/-! Each entry is `C(n, k)` times an integer, so it suffices that `p ∣ C(p, k)` for `0 < k < p`,
and `2 ^ m ∣ C(2 ^ m, k)` for odd `k`, from `2 ^ m * C(2 ^ m - 1, k - 1) = C(2 ^ m, k) * k`. -/

open OMA.S_oeis_a366133 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366133.main := by
  refine ⟨fun p k hp hk hkp => ?_, fun m k hk _ hodd => ?_⟩ <;>
    refine Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 ?_) _
  · exact hp.dvd_choose_self hk.ne' hkp
  · have h := Nat.add_one_mul_choose_eq (2 ^ m - 1) (k - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)), Nat.sub_add_cancel hk] at h
    exact (Nat.Coprime.pow_left m (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_right ⟨_, h.symm⟩
