import OMAStatements.S_oeis_a394666

-- A prime 2n-1 > n cannot divide n!; n = 2..5 by computation. An odd composite 2n-1 = d*e with
-- 3 <= d, e and d + e <= n (fails only for 9 = 3*3, n = 5): d*e | d! * e! | (d+e)! | n!.
open OMA.S_oeis_a394666 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a394666.main := fun n hn => by
  refine ⟨fun h0 => ⟨by_contra fun h => ?_, fun hp => ?_⟩, fun ⟨h5, hnp⟩ => mod_eq_zero_of_dvd ?_⟩
  · interval_cases n <;> simp_all [a, factorial]
  · have := hp.dvd_factorial.mp (dvd_of_mod_eq_zero h0)
    omega
  obtain ⟨d, ⟨e, he⟩, hd2, hdm⟩ := exists_dvd_of_not_prime2 (by omega : 2 ≤ 2 * n - 1) hnp
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := odd_mul.mp (he ▸ ⟨n - 1, by omega⟩ : Odd (d * e))
  have : 2 * n = (2 * x + 1) * (2 * y + 1) + 1 := by omega
  exact he ▸ (mul_dvd_mul (dvd_factorial (by omega) le_rfl) (dvd_factorial (by omega) le_rfl)).trans ((factorial_mul_factorial_dvd_factorial_add _ _).trans (factorial_dvd_factorial (by rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> nlinarith)))
