import OMAStatements.S_oeis_a218980

open OMA.S_oeis_a218980

theorem OMA.solution : type_of% @OMA.S_oeis_a218980.main := by
  refine Set.infinite_iff_exists_gt.2 fun n => ?_
  obtain ⟨p, hp, hpr, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 5) (q := 3) (a := 2) (by decide) (by decide)
  refine ⟨p, ⟨by omega, ?_⟩, by omega⟩
  rintro ⟨x, y, z, hx, hy, hz, e, h⟩
  have s (u) : sigma u = ∑ i ∈ u.properDivisors, i + u := by
    rw [sigma, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  -- Each proper divisor contributes to the sum left after subtracting u.
  have bound {u d : ℕ} (hd : d ∣ u) (hlt : d < u) : d ≤ ∑ i ∈ u.properDivisors, i :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.2 ⟨hd, hlt⟩)
  have k (u : ℕ) : (1 < u → 1 ≤ ∑ i ∈ u.properDivisors, i) ∧
      (3 < u → 3 ∣ u → 3 ≤ ∑ i ∈ u.properDivisors, i) :=
    ⟨bound (one_dvd u), fun hlt hd => bound hd hlt⟩
  rw [s, hpr.properDivisors] at h
  simp only [s, Finset.sum_singleton] at h
  have := k x
  have := k y
  have := k z
  unfold Nat.ModEq at hm
  omega
