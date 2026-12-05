import FormalConjectures.ErdosProblems.«291»

/-! At (n=2cdot3^k), the only denominators divisible by (3^k) are
(3^k) and (2cdot3^k). Their quotients sum to a multiple of three. -/

open Erdos291 Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.parts.ii := by
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  let q := 3 ^ (b + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have divL {k} (hk : k ∈ Icc 1 (2 * q)) : k ∣ L (2 * q) := dvd_lcm (f := id) hk
  have htop := divL (k := 2 * q) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hbase : q ∣ 2 * q := dvd_mul_left _ _
  have h3 : 3 ∣ q := dvd_pow_self _ (by omega)
  have ha : 3 ∣ a (2 * q) := by
    unfold a
    rw [← sum_sdiff (show {q, 2 * q} ⊆ Icc 1 (2 * q) by simp [subset_iff]; omega),
      sum_pair (by omega), ← Nat.div_mul_div htop hbase]
    have hquo : 2 * q / q = 2 := Nat.mul_div_cancel _ hq
    rw [hquo]
    apply dvd_add (Finset.dvd_sum fun k hk => ?_) (by omega)
    have hi := mem_sdiff.mp hk
    have hnot : ¬ q ∣ k := by
      rintro ⟨j, rfl⟩
      have hbounds := mem_Icc.mp hi.1
      have hj : j ≤ 2 := by nlinarith
      interval_cases j <;> simp_all [Nat.mul_comm]
    have hprod : q ∣ k * (L (2 * q) / k) := by
      rw [Nat.mul_div_cancel' (divL hi.1)]
      exact hbase.trans htop
    have : 3 ∣ L (2 * q) / k := by
      by_contra hbad
      have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr hbad).pow_left (b + 1))
      exact hnot (hc.dvd_mul_right.mp hprod)
    exact this
  have hpos : 0 < L (2 * q) := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun k hk =>
    by have := (mem_Icc.mp hk).1; omega)
  refine ⟨2 * q, (by decide : 1 < 3).trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos) (Nat.dvd_gcd ha ((h3.trans hbase).trans htop))), ?_⟩
  have hpow : b + 1 < q := Nat.lt_pow_self (by decide)
  omega
