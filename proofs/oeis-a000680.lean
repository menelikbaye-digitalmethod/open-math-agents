import OMAStatements.S_oeis_a000680
open OMA.S_oeis_a000680
-- Original proof: @Solfanbtc.
-- 2^n * (a n + 2^n) = (2n)! + 4^n; composite 2n+1 has a small odd prime factor dividing (2n)!,
-- prime 2n+1 gives (2n)! = -1 (Wilson) and 2^(2n) = 1 (Fermat).
theorem OMA.solution : type_of% @OMA.S_oeis_a000680.main := fun n hn => by
  have e : 2 ^ n * (a n + 2 ^ n) = (2 * n).factorial + 2 ^ (2 * n) := by
    rw [mul_add, a, Nat.mul_div_cancel', ← pow_add, two_mul]
    simpa [Nat.mul_comm] using Nat.prod_factorial_dvd_factorial_sum (Finset.range n) (fun _ => 2)
  refine ⟨fun h => Nat.prime_def_minFac.2 ⟨by omega, (Nat.minFac_le (by omega)).antisymm (not_lt.1 fun l => ?_)⟩, fun hp => ?_⟩
  · have q := Nat.minFac_prime (show 2 * n + 1 ≠ 1 by omega)
    have m := Nat.minFac_dvd (2 * n + 1)
    have := (Nat.dvd_add_right (Nat.dvd_factorial q.pos (by omega))).1 (e ▸ dvd_mul_of_dvd_right (m.trans h) _)
    rw [(Nat.prime_dvd_prime_iff_eq q Nat.prime_two).1 (q.dvd_of_dvd_pow this)] at m
    omega
  · have := Fact.mk hp
    refine (((Nat.coprime_two_right.2 (odd_two_mul_add_one n)).pow_right n).dvd_mul_left).1 ?_
    rw [e, ← ZMod.natCast_eq_zero_iff]
    have w := ZMod.wilsons_lemma (p := 2 * n + 1)
    have f := ZMod.pow_card_sub_one_eq_one (p := 2 * n + 1) (a := 2) fun c => by
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 (2 * n + 1)).1 (by exact_mod_cast c))
      omega
    simp only [Nat.add_sub_cancel] at w f
    push_cast
    rw [w, f]
    ring
