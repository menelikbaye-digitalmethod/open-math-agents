import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1
-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.infinitely_many_perfect.R1.H2.R1.H1`

We prove the Euler–Lagrange Mersenne primality criterion: for an odd prime `p`, if `M_p = 2^p - 1`
is composite, then its least prime factor `q = (mersenne p).minFac` satisfies:
1. `q * q ≤ M_p` (by `Nat.minFac_sq_le_self`);
2. `q ≡ 1 (mod 2p)`, because `2^p = 1` in `ZMod q` with `2 ≠ 1` forces `orderOf (2 : ZMod q) = p`,
   which divides `q - 1` by Fermat's Little Theorem (`ZMod.orderOf_dvd_card_sub_one`), while `q` is
   odd since `M_p` is odd;
3. `q ≡ 1` or `7 (mod 8)`, because `2 = 2^(p + 1) = (2^((p + 1) / 2))^2` in `ZMod q` makes `2` a
   quadratic residue modulo the odd prime `q` (`ZMod.exists_sq_eq_two_iff`).
-/

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1.H1 := by
  intro p hp hp_odd hfree
  by_contra hnp
  rcases hp_odd with ⟨m, rfl⟩
  have hp3 : 3 ≤ 2 * m + 1 := by
    have := hp.two_le
    omega
  have hM_ge : 7 ≤ mersenne (2 * m + 1) := by
    have hpow : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) hp3
    unfold mersenne
    omega
  set q := (mersenne (2 * m + 1)).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ mersenne (2 * m + 1) := Nat.minFac_dvd _
  have hq_sq : q * q ≤ mersenne (2 * m + 1) := by
    have h : q ^ 2 ≤ mersenne (2 * m + 1) := Nat.minFac_sq_le_self (by omega) hnp
    rw [sq] at h
    exact h
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd
    rcases hq_dvd with ⟨k, hk⟩
    rcases mersenne_odd.mpr (by omega : 2 * m + 1 ≠ 0) with ⟨r, hr⟩
    omega
  have hq_mod2 : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_ne2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2p : (2 : ZMod q) ^ (2 * m + 1) = 1 := by
    have h0 : ((2 ^ (2 * m + 1) - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ (2 * m + 1) - 1) q).mpr hq_dvd
    have hsub : (2 ^ (2 * m + 1) - 1) + 1 = 2 ^ (2 * m + 1) :=
      Nat.sub_add_cancel Nat.one_le_two_pow
    have hcast : (((2 ^ (2 * m + 1) - 1) + 1 : ℕ) : ZMod q) =
        ((2 ^ (2 * m + 1) : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) hsub
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, h0, zero_add] at hcast
    exact hcast.symm
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rw [Nat.cast_ofNat]; exact h0)
    have := Nat.le_of_dvd (by omega) h2dvd
    omega
  have h2_ne1 : (2 : ZMod q) ≠ 1 := by
    intro h1
    apply one_ne_zero (α := ZMod q)
    calc
      (1 : ZMod q) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [h1]
      _ = 0 := sub_self 1
  have hord : orderOf (2 : ZMod q) = 2 * m + 1 := by
    have hdvd : orderOf (2 : ZMod q) ∣ 2 * m + 1 := orderOf_dvd_of_pow_eq_one h2p
    have hne1 : orderOf (2 : ZMod q) ≠ 1 := fun h => h2_ne1 (orderOf_eq_one_iff.mp h)
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hp_dvd : 2 * m + 1 ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2_ne0
  have h2_dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 2 (2 * m + 1) := Nat.coprime_two_left.mpr ⟨m, rfl⟩
  have h2p_dvd : 2 * (2 * m + 1) ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hq_mod : q % (2 * (2 * m + 1)) = 1 := by
    rcases h2p_dvd with ⟨k, hk⟩
    have hq_eq : q = 1 + 2 * (2 * m + 1) * k := by omega
    rw [hq_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (m + 1), ?_⟩
    calc
      (2 : ZMod q) = (2 : ZMod q) ^ (2 * m + 1) * 2 := by rw [h2p, one_mul]
      _ = (2 : ZMod q) ^ (2 * m + 1 + 1) := (pow_succ (2 : ZMod q) (2 * m + 1)).symm
      _ = (2 : ZMod q) ^ ((m + 1) + (m + 1)) := by
        rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega]
      _ = (2 : ZMod q) ^ (m + 1) * (2 : ZMod q) ^ (m + 1) := pow_add _ _ _
  have hq8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq_ne2).mp hsq2
  exact hfree q hq hq_sq hq_mod hq8 hq_dvd
