import OMAStatements.S_oeis_a309284

namespace OMA.S_oeis_a309284

private theorem cast_pow_eq_neg_one {a e k m : ℕ} (hk : 1 < k) (hm : m ∣ k)
    (h : a ^ e ≡ k - 1 [MOD k]) : (a : ZMod m) ^ e = -1 := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hm)
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at he
  have hz : (k : ZMod m) = 0 := ZMod.natCast_eq_zero_iff _ _ |>.mpr hm
  simpa [hz] using he

-- The odd-part power of the unit has order exactly the next power of two.
private theorem two_pow_dvd_totient {m s t : ℕ} [Fact (2 < m)] [NeZero m]
    {a : ZMod m} (h : a ^ (2 ^ s * t) = -1) : 2 ^ (s + 1) ∣ m.totient := by
  have ha : IsUnit (a ^ t) := (isUnit_pow_iff (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))).mp <| by
    rw [← pow_mul, mul_comm, h]
    exact isUnit_one.neg
  obtain ⟨u, hu⟩ := ha
  have hneg : ((u ^ 2 ^ s : (ZMod m)ˣ) : ZMod m) = -1 := by
    simpa only [Units.val_pow_eq_pow_val, hu, ← pow_mul, mul_comm t] using h
  have ho : orderOf u = 2 ^ (s + 1) := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · intro he
      apply ZMod.neg_one_ne_one (n := m)
      rw [← hneg, he]
      rfl
    · apply Units.ext
      rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val, hneg]
      simp
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ← ho]
  exact orderOf_dvd_natCard u

private theorem square_of_power {m s t b : ℕ} [NeZero m] [IsCyclic (ZMod m)ˣ]
    (ht : Odd t) (hd : 2 ^ (s + 1) ∣ m.totient)
    (hb : b ^ (2 ^ s * t) ≡ 1 [MOD m]) : ∃ x : ℕ, x ^ 2 ≡ b [MOD m] := by
  have he : (b : ZMod m) ^ (2 ^ s * t) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  have hu : IsUnit (b : ZMod m) := (isUnit_pow_iff (by
    exact mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) (by obtain ⟨r, hr⟩ := ht; omega))).mp
      (he ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hu
  -- The power congruence forces the exponent of the generator to be even.
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (ZMod m)ˣ)
  have hcard := orderOf_eq_card_of_zpowers_eq_top hg
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
  have hmem : u ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers, hg]
    trivial
  obtain ⟨j, hj⟩ := hmem
  change g ^ j = u at hj
  have hpow : u ^ (2 ^ s * t) = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, Units.val_one] using he
  have hjd : orderOf g ∣ j * (2 ^ s * t) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, hj, hpow])
  rw [hcard] at hjd
  have htwo : 2 ^ s * 2 ∣ 2 ^ s * (j * t) := by
    simpa only [pow_succ, mul_left_comm j, mul_assoc] using hd.trans hjd
  have hj2 : 2 ∣ j := ht.coprime_two_left.dvd_mul_right.mp
    ((Nat.mul_dvd_mul_iff_left (by positivity)).mp htwo)
  obtain ⟨i, hi⟩ := hj2
  let x : ZMod m := ↑(g ^ i)
  refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  change ((g ^ i : (ZMod m)ˣ) : ZMod m) ^ 2 = (b : ZMod m)
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm i, ← hi, hj, hu]

private theorem square_of_prime_powers {k b : ℕ} (hk : k ≠ 0)
    (h : ∀ q i : ℕ, q.Prime → 0 < i → q ^ i ∣ k → ∃ x : ℕ, x ^ 2 ≡ b [MOD q ^ i]) :
    ∃ x : ℕ, x ^ 2 ≡ b [MOD k] := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0, Nat.modEq_one⟩
  | prime_pow q i hq hi => exact h q i hq hi dvd_rfl
  | coprime a c ha hc hac iha ihc =>
    obtain ⟨x, hx⟩ := iha (by omega) (fun q i hq hi hd => h q i hq hi (hd.trans (dvd_mul_right a c)))
    obtain ⟨y, hy⟩ := ihc (by omega) (fun q i hq hi hd => h q i hq hi (hd.trans (dvd_mul_left c a)))
    let z := Nat.chineseRemainder hac x y
    exact ⟨z, (Nat.modEq_and_modEq_iff_modEq_mul hac).mp
      ⟨(z.property.1.pow 2).trans hx, (z.property.2.pow 2).trans hy⟩⟩

private theorem modEq_one_of_primes {k d : ℕ} (hk : k ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ k → q ≡ 1 [MOD d]) : k ≡ 1 [MOD d] := by
  induction k using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul q a hq ih =>
    have ha : a ≠ 0 := by intro he; simp [he] at hk
    simpa using (h q hq (dvd_mul_right q a)).mul
      (ih ha (fun r hr hd => h r hr (hd.trans (dvd_mul_left a q))))

private theorem leastQNR_of_isok {n k : ℕ} (h : isok n k) : leastQNR k = p n := by
  obtain ⟨hk, _, hkodd, hp, hb⟩ := h
  let e := (k - 1) / 2
  have hkodd' : Odd k := Nat.odd_iff.mpr hkodd
  have he : e ≠ 0 := by dsimp [e]; omega
  have hke : k - 1 = 2 * e := by dsimp [e]; omega
  obtain ⟨s, t, ht, hst⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hdouble : 2 * e = 2 ^ (s + 1) * t := by
    rw [hst, pow_succ]
    ac_rfl
  have hq2 (q : ℕ) (hq : q.Prime) (hd : q ∣ k) : 2 < q := by
    have hn : q ≠ 2 := fun h => hkodd'.not_two_dvd_nat (h ▸ hd)
    have := hq.two_le
    omega
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨(Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos, ?_⟩
    rintro ⟨x, hx⟩
    -- A square root would force every prime factor of k to be 1 modulo a larger power of two.
    have hdiv (q : ℕ) (hq : q.Prime) (hd : q ∣ k) : q ≡ 1 [MOD 2 ^ (s + 2)] := by
      let : Fact (2 < q) := ⟨hq2 q hq hd⟩
      let : NeZero q := ⟨hq.ne_zero⟩
      have hxe : (x : ZMod q) ^ (2 ^ (s + 1) * t) = -1 := by
        have hxq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.of_dvd hd)
        push_cast at hxq
        have hpq := cast_pow_eq_neg_one hk hd hp
        change (p n : ZMod q) ^ e = -1 at hpq
        rwa [← hxq, ← pow_mul, hdouble] at hpq
      have hqdiv := two_pow_dvd_totient hxe
      rw [Nat.totient_prime hq] at hqdiv
      exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hqdiv).symm
    have hkcong := modEq_one_of_primes (by omega) hdiv
    have hkd := (Nat.modEq_iff_dvd' hk.le).mp hkcong.symm
    rw [hke, hdouble, show s + 2 = (s + 1) + 1 by omega, pow_succ] at hkd
    exact ht.not_two_dvd_nat ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hkd)
  · intro b hbmem
    change 1 ≤ b ∧ ¬ ∃ x : ℕ, x ^ 2 ≡ b [MOD k] at hbmem
    by_contra! hlt
    apply hbmem.2
    apply square_of_prime_powers (by omega)
    intro q i hq hi hd
    have hqk : q ∣ k := (dvd_pow_self q hi.ne').trans hd
    have hqgt := hq2 q hq hqk
    have hmgt : 2 < q ^ i := hqgt.trans_le (Nat.le_of_dvd (pow_pos hq.pos _) (dvd_pow_self q hi.ne'))
    let : Fact (2 < q ^ i) := ⟨hmgt⟩
    let : NeZero (q ^ i) := ⟨pow_ne_zero _ hq.ne_zero⟩
    let := ZMod.isCyclic_units_of_prime_pow q hq (by omega) i
    have hpm := cast_pow_eq_neg_one hk hd hp
    change (p n : ZMod (q ^ i)) ^ e = -1 at hpm
    rw [hst] at hpm
    apply square_of_power ht (two_pow_dvd_totient hpm)
    have hbm := (hb b hbmem.1 hlt).of_dvd hd
    change b ^ e ≡ 1 [MOD q ^ i] at hbm
    rwa [hst] at hbm

end OMA.S_oeis_a309284

theorem OMA.solution : type_of% @OMA.S_oeis_a309284.main := by
  intro n k _ hk
  exact OMA.S_oeis_a309284.leastQNR_of_isok hk.1
