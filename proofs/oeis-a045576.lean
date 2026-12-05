import OMAStatements.S_oeis_a045576

/-! Robert Israel's conjecture for A045576. This proof follows the largest-prime
descent in the Lean proof first submitted by cclyles. The earlier shorter-proof
submission is by colorcatalyst. The general Lucas-sequence result is Theorem 12
of Chris Smyth, The Terms in Lucas Sequences Divisible by Their Indices (2010). -/

open OMA.S_oeis_a045576

/-- If q ≤ p are primes, raising to p is injective on the field of q elements. -/
private theorem cancel_prime_power {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hqp : q ≤ p)
    {x y : ZMod q} (h : x ^ p = y ^ p) : x = y := by
  have cop : (Nat.card (ZMod q)ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hq := (Fact.out : q.Prime).two_le
    have := Nat.le_of_dvd (by omega : 0 < q - 1) hd
    omega
  by_cases hx : x = 0
  · subst x
    simpa [hp.ne_zero, eq_comm] using h
  by_cases hy : y = 0
  · subst y
    simpa [hp.ne_zero] using h
  have hu : (Units.mk0 x hx) ^ p = (Units.mk0 y hy) ^ p := Units.ext h
  exact congrArg Units.val (cop.pow_left_bijective.1 hu)

theorem OMA.solution : type_of% @OMA.S_oeis_a045576.main := by
  intro k hk hk1
  unfold IsTerm at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  obtain ⟨p, hpMem, largest⟩ := Finset.exists_max_image k.primeFactors id
    (Nat.nonempty_primeFactors.mpr (by omega))
  obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hpMem
  obtain ⟨m, hkm⟩ := hpk
  subst hkm
  refine ⟨p, m, hpp, ?_, rfl⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hk0
  have excluded : ¬ 2 ∣ p * m ∧ ¬ 3 ∣ p * m := by
    constructor
    · intro hd
      have := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow_self 2 hk0)).mp (hd.trans hk))
      omega
    · intro hd
      have := Nat.prime_three.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow_self 3 hk0)).mp (hd.trans hk))
      omega
  have hpodd := hpp.odd_of_ne_two (fun e => excluded.1 (e ▸ dvd_mul_right p m))
  show m ∣ 3 ^ m + 2 ^ m
  have hN0 : 3 ^ m + 2 ^ m ≠ 0 := by positivity
  rw [← Nat.factorization_prime_le_iff_dvd hm0 hN0]
  intro q hq
  by_cases hqm : q ∣ m
  case neg => simp [Nat.factorization_eq_zero_of_not_dvd hqm]
  have hfact : Fact q.Prime := ⟨hq⟩
  have hqk : q ∣ p * m := Dvd.dvd.mul_left hqm p
  have hqodd := hq.odd_of_ne_two (fun e => excluded.1 (e ▸ hqk))
  have hqp : q ≤ p := largest q (Nat.mem_primeFactors.mpr ⟨hq, hqk, hk0⟩)
  have hi : q ∣ 3 ^ m + 2 ^ m := by
    have hkq := (ZMod.natCast_eq_zero_iff (3 ^ (p * m) + 2 ^ (p * m)) q).2 (hqk.trans hk)
    push_cast at hkq
    rw [mul_comm p m, pow_mul, pow_mul] at hkq
    have powers : ((3 : ZMod q) ^ m) ^ p = (-((2 : ZMod q) ^ m)) ^ p := by
      rw [hpodd.neg_pow]
      exact eq_neg_of_add_eq_zero_left hkq
    have lower := cancel_prime_power hpp hqp powers
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact eq_neg_iff_add_eq_zero.mp lower
  -- Lifting the exponent adds exactly the valuation of p on each side.
  have hx : ¬ q ∣ 3 ^ m := by
    intro hd
    have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd)
    exact excluded.2 (e ▸ hqk)
  have lift := padicValNat.pow_add_pow hqodd hi hx hpodd
  have bound := (Nat.factorization_le_iff_dvd hk0 (by positivity)).mpr hk q
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq,
    padicValNat.mul hpp.ne_zero hm0, mul_comm p m, pow_mul, pow_mul, lift] at bound
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  omega
