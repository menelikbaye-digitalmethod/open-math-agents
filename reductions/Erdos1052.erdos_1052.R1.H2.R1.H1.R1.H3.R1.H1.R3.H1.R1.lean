import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

/-!
# The cubic factor of a shifted power of two

Write the exponent of two as a = 3m and set x = 2^m and C = x² - x + 1.
For an odd m greater than one, C/3 is 3 modulo 4. Some prime w congruent to
19 modulo 24 occurs to odd multiplicity in both C and 2^a+1.

If the primes of C are bounded by B, Fermat's theorem and lifting the exponent
give C ∣ (2^(B!) - 1) * a. Comparing C with m² gives an explicit bound on a.
It therefore suffices to bound the largest prime r of C.

H1 treats a repeated r. For a simple r, the full prime-power components of r+1
determine a factorial bound on r. Its two-component is at most four. H2 and H3
concern the largest odd component, according to whether its prime base repeats in n.
The unitary sum reserves separate factors for 2, r and that prime base.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H1
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1

private theorem shifted_power_dvd_square (a : ℕ) : 2 ^ a + 1 ∣ 4 ^ a - 1 := by
  have hs : (4 : ℕ) ^ a = (2 ^ a) ^ 2 := by rw [← pow_mul, Nat.mul_comm a 2, pow_mul]; norm_num
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0))
  rw [hs, hk]
  refine ⟨k, Nat.sub_eq_of_eq_add ?_⟩
  simp only [Nat.succ_eq_add_one]
  ring

/-- An odd prime gains at most its multiplicity in a when the Fermat exponent is lifted. -/
private theorem lift_seed {D a p t : ℕ} (ha : 0 < a) (hD : D ∣ 2 ^ a + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (ht : 0 < t) (ht2 : 2 ∣ t) (hperiod : p - 1 ∣ t) :
    D.factorization p ≤ (2 ^ t - 1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let X : ℕ := 2 ^ t
  have hX : 1 < X := one_lt_pow₀ (by decide) ht.ne'
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have htop : D ∣ X ^ a - 1 := by
    have dv : 2 * a ∣ t * a := mul_dvd_mul ht2 (dvd_refl a)
    apply (hD.trans (shifted_power_dvd_square a)).trans
    simpa only [show (4 : ℕ) = 2 ^ 2 by decide, X, ← pow_mul] using
      (Nat.pow_sub_one_dvd_pow_sub_one 2 dv)
  have htop0 : X ^ a - 1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ hX ha.ne')).ne'
  have nz : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hfermat : (X : ZMod p) = 1 := by
    obtain ⟨j, hj⟩ := hperiod
    simp only [X, Nat.cast_pow, Nat.cast_ofNat, hj, pow_mul,
      ZMod.pow_card_sub_one_eq_one nz, one_pow]
  have pdiff : p ∣ X - 1 := (Nat.modEq_iff_dvd' hX.le).mp
    ((ZMod.natCast_eq_natCast_iff 1 X p).mp (by simpa using hfermat.symm))
  have pnX : ¬ p ∣ X := by
    intro hd
    exact one_ne_zero (hfermat.symm.trans ((ZMod.natCast_eq_zero_iff X p).mpr hd))
  have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hX pdiff pnX ha.ne'
  simp only [one_pow] at hlte
  have hv := (Nat.factorization_le_iff_dvd hD0 htop0).mpr htop p
  rw [Nat.factorization_def (X ^ a - 1) hp, hlte] at hv
  simpa only [X, Nat.factorization_def (2 ^ t - 1) hp, Nat.factorization_def a hp] using hv

/-- A divisor supported on primes at most B can gain only the prime powers already in a. -/
private theorem bounded_support_dvd {D a B : ℕ} (ha : 0 < a) (hD : D ∣ 2 ^ a + 1) (hB : 2 ≤ B)
    (support : ∀ p ∈ D.primeFactors, p ≤ B) : D ∣ (2 ^ B.factorial - 1) * a := by
  have hX : 1 < (2 : ℕ) ^ B.factorial := one_lt_pow₀ (by decide) (Nat.factorial_pos B).ne'
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  apply (Nat.factorization_le_iff_dvd hD0 (mul_ne_zero (by omega) ha.ne')).mp
  intro p
  by_cases hp : p ∈ D.primeFactors
  · have prime := Nat.prime_of_mem_primeFactors hp
    have pseed := (Nat.dvd_of_mem_primeFactors hp).trans hD
    have p2 : p ≠ 2 := by
      rintro rfl
      have he := dvd_pow_self 2 ha.ne'
      omega
    have period := Nat.dvd_factorial (Nat.sub_pos_of_lt prime.one_lt)
      (show p - 1 ≤ B by have := support p hp; omega)
    simpa only [Nat.factorization_mul (Nat.sub_pos_of_lt hX).ne' ha.ne', Finsupp.add_apply] using
      (lift_seed ha hD prime p2 (Nat.factorial_pos B) (Nat.dvd_factorial (by decide) hB) period)
  · have hz : D.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using hp
    simp [hz]

private theorem cubic_identity (m : ℕ) :
    (2 ^ m + 1) * (2 ^ m * (2 ^ m - 1) + 1) = 2 ^ (3 * m) + 1 := by
  rw [mul_comm 3 m, pow_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))
  rw [hk]
  simp only [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring

private theorem cubic_growth {m B : ℕ} (hm : 0 < m) (hB : 2 ≤ B)
    (support : ∀ p ∈ (2 ^ m * (2 ^ m - 1) + 1).primeFactors, p ≤ B) :
    3 * m ≤ 9 * (2 ^ B.factorial - 1) := by
  let C := 2 ^ m * (2 ^ m - 1) + 1
  have hC : C ∣ 2 ^ (3 * m) + 1 := cubic_identity m ▸ dvd_mul_left C (2 ^ m + 1)
  have bound := Nat.le_of_dvd (mul_pos (Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.factorial_pos B).ne')) (by omega : 0 < 3 * m))
    (bounded_support_dvd (by omega) hC hB support)
  have lower : m * m ≤ C := by
    have hx := m.lt_two_pow_self
    exact (Nat.mul_le_mul hx.le (by omega : m ≤ 2 ^ m - 1)).trans (Nat.le_succ _)
  have small : m ≤ 3 * (2 ^ B.factorial - 1) := by
    apply Nat.le_of_mul_le_mul_right (a := m)
    · calc m * m ≤ C := lower
           _ ≤ (2 ^ B.factorial - 1) * (3 * m) := bound
           _ = (3 * (2 ^ B.factorial - 1)) * m := by ring
    · exact hm
  omega

/-- The nonexceptional primes in the cubic factor are 1 or 19 modulo 24. -/
private theorem cubic_residues {m r : ℕ} (hm : Odd m) (hr : r.Prime) (h3 : r ≠ 3)
    (hd : r ∣ 2 ^ m * (2 ^ m - 1) + 1) : r % 24 = 1 ∨ r % 24 = 19 := by
  let : Fact r.Prime := ⟨hr⟩
  have hmx : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (pow_pos (by decide) m)
  have hc := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast [Nat.cast_sub hmx] at hc
  have hexp : 0 < m := hm.pos
  have r2 : r ≠ 2 := by
    rintro rfl
    have he := (dvd_pow_self 2 hexp.ne').mul_right (2 ^ m - 1)
    omega
  have hx : (2 : ZMod r) ^ m ≠ 0 := by
    apply pow_ne_zero
    intro hz
    exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  have horder : orderOf (-((2 : ZMod r) ^ m)) = 3 := by
    apply orderOf_eq_prime
    · linear_combination -((2 : ZMod r) ^ m + 1) * hc
    · intro h
      have eq : (2 : ZMod r) ^ m = -1 := by linear_combination -h
      rw [eq] at hc
      have hz : (3 : ZMod r) = 0 := by linear_combination hc
      exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff 3 r).mp hz))
  have hthree := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hx)
  rw [horder] at hthree
  have hsign : (-2 : ZMod r) ^ (3 * m) = 1 := by
    have hp : (-((2 : ZMod r) ^ m)) ^ 3 = 1 := horder ▸ pow_orderOf_eq_one _
    simpa only [Nat.mul_comm 3 m, pow_mul, hm.neg_pow] using hp
  have hodd : Odd (3 * m) := (by decide : Odd (3 : ℕ)).mul hm
  have hmod := (ZMod.exists_sq_eq_neg_two_iff r2).mp (by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨(-2 : ZMod r) ^ (k + 1), ?_⟩
    rw [← pow_add, show k + 1 + (k + 1) = 3 * m + 1 by omega, pow_succ, hsign, one_mul])
  have := hr.one_lt
  omega

private theorem odd_factor_mod_four {L : ℕ} (hL : L % 4 = 3) :
    ∃ w ∈ L.primeFactors, w % 4 = 3 ∧ Odd (L.factorization w) := by
  by_contra! counter
  have product := congrArg (fun z : ℕ => (z : ZMod 4))
    (Nat.prod_primeFactors_pow_factorization (by omega : L ≠ 0))
  push_cast at product
  have each (p : ℕ) (hp : p ∈ L.primeFactors) : (p : ZMod 4) ^ L.factorization p = 1 := by
    have odd : Odd p := (Nat.odd_iff.mpr (show L % 2 = 1 by omega)).of_dvd_nat
      (Nat.dvd_of_mem_primeFactors hp)
    by_cases h3 : p % 4 = 3
    · have neg : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, h3]; decide
      rw [neg]
      exact (Nat.not_odd_iff_even.mp (counter p hp h3)).neg_one_pow
    · have one : p % 4 = 1 := by have := Nat.odd_iff.mp odd; omega
      rw [← ZMod.natCast_mod p 4, one]
      simp
  rw [Finset.prod_eq_one each] at product
  have : L % 4 = 1 := (ZMod.natCast_eq_natCast_iff L 1 4).mp product
  omega

/-- For m > 1 an odd multiplicity in the cubic factor forces a prime 19 modulo 24.
Its multiplicity survives in the entire shifted power. -/
private theorem cubic_witness {m : ℕ} (hm : Odd m) (large : 1 < m) :
    ∃ w ∈ (2 ^ m * (2 ^ m - 1) + 1).primeFactors, w % 24 = 19 ∧
      Odd ((2 ^ (3 * m) + 1).factorization w) := by
  let x := 2 ^ m
  let C := x * (x - 1) + 1
  have mod3 : x % 3 = 2 := by
    apply (ZMod.natCast_eq_natCast_iff x 2 3).mp
    simp only [x, Nat.cast_pow, Nat.cast_ofNat, show (2 : ZMod 3) = -1 by decide, hm.neg_one_pow]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x = 3 * k + 2 := ⟨x/3, by omega⟩
  let L := 3 * (k * (k + 1)) + 1
  have sub : x - 1 = 3 * k + 1 := by omega
  have split : C = 3 * L := by dsimp only [C, L]; rw [sub, hk]; ring
  have four : 4 ∣ x := pow_dvd_pow 2 (show 2 ≤ m by omega)
  have rem : C % 4 = 1 := by
    have d := four.mul_right (x - 1)
    change (x * (x - 1) + 1) % 4 = 1
    omega
  obtain ⟨w, hw, w4, wo⟩ := odd_factor_mod_four (show L % 4 = 3 by omega)
  have wp := Nat.prime_of_mem_primeFactors hw
  have wd := Nat.dvd_of_mem_primeFactors hw
  have w3 : w ≠ 3 := by
    rintro rfl
    dsimp [L] at wd
    omega
  have wC : w ∣ C := wd.trans (split ▸ dvd_mul_left L 3)
  have wmem : w ∈ C.primeFactors := Nat.mem_primeFactors.mpr ⟨wp, wC, Nat.succ_ne_zero _⟩
  have classes := cubic_residues hm wp w3 wC
  have no3 : ¬ w ∣ 3 := fun hd => w3 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_three).mp hd)
  have linear : ¬ w ∣ x + 1 := by
    intro hd
    have eq : C = (x + 1) * (3 * k) + 3 := by dsimp only [C]; rw [sub, hk]; ring
    exact no3 ((Nat.dvd_add_iff_right (hd.mul_right (3 * k))).mpr (eq ▸ wC))
  refine ⟨w, wmem, by omega, ?_⟩
  rw [← cubic_identity m]
  change Odd (((x + 1) * C).factorization w)
  rw [Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd linear, zero_add]
  change Odd (C.factorization w)
  rw [split, Nat.factorization_mul (by decide : 3 ≠ 0) (Nat.succ_ne_zero _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no3, zero_add]
  exact wo

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_two_mul_of_src)

private theorem seed_coprime {a : ℕ} (ha : 0 < a) : (2 ^ a + 1).Coprime 2 := by
  rw [Nat.coprime_two_right, Nat.odd_iff]
  have := dvd_pow_self 2 ha.ne'
  omega

private theorem seed_dvd {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (apos : 0 < a) : 2 ^ a + 1 ∣ n := by
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  apply (seed_coprime apos).dvd_of_dvd_mul_left
  apply dvd_two_mul_of_src hn two
  rw [fact2_eq, ha, Nat.add_comm]

/-- Three different prime-power components give three independent factors in the unitary sum. -/
private theorem successor_factors {n a r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (apos : 0 < a)
    (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (hs : n.factorization r = 1)
    (hq : q ∈ (r + 1).primeFactors) (q2 : q ≠ 2) :
    q ∈ n.primeFactors ∧ q ^ (r + 1).factorization q ∣ n/(2 ^ a + 1) ∧
      (2 ^ a + 1) * (r + 1) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have qnext := Nat.dvd_of_mem_primeFactors hq
  have hrnext : r + 1 ∣ 2 * n := dvd_two_mul_of_src hn hr (by rw [hs, pow_one, Nat.add_comm])
  have qn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨qp, (cop2 qp q2).dvd_of_dvd_mul_left (qnext.trans hrnext), hn.2.ne'⟩
  have qr : q ≠ r := by
    rintro rfl
    exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr qnext)
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have rr : r ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨r2, hr⟩
  have qq : q ∈ (n.primeFactors.erase 2).erase r :=
    Finset.mem_erase.mpr ⟨qr, Finset.mem_erase.mpr ⟨q2, qn⟩⟩
  have joint : (2 ^ a + 1) * (r + 1) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ two,
      ← Finset.mul_prod_erase _ _ rr, ← Finset.mul_prod_erase _ _ qq, fact2_eq, ha, hs, pow_one]
    refine ⟨∏ u ∈ ((n.primeFactors.erase 2).erase r).erase q, (1 + u ^ n.factorization u), ?_⟩
    ac_rfl
  have both : (2 ^ a + 1) * (r + 1) ∣ 2 * n := (dvd_mul_right _ _).trans joint
  have power : (2 ^ a + 1) * q ^ (r + 1).factorization q ∣ 2 * n :=
    (mul_dvd_mul (dvd_refl (2 ^ a + 1)) (Nat.ordProj_dvd (r + 1) q)).trans both
  have odd := (seed_coprime apos).mul_left ((cop2 qp q2).pow_left ((r + 1).factorization q))
  have whole := odd.dvd_of_dvd_mul_left power
  exact ⟨qn, (Nat.dvd_div_iff_mul_dvd (seed_dvd hn ha apos)).mpr whole, joint⟩

/-- If the child is simple in n, its one copy is used up by r+1. -/
private theorem simple_child {n a r q : ℕ} (hn : n ≠ 0) (seed : 2 ^ a + 1 ∣ n)
    (hq : q ∈ (r + 1).primeFactors) (hs : n.factorization q = 1)
    (reserve : q ^ (r + 1).factorization q ∣ n/(2 ^ a + 1)) :
    (r + 1).factorization q = 1 ∧ ¬ q ∣ 2 ^ a + 1 := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have jpos := fact_pos hq
  have div := (Nat.dvd_div_iff_mul_dvd seed).mp reserve
  have ev := (Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) (pow_ne_zero _ qp.ne_zero)) hn).mpr div q
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ qp.ne_zero), Finsupp.add_apply,
    Nat.factorization_pow_self qp, hs] at ev
  refine ⟨by omega, fun h => ?_⟩
  have := qp.factorization_pos_of_dvd (by positivity : 2 ^ a + 1 ≠ 0) h
  omega

/-- An integer divides K! when each of its full prime-power components is at most K. -/
private theorem factorial_bound {b K : ℕ} (hb : b ≠ 0)
    (bound : ∀ p ∈ b.primeFactors, p ^ b.factorization p ≤ K) : b ≤ K.factorial := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.factorization_le_iff_dvd hb (Nat.factorial_pos K).ne').mp
  intro p
  by_cases hp : p ∈ b.primeFactors
  · have prime := Nat.prime_of_mem_primeFactors hp
    apply (prime.pow_dvd_iff_le_factorization (Nat.factorial_pos K).ne').mp
    exact Nat.dvd_factorial (pow_pos prime.pos _) (bound p hp)
  · have hz : b.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using hp
    simp [hz]

private theorem square_seed {a r : ℕ} (ha : 0 < a) (hr : r.Prime) (r2 : r ≠ 2)
    (hd : r ^ 2 ∣ 2 ^ a + 1) : r ∣ a ∨ r ^ 2 ∣ 2 ^ (r - 1) - 1 := by
  by_cases h : r ∣ a
  · exact Or.inl h
  · have tpos := Nat.sub_pos_of_lt hr.one_lt
    have hv := lift_seed ha hd hr r2 tpos (even_iff_two_dvd.mp (hr.even_sub_one r2)) (dvd_refl _)
    rw [Nat.factorization_pow_self hr, Nat.factorization_eq_zero_of_not_dvd h, Nat.add_zero] at hv
    exact Or.inr ((hr.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) tpos.ne')).ne').mpr hv)

private theorem two_component {r : ℕ} (h : r % 24 = 1 ∨ r % 24 = 19) :
    2 ^ (r + 1).factorization 2 ≤ 4 := by
  have small : (r + 1).factorization 2 ≤ 2 := by
    by_contra! hh
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr
      (show 3 ≤ (r + 1).factorization 2 by omega)
    norm_num at hd
    omega
  exact (Nat.pow_le_pow_right (by decide) small : 2 ^ (r + 1).factorization 2 ≤ 2 ^ 2)

private theorem exponent_one_of_not_square {n p : ℕ} (hp : p ∈ n.primeFactors)
    (h : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  obtain ⟨prime, _, hn⟩ := Nat.mem_primeFactors.mp hp
  have lo := fact_pos hp
  have hi := mt (prime.pow_dvd_iff_le_factorization hn).mpr h
  omega

/-- Bound the largest prime of the cubic factor when its square divides n.
A repeated prime outside the two arithmetic alternatives needs an odd prime supplier. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → r ^ 2 ∣ n →
      (r ∣ 3 * m ∨ r ^ 2 ∣ 2 ^ (r - 1) - 1 ∨
        ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ r ∧ r ∣ 1 + t ^ n.factorization t) →
      r ≤ B

/-- For a simple largest prime r of the cubic factor, bound the largest prime-power
component of r + 1 when its base q occurs at least twice in n. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q →
        let Q := q ^ (r + 1).factorization q
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ Q) →
        q ^ 2 ∣ n → Q ∣ n / (2 ^ (3 * m) + 1) →
        (2 ^ (3 * m) + 1) * (r + 1) * (1 + q ^ n.factorization q) ∣ 2 * n → Q ≤ K

/-- Bound the simple prime q that gives the largest prime-power component of r+1.
Its only copy in n is already accounted for by r + 1. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n → q ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨R, repeated⟩ ⟨U, repeatedChild⟩ ⟨V, simpleChild⟩
  let K := max 4 (max U V)
  let B := max 3 (max R K.factorial)
  refine ⟨9 * (2 ^ B.factorial - 1), ?_⟩
  intro n hn S hS hcard _ _ _ _ _ _ _ _ _ sources congr _ _ _
  let m := padicValNat 2 n / 3
  have ha : padicValNat 2 n = 3 * m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have apos : 0 < 3 * m := by have := hm.pos; omega
  have extra : ∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n := by
    obtain ⟨s, hs, s3⟩ := Finset.exists_mem_ne hcard 3
    obtain ⟨prime, s2, sq⟩ := (hS s).mp hs
    exact ⟨s, prime, by have := prime.two_le; omega, sq⟩
  let C := 2 ^ m * (2 ^ m - 1) + 1
  have seed := seed_dvd hn ha apos
  have Cn : C ∣ n := (show C ∣ 2 ^ (3 * m) + 1 from
    cubic_identity m ▸ dvd_mul_left C (2 ^ m + 1)).trans seed
  rw [ha]
  by_cases small : m ≤ 1
  · have pos := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.factorial_pos B).ne'
    omega
  have witness := cubic_witness hm (by omega : 1 < m)
  apply cubic_growth hm.pos (B := B) (by dsimp [B]; omega)
  intro p hp
  obtain ⟨r, hr, largest⟩ := C.primeFactors.exists_max_image id ⟨p, hp⟩
  change ∀ t ∈ C.primeFactors, t ≤ r at largest
  apply (largest p hp).trans
  have r3 : r ≠ 3 := by
    obtain ⟨w, hw, w19, _⟩ := witness
    have := largest w hw
    omega
  have rp := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have classes := cubic_residues hm rp r3 rd
  have r2 : r ≠ 2 := by omega
  have rn : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨rp, rd.trans Cn, hn.2.ne'⟩
  by_cases rsq : r ^ 2 ∣ n
  · have trace : r ∣ 3 * m ∨ r ^ 2 ∣ 2 ^ (r - 1) - 1 ∨
        ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ r ∧ r ∣ 1 + t ^ n.factorization t := by
      obtain bin | other := sources r ((hS r).mpr ⟨rp, r2, rsq⟩)
      · rw [ha] at bin
        obtain da | wieferich := square_seed apos rp r2 bin
        · exact Or.inl da
        · exact Or.inr (Or.inl wieferich)
      · exact Or.inr (Or.inr other)
    exact (repeated n m hn hm ha extra witness r hr largest classes rsq trace).trans (by dsimp [B]; omega)
  have simple := exponent_one_of_not_square rn rsq
  have rep := repeatedChild n m hn hm ha extra witness r hr largest classes simple
  have sim := simpleChild n m hn hm ha extra witness r hr largest classes simple
  have nonempty : (r + 1).primeFactors.Nonempty := ⟨2, Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, by omega, Nat.succ_ne_zero r⟩⟩
  obtain ⟨q, hq, greatest⟩ := (r + 1).primeFactors.exists_max_image
    (fun t => t ^ (r + 1).factorization t) nonempty
  let Q := q ^ (r + 1).factorization q
  change ∀ t ∈ (r + 1).primeFactors, t ^ (r + 1).factorization t ≤ Q at greatest
  have bound : Q ≤ K := by
    by_cases q2 : q = 2
    · have small : Q ≤ 4 := by simpa only [Q, q2] using two_component classes
      exact small.trans (by dsimp [K]; omega)
    have qp := Nat.prime_of_mem_primeFactors hq
    have five : 5 ≤ q := by
      have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have qd := Nat.dvd_of_mem_primeFactors hq
      have q3 : q ≠ 3 := by rintro rfl; omega
      have := qp.two_le
      omega
    obtain ⟨qn, reserve, joint⟩ := successor_factors hn ha apos rn r2 simple hq q2
    by_cases qsq : q ^ 2 ∣ n
    · exact (rep q hq five greatest qsq reserve joint).trans (by dsimp [K]; omega)
    · have simpleQ := exponent_one_of_not_square qn qsq
      obtain ⟨exp, absent⟩ := simple_child hn.2.ne' seed hq simpleQ reserve
      have Qeq : Q = q := by simp [Q, exp]
      have boundQ := sim q hq five simpleQ exp (by simpa only [Qeq] using greatest) absent
        (by simpa only [simpleQ, pow_one, Nat.add_comm 1 q] using joint)
      rw [Qeq]
      exact boundQ.trans (by dsimp [K]; omega)
  have all := factorial_bound (Nat.succ_ne_zero r) (fun t ht => (greatest t ht).trans bound)
  dsimp [B]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1
