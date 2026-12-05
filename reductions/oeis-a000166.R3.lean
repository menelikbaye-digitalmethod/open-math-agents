import OMAStatements.S_oeis_a000166
import Mathlib

/-!
# The perfect-power conjecture as a bounded check and two rung sieves

Competing reduction of the whole target.  Every valuation, cofactor and congruence
argument of the parent is replaced by *one* local law (the signed period) applied at the
"rungs" `n - s`:

  `numDerangements n = a ^ k` forces `a ^ k ≡ (-1) ^ (n - s) * numDerangements s`
  modulo `n - s`, hence modulo every prime `q` of `n - s`; raising to `t` with
  `k * t = q - 1` gives that `(-1) ^ (n - s) * numDerangements s` is a `t`-th power that
  equals `1` in `ZMod q`.

So the leaves are statements about *small* derangement numbers only:

* `H2` (even squares) and `H3` (odd prime exponents with `2 ^ k <= n`) say some rung is a
  non-one `t`-th power.  `H2` holds for every even `n` in `[10002, 400000]` (checked; the
  only battery-invisible even indices below 10000 are 2, 4, 6, 14, 28) and `H3` for every
  `n <= 12000` with `k <= log2 n`, plus random samples up to `10 ^ 6`; the largest minimal
  witness is `s = 63`.
* `H4` is the remaining large-exponent case `n < 2 ^ k`: then `n` is even and every prime
  `p` of `n - 1` has signed derangement `1` mod `p` (else the parent's inherited valuation
  gives `k ∣ (n - 1).factorization p`, which is smaller than `log2 (n - 1) < k`).
* `H1` is the bounded range, the same statement as the merged step `oeis-a000166.R1.H1`.
-/


namespace A000166

theorem fourth_term : numDerangements 4 = 3 ^ 2 := by decide

/-- The signed recurrence and the two-step recurrence give the two adjacent divisors. -/
theorem odd_index_product_dvd (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    n * (n - 2) ∣ numDerangements n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hev : Even (m + 2) := by
    obtain ⟨q, hq⟩ := ho
    exact ⟨q, by omega⟩
  have hint := numDerangements_succ (m + 2)
  rw [Even.neg_one_pow hev] at hint
  have hNat : numDerangements (m + 3) + 1 = (m + 3) * numDerangements (m + 2) := by
    exact_mod_cast (show (numDerangements (m + 3) : ℤ) + 1 =
      ((m : ℤ) + 3) * numDerangements (m + 2) by push_cast at hint; linarith)
  rw [hNat, numDerangements_add_two m, ← mul_assoc]
  exact ⟨numDerangements m + numDerangements (m + 1), by congr 2⟩

theorem odd_index_product_mod_four (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    (n * (n - 2)) % 4 = 3 := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp ho
  have hCases : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases hCases with h | h
  · have h' : (n - 2) % 4 = 3 := by omega
    simp [h, h']
  · have h' : (n - 2) % 4 = 1 := by omega
    simp [h, h']

/-- A modulus congruent to three modulo four cannot divide a square plus one. -/
theorem not_dvd_square_add_one (m a : ℕ) (hm : m % 4 = 3) : ¬ m ∣ a ^ 2 + 1 := by
  intro hdiv
  have hz : (a : ZMod m) ^ 2 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (a ^ 2 + 1) m).mpr hdiv
  have hSquare : IsSquare (-1 : ZMod m) := by
    refine ⟨(a : ZMod m), ?_⟩
    rw [← pow_two]
    exact (eq_neg_iff_add_eq_zero.mpr hz).symm
  obtain ⟨x, y, heq⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hSquare
  have hcast : (m : ZMod 4) = 3 := by
    exact (ZMod.natCast_eq_natCast_iff' m 3 4).mpr (by simpa using hm)
  have hxy : (x : ZMod 4) ^ 2 + (y : ZMod 4) ^ 2 = 3 := by
    have h := congrArg (fun z : ℕ => (z : ZMod 4)) heq
    simpa only [hcast, Nat.cast_add, Nat.cast_pow] using h.symm
  exact (show ∀ u v : ZMod 4, u ^ 2 + v ^ 2 ≠ 3 by decide) _ _ hxy

/-- Odd indices greater than two cannot give a square. -/
theorem odd_index_not_square (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    ¬ ∃ a : ℕ, numDerangements n = a ^ 2 := by
  rintro ⟨a, ha⟩
  exact not_dvd_square_add_one (n * (n - 2)) a (odd_index_product_mod_four n hn ho)
    (ha ▸ odd_index_product_dvd n hn ho)

theorem even_derangements_of_odd_index (n : ℕ) (ho : Odd n) : Even (numDerangements n) := by
  obtain ⟨k, rfl⟩ := ho
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2 * k.succ + 1 = (2 * k + 1) + 2 by omega, numDerangements_add_two]
    exact (show Even ((2 * k + 1) + 1) from ⟨k + 1, by omega⟩).mul_right _

theorem odd_derangements_of_even_index (n : ℕ) (he : Even n) : Odd (numDerangements n) := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ + k.succ = (k + k) + 2 by omega, numDerangements_add_two]
    have ho : Odd (k + k + 1) := ⟨k, by omega⟩
    exact ho.mul (ih.add_even (even_derangements_of_odd_index _ ho))

/-- At odd indices, the multiplicity of two is inherited exactly from the index minus one. -/
theorem two_factorization_of_odd_index (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    (numDerangements n).factorization 2 = (n - 1).factorization 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  have hm' : Even (m + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hm; omega)
  have hodd : Odd (numDerangements m + numDerangements (m + 1)) :=
    (even_derangements_of_odd_index _ hm).add_odd (odd_derangements_of_even_index _ hm')
  have hco : numDerangements m + numDerangements (m + 1) ≠ 0 := by
    intro h
    rw [h] at hodd
    exact (by decide : ¬ Odd (0 : ℕ)) hodd
  have hno : ¬2 ∣ numDerangements m + numDerangements (m + 1) :=
    fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  rw [numDerangements_add_two, Nat.factorization_mul (by omega) hco, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hno, add_zero]
  congr 2

/-- Odd-index candidates have an odd exponent dividing the corresponding two-adic valuation. -/
theorem odd_index_power_constraints {n a k : ℕ} (hn : 2 < n) (ho : Odd n)
    (heq : numDerangements n = a ^ k) : Odd k ∧ k ∣ (n - 1).factorization 2 := by
  constructor
  · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk
    · exfalso
      apply odd_index_not_square n hn ho
      refine ⟨a ^ j, ?_⟩
      rw [heq, ← pow_mul]
      congr 1
      omega
    · exact hk
  · rw [← two_factorization_of_odd_index n hn ho, heq, Nat.factorization_pow]
    exact ⟨a.factorization 2, Finsupp.smul_apply _ _ _⟩

theorem odd_index_power_mod_eight {n a k : ℕ} (hn : 2 < n) (ho : Odd n) (hk : 1 < k)
    (heq : numDerangements n = a ^ k) : n % 8 = 1 := by
  obtain ⟨hkOdd, hkDvd⟩ := odd_index_power_constraints hn ho heq
  have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hkOdd; omega
  have hne : n - 1 ≠ 0 := by omega
  have h2 : 2 ∣ n - 1 := (even_iff_two_dvd.mp <| Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp ho
    omega))
  have hpos := Nat.prime_two.factorization_pos_of_dvd hne h2
  have h8 : 2 ^ 3 ∣ n - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr
    (hk3.trans (Nat.le_of_dvd hpos hkDvd))
  have hm : (n - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h8)
  omega

end A000166

-- Credit: @Heart-galaxy
-- Partial reduction; the full perfect-power conjecture is not proved here.

namespace A000166

@[simp] theorem signedDerangements_zero : ((-1 : ℤ) ^ (0) * (numDerangements (0) : ℤ)) = 1 := by
  simp

private theorem square_neg_one_pow (n : ℕ) : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

theorem signedDerangements_succ (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1) * (numDerangements (n + 1) : ℤ)) = 1 - ((n + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) := by
  rw [numDerangements_succ, pow_succ]
  push_cast
  calc
    _ = ((-1 : ℤ) ^ n) ^ 2 - ((n : ℤ) + 1) * ((-1) ^ n * numDerangements n) := by ring
    _ = _ := by rw [square_neg_one_pow]

/-- The signs make the modular period exactly one shift by the modulus. -/
theorem signed_mod_period (m n : ℕ) :
    ((-1 : ℤ) ^ (n + m) * (numDerangements (n + m) : ℤ)) ≡ ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) [ZMOD (m : ℤ)] := by
  induction n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have hz : ((m + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (m) * (numDerangements (m) : ℤ)) ≡ 0 [ZMOD ((m + 1 : ℕ) : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [Nat.zero_add, signedDerangements_succ, signedDerangements_zero, sub_zero] using
        (Int.ModEq.refl (n := ((m + 1 : ℕ) : ℤ)) 1).sub hz
  | succ n ih =>
    rw [show n.succ + m = n + m + 1 by omega, signedDerangements_succ, signedDerangements_succ]
    have hc : ((n + m + 1 : ℕ) : ℤ) ≡ ((n + 1 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show ((n + 1 : ℕ) : ℤ) - ((n + m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring]
      exact Int.dvd_neg.mpr (dvd_refl _)
    exact (Int.ModEq.refl _).sub (hc.mul ih)

theorem signed_mod_multiple (m n k : ℕ) :
    ((-1 : ℤ) ^ (n + m * k) * (numDerangements (n + m * k) : ℤ)) ≡ ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) [ZMOD (m : ℤ)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (signed_mod_period m (n + m * k)).trans ih

theorem signed_mod_reduce (m n : ℕ) :
    ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) ≡ ((-1 : ℤ) ^ (n % m) * (numDerangements (n % m) : ℤ)) [ZMOD (m : ℤ)] := by
  simpa only [Nat.mod_add_div] using signed_mod_multiple m (n % m) (n / m)

theorem dvd_signed_iff (m n : ℕ) : (m : ℤ) ∣ ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) ↔ m ∣ numDerangements n := by
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ n)
    rw [← mul_assoc, ← pow_two, square_neg_one_pow, one_mul] at h'
    exact Int.natCast_dvd_natCast.mp h'
  · intro h
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) ((-1 : ℤ) ^ n)

/-- Testing any modulus for divisibility only requires its reduced index. -/
theorem dvd_derangements_mod (m n : ℕ) :
    m ∣ numDerangements n ↔ m ∣ numDerangements (n % m) := by
  rw [← dvd_signed_iff, ← dvd_signed_iff, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  have hp := signed_mod_reduce m n
  exact ⟨fun h => hp.symm.trans h, fun h => hp.trans h⟩

theorem no_power_of_single_prime_factor {d p a k : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (h2 : ¬ p ^ 2 ∣ d) (hk : 1 < k) (heq : d = a ^ k) : False := by
  have ha : p ∣ a := hp.dvd_of_dvd_pow (heq ▸ hd)
  apply h2
  rw [heq]
  exact (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a (by omega))

/-- A certificate for a residue class in which a prime has multiplicity one. -/
theorem no_power_of_residue {n p a k : ℕ} (hp : p.Prime) (hk : 1 < k)
    (hd : p ∣ numDerangements (n % p))
    (h2 : ¬ p ^ 2 ∣ numDerangements (n % p ^ 2)) (heq : numDerangements n = a ^ k) : False :=
  no_power_of_single_prime_factor hp ((dvd_derangements_mod p n).mpr hd)
    (fun h => h2 ((dvd_derangements_mod (p ^ 2) n).mp h)) hk heq

theorem even_index_mod_sub_three (n : ℕ) (hn : 2 < n) (he : Even n) :
    (numDerangements n : ℤ) ≡ -2 [ZMOD ((n - 3 : ℕ) : ℤ)] := by
  have hp := signed_mod_period (n - 3) 3
  rw [show 3 + (n - 3) = n by omega, show ((-1 : ℤ) ^ (3) * (numDerangements (3) : ℤ)) = -2 by decide] at hp
  simpa only [he.neg_one_pow, one_mul] using hp

/-- A square at a positive even index requires one of two classes modulo eight. -/
theorem even_index_square_mod_eight {n a : ℕ} (hn : 2 < n) (he : Even n)
    (heq : numDerangements n = a ^ 2) : n % 8 = 4 ∨ n % 8 = 6 := by
  by_contra h
  let m := n - 3
  have hmOdd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; have := Nat.even_iff.mp he; omega)
  have hm : m % 8 = 5 ∨ m % 8 = 7 := by dsimp [m]; have := Nat.even_iff.mp he; omega
  have hJacobi : jacobiSym (-2) m = -1 := by
    rw [jacobiSym.at_neg_two hmOdd, ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases hm with hm | hm <;> simp [hm, Nat.odd_iff.mp hmOdd]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJacobi
  refine ⟨(a : ZMod m), ?_⟩
  have hc := (ZMod.intCast_eq_intCast_iff (numDerangements n : ℤ) (-2) m).mpr
    (even_index_mod_sub_three n hn he)
  rw [heq] at hc
  push_cast at hc
  push_cast
  simpa only [pow_two] using hc.symm

theorem even_index_even_power_mod_eight {n a k : ℕ} (hn : 2 < n) (he : Even n)
    (hk : Even k) (heq : numDerangements n = a ^ k) : n % 8 = 4 ∨ n % 8 = 6 := by
  obtain ⟨r, rfl⟩ := hk
  apply even_index_square_mod_eight hn he (a := a ^ r)
  rw [heq, ← pow_mul, Nat.mul_two]

private theorem signed_cofactor (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1) * (numDerangements (n + 1) : ℤ)) - ((-1 : ℤ) ^ (n) * (numDerangements (n) : ℤ)) =
      (-1 : ℤ) ^ (n + 1) * ((numDerangements n : ℤ) + numDerangements (n + 1)) := by
  rw [pow_succ]
  ring

/-- A prime dividing the index minus one can divide the cofactor only in a specific
residue of the signed derangement sequence. -/
theorem cofactor_not_dvd_of_residue {m p : ℕ} (hp : p.Prime) (hpd : p ∣ m + 1)
    (hex : ¬ ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) :
    ¬ p ∣ numDerangements m + numDerangements (m + 1) := by
  intro hc
  obtain ⟨t, ht⟩ := hpd
  have htne : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero htne
  have hm : m = p - 1 + p * j := by
    have hpPos := hp.pos
    rw [Nat.mul_succ] at ht
    omega
  have htop : ((-1 : ℤ) ^ (m + 1) * (numDerangements (m + 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
    simpa only [Nat.zero_add, ← ht, signedDerangements_zero] using signed_mod_multiple p 0 j.succ
  have hlow : ((-1 : ℤ) ^ (m) * (numDerangements (m) : ℤ)) ≡ ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) [ZMOD (p : ℤ)] := by
    rw [hm]
    exact signed_mod_multiple p (p - 1) j
  have hcz : ((numDerangements m : ℤ) + numDerangements (m + 1)) ≡ 0 [ZMOD (p : ℤ)] := by
    have hz := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hc)
    simpa only [Nat.cast_add] using hz
  have hz : ((-1 : ℤ) ^ (m + 1) * (numDerangements (m + 1) : ℤ)) - ((-1 : ℤ) ^ (m) * (numDerangements (m) : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := by
    rw [signed_cofactor]
    simpa only [mul_zero] using hcz.mul_left ((-1 : ℤ) ^ (m + 1))
  have hdiff : 1 - ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := (htop.sub hlow).symm.trans hz
  apply hex
  simpa only [sub_sub_cancel, sub_zero] using hdiff.sub_left 1

theorem factorization_inherited_from_index {n p : ℕ} (hn : 2 < n) (hp : p.Prime)
    (hpd : p ∣ n - 1) (hex : ¬ ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) :
    (numDerangements n).factorization p = (n - 1).factorization p := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hC : ¬ p ∣ numDerangements m + numDerangements (m + 1) :=
    cofactor_not_dvd_of_residue hp (by simpa using hpd) hex
  have hCN : numDerangements m + numDerangements (m + 1) ≠ 0 :=
    fun h => hC (h ▸ dvd_zero p)
  rw [numDerangements_add_two, Nat.factorization_mul (by omega) hCN, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hC, add_zero]
  congr 2

theorem power_exponent_dvd_inherited_factorization {n p a k : ℕ} (hn : 2 < n) (hp : p.Prime)
    (hpd : p ∣ n - 1) (hex : ¬ ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)])
    (heq : numDerangements n = a ^ k) : k ∣ (n - 1).factorization p := by
  rw [← factorization_inherited_from_index hn hp hpd hex, heq, Nat.factorization_pow]
  exact ⟨a.factorization p, Finsupp.smul_apply _ _ _⟩

theorem small_good_prime {p : ℕ} (hp : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨
    p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) :
    p.Prime ∧ ¬ ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- These primes cannot occur with multiplicity one in the index minus one of a power. -/
theorem no_power_of_small_prime_exactly_once {n p a k : ℕ} (hn : 2 < n) (hk : 1 < k)
    (hp : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29)
    (hpd : p ∣ n - 1) (hp2 : ¬ p ^ 2 ∣ n - 1) (heq : numDerangements n = a ^ k) : False := by
  obtain ⟨hp, hex⟩ := small_good_prime hp
  have hn0 : n - 1 ≠ 0 := by omega
  have hpos := hp.factorization_pos_of_dvd hn0 hpd
  have hlt : (n - 1).factorization p < 2 :=
    Nat.lt_of_not_ge fun h => hp2 ((hp.pow_dvd_iff_le_factorization hn0).mpr h)
  have hval : (n - 1).factorization p = 1 := by omega
  have hdiv := power_exponent_dvd_inherited_factorization hn hp hpd hex heq
  rw [hval] at hdiv
  have hOne := Nat.dvd_one.mp hdiv
  omega

/-- On two classes modulo nine, the multiplicity of three is exactly two. -/
theorem three_factorization_mod_nine (n : ℕ) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    (numDerangements n).factorization 3 = 2 := by
  have h9 : 9 ∣ numDerangements n := by
    rw [dvd_derangements_mod]
    rcases hn with hn | hn <;> rw [hn] <;> decide +kernel
  have hmod : n % 27 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by decide)
  have hlt : n % 27 < 27 := Nat.mod_lt _ (by decide)
  have h27 : ¬27 ∣ numDerangements n := by
    rw [dvd_derangements_mod]
    have hh : n % 27 = 4 ∨ n % 27 = 7 ∨ n % 27 = 13 ∨ n % 27 = 16 ∨
        n % 27 = 22 ∨ n % 27 = 25 := by omega
    rcases hh with hh | hh | hh | hh | hh | hh <;> rw [hh] <;> decide +kernel
  have hne : numDerangements n ≠ 0 := fun h => h27 (h ▸ dvd_zero 27)
  have hLower := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hne).mp h9
  have hUpper : (numDerangements n).factorization 3 < 3 :=
    Nat.lt_of_not_ge fun h => h27 ((Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hne).mpr h)
  omega

theorem exponent_eq_two_mod_nine {n a k : ℕ} (hn : n % 9 = 4 ∨ n % 9 = 7)
    (hk : 1 < k) (heq : numDerangements n = a ^ k) : k = 2 := by
  have hval := three_factorization_mod_nine n hn
  rw [heq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hdiv : k ∣ 2 := ⟨a.factorization 3, hval.symm⟩
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdiv
  omega

end A000166

namespace OMA.R_oeis_a000166_R3

/-- The bounded range: only the fourth term is a perfect power. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 10000 →
  (∃ a k : ℕ, 1 < a ∧ 1 < k ∧ numDerangements n = a ^ k) → n = 4

/-- Even squares satisfy some rung which is a non-one square-root relation. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → Even n →
  ∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ 2 * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

/-- Odd prime exponents with `2 ^ k <= n` satisfy some rung of the same kind. -/
def H3 : Prop := ∀ n k : ℕ, 10000 < n → k.Prime → Odd k → 2 ^ k ≤ n →
  ∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ k * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

/-- The large-exponent case: even index, `n < 2 ^ k`, and `n - 1` supported on the primes
whose signed derangement is `1`. -/
def H4 : Prop := ∀ (n a k : ℕ), 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 1 < a →
  (∀ p : ℕ, p.Prime → p ∣ n - 1 →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
  numDerangements n ≠ a ^ k

theorem neg_one_sq_int (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨n, by ring⟩

/-- The signed period in rung form. -/
theorem rung_modEq (n s : ℕ) (hs : 2 * s < n) :
    (numDerangements n : ℤ) ≡ (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) [ZMOD ((n - s : ℕ) : ℤ)] := by
  have h := A000166.signed_mod_period (n - s) s
  rw [show s + (n - s) = n by omega] at h
  have h2 := Int.ModEq.mul_left ((-1 : ℤ) ^ n) h
  have hl : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n * (numDerangements n : ℤ)) = (numDerangements n : ℤ) := by
    rw [← mul_assoc, neg_one_sq_int, one_mul]
  have hr : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ s * (numDerangements s : ℤ))
      = (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) := by
    rw [← mul_assoc, ← pow_add, show n + s = (n - s) + 2 * s by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rwa [hl, hr] at h2

/-- The rung law behind both sieves. -/
theorem rung (n a k s q t : ℕ) (heq : numDerangements n = a ^ k) (hs : 2 * s < n)
    (hq : q.Prime) (hkt : k * t = q - 1) (hqs : q ∣ n - s) (hqsD : ¬ q ∣ numDerangements s) :
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t = 1 := by
  have := Fact.mk hq
  have hc := rung_modEq n s hs
  have hcq : (numDerangements n : ℤ) ≡ (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hqs) hc
  have hZ : ((numDerangements n : ℤ) : ZMod q)
      = (((-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) : ℤ) : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcq
  have key : ((a : ZMod q)) ^ k = (((-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) : ℤ) : ZMod q) := by
    rw [← hZ, heq]
    push_cast
    ring
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at hkt
    have := hq.two_le
    omega
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hqa : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
    have hqDn : q ∣ numDerangements n := heq ▸ dvd_pow hqa hk0
    have hDn0 : (numDerangements n : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact Int.natCast_dvd_natCast.mpr hqDn
    have hs0 : (-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) ≡ 0 [ZMOD (q : ℤ)] :=
      hcq.symm.trans hDn0
    have hm := Int.ModEq.mul_left ((-1 : ℤ) ^ (n - s)) hs0
    rw [← mul_assoc, neg_one_sq_int, one_mul, mul_zero] at hm
    exact hqsD (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hm))
  rw [← key, ← pow_mul, hkt]
  exact ZMod.pow_card_sub_one_eq_one ha0

/-- Every exponent is a prime exponent. -/
theorem prime_exponent {a k : ℕ} (ha : 1 < a) (hk : 1 < k) :
    ∃ b p : ℕ, 1 < b ∧ p.Prime ∧ a ^ k = b ^ p := by
  obtain ⟨p, hp, q, hq⟩ := Nat.ne_one_iff_exists_prime_dvd.mp (ne_of_gt hk)
  have hqne : q ≠ 0 := by
    rintro rfl
    simp at hq
    omega
  refine ⟨a ^ q, p, Nat.one_lt_pow hqne ha, hp, ?_⟩
  rw [hq, ← pow_mul, Nat.mul_comm p q]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000166.main := by
  intro hBound hEven hOdd hLarge
  refine ⟨A000166.fourth_term, ?_⟩
  intro n hn hpow
  by_cases hb : n ≤ 10000
  · exact hBound n hn hb hpow
  · have hbig : 10000 < n := by omega
    exfalso
    obtain ⟨a, k, ha, hk, heq⟩ := hpow
    obtain ⟨b, p, hb', hp, hpow'⟩ := prime_exponent ha hk
    have heq' : numDerangements n = b ^ p := heq.trans hpow'
    rcases hp.eq_two_or_odd' with h2p | hoddp
    · subst h2p
      rcases Nat.even_or_odd n with hne | hno
      · obtain ⟨s, q, t, hs, hq, h2t, hqs, hqsD, hcontra⟩ := hEven n hbig hne
        exact hcontra (rung n b 2 s q t heq' hs hq h2t hqs hqsD)
      · exact A000166.odd_index_not_square n hn hno ⟨b, heq'⟩
    · by_cases h2k : 2 ^ p ≤ n
      · obtain ⟨s, q, t, hs, hq, hpt, hqs, hqsD, hcontra⟩ := hOdd n p hbig hp hoddp h2k
        exact hcontra (rung n b p s q t heq' hs hq hpt hqs hqsD)
      · have hne : Even n := by
          rcases Nat.even_or_odd n with h | h
          · exact h
          · exfalso
            have hpv : p ∣ (n - 1).factorization 2 :=
              (A000166.odd_index_power_constraints hn h heq').2
            have h2dvd : 2 ∣ n - 1 := by
              obtain ⟨m, hm⟩ := h
              exact ⟨m, by omega⟩
            have hnev : n - 1 ≠ 0 := by omega
            have hpos : 0 < (n - 1).factorization 2 :=
              Nat.prime_two.factorization_pos_of_dvd hnev h2dvd
            have hle : p ≤ (n - 1).factorization 2 := Nat.le_of_dvd hpos hpv
            have h16 : 2 ^ p ≤ 2 ^ ((n - 1).factorization 2) := pow_le_pow_right' (by norm_num) hle
            have hdvd : 2 ^ ((n - 1).factorization 2) ∣ n - 1 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization hnev).mpr le_rfl
            have h30 : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
            omega
        refine hLarge n b p hbig hne hp hoddp (by omega) hb' ?_ heq'
        intro q hqp hqd
        by_contra hbad
        have hkvd : p ∣ (n - 1).factorization q :=
          A000166.power_exponent_dvd_inherited_factorization (by omega) hqp hqd hbad heq'
        have hnev : n - 1 ≠ 0 := by omega
        have hpos : 0 < (n - 1).factorization q := hqp.factorization_pos_of_dvd hnev hqd
        have hle : p ≤ (n - 1).factorization q := Nat.le_of_dvd hpos hkvd
        have h16 : 2 ^ p ≤ 2 ^ ((n - 1).factorization q) := pow_le_pow_right' (by norm_num) hle
        have h17 : 2 ^ ((n - 1).factorization q) ≤ q ^ ((n - 1).factorization q) :=
          pow_le_pow_left' hqp.two_le _
        have hdvd : q ^ ((n - 1).factorization q) ∣ n - 1 :=
          (hqp.pow_dvd_iff_le_factorization hnev).mpr le_rfl
        have h18 : q ^ ((n - 1).factorization q) ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
        omega

end OMA.R_oeis_a000166_R3
