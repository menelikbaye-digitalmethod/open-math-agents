import OMAStatements.S_mo_326123

-- Reduction mo-326123.R1 of MathOverflow 326123 (OEIS A006517)
-- Credit: @timehub-uk
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Everything except two Wieferich cases is proved here. Let `n ∣ 2 ^ n + 2` and `p ^ 2 ∣ n`.

* `p = 2` is impossible: `4 ∣ n` gives `4 ∣ 2 ^ n`, so `4 ∣ 2`.
* For an odd prime `p`, `2 ^ (n - 1) ≡ -1 (mod p ^ 2)`, so the order of `2` modulo `p ^ 2`
  divides `2 (n - 1)`, which is prime to `p` (as `p ∣ n`). It also divides `φ (p ^ 2) = p (p - 1)`,
  hence it divides `p - 1`: `p` is a Wieferich prime, `p ^ 2 ∣ 2 ^ (p - 1) - 1`
  (`wieferich_of_sq_dvd`).
* `p = 3511` is impossible, even without the square: `2` has odd order `1755` modulo `3511`, so
  `2 ^ (n - 1) ≡ -1 (mod 3511)` would give `-1 = 1` (`not_dvd_3511`).

Left open: the Wieferich prime `1093` (where `2` has order `364 = 4 · 91`, so a square factor
`1093 ^ 2` forces `n ≡ 3 (mod 4)`), and any Wieferich prime other than `1093` and `3511`.
-/

namespace OMA.R_mo_326123_R1

/-- No `n ∣ 2 ^ n + 2` is divisible by `1093 ^ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ∣ 2 ^ n + 2 → ¬ 1093 ^ 2 ∣ n

/-- No `n ∣ 2 ^ n + 2` is divisible by `p ^ 2` for a Wieferich prime `p` other than `1093` and
`3511`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0 < n → n ∣ 2 ^ n + 2 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ^ 2 ∣ n

/-- From `M ∣ 2 ^ (m + 1) + 2` with `2` a unit modulo `M`: `2 ^ m = -1` in `ZMod M`. -/
lemma two_pow_eq_neg_one {M m : ℕ} (hM : M ∣ 2 ^ (m + 1) + 2) (hu : IsUnit (2 : ZMod M)) :
    (2 : ZMod M) ^ m = -1 := by
  have h0 : ((2 ^ (m + 1) + 2 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hM
  push_cast at h0
  have h1 : (2 : ZMod M) * (2 ^ m + 1) = 0 := by
    rw [mul_add, mul_one, ← pow_succ']
    exact h0
  have h2 := (hu.mul_right_eq_zero).1 h1
  exact eq_neg_of_add_eq_zero_left h2

/-- If `n ∣ 2 ^ n + 2` and `p ^ 2 ∣ n` for an odd prime `p`, then `p` is a Wieferich prime. -/
lemma wieferich_of_sq_dvd {n p : ℕ} (hn : 0 < n) (hdvd : n ∣ 2 ^ n + 2) (hp : p.Prime)
    (hp2 : p ≠ 2) (hsq : p ^ 2 ∣ n) : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcop2 : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2 with hudef
  have hu2 : ((u : ZMod (p ^ 2))) = 2 := by
    rw [hudef, ZMod.coe_unitOfCoprime]
    norm_num
  have hM : p ^ 2 ∣ 2 ^ (m + 1) + 2 := hsq.trans hdvd
  have hm : (2 : ZMod (p ^ 2)) ^ m = -1 := two_pow_eq_neg_one hM (hu2 ▸ u.isUnit)
  have hum : u ^ m = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu2, hm, Units.val_neg, Units.val_one]
  have hord2 : orderOf u ∣ 2 * m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hum, neg_one_sq]
  have hordφ : orderOf u ∣ p * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
    rwa [Nat.totient_prime_pow hp (by norm_num), pow_one] at h
  have hpm : ¬ p ∣ 2 * m := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · have hpn : p ∣ m + 1 := (dvd_pow_self p (by norm_num)).trans hsq
      have : p ∣ 1 := (Nat.dvd_add_right h).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hcop : Nat.Coprime (orderOf u) p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hpm (h.trans hord2)
  have hordp : orderOf u ∣ p - 1 := hcop.dvd_of_dvd_mul_left hordφ
  have hup : u ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hordp
  have h2p : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) hup
    simpa [Units.val_pow_eq_pow_val, hu2] using this
  have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le]
  push_cast
  rw [h2p, sub_self]

set_option maxRecDepth 100000 in
/-- `3511` never divides an `n` with `n ∣ 2 ^ n + 2`: `2` has odd order modulo `3511`. -/
lemma not_dvd_3511 {n : ℕ} (hn : 0 < n) (hdvd : n ∣ 2 ^ n + 2) : ¬ 3511 ∣ n := by
  intro h3
  have hp : Nat.Prime 3511 := by norm_num
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : IsUnit (2 : ZMod 3511) := by
    apply Ne.isUnit
    intro h
    have h' : ((2 : ℕ) : ZMod 3511) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    norm_num at h'
  have hm : (2 : ZMod 3511) ^ m = -1 := two_pow_eq_neg_one (h3.trans hdvd) hu
  have h1755 : (2 : ZMod 3511) ^ 1755 = 1 := by
    have h : ((2 ^ 1755 : ℕ) : ZMod 3511) = ((1 : ℕ) : ZMod 3511) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    exact_mod_cast h
  have key : (-1 : ZMod 3511) = 1 := by
    calc (-1 : ZMod 3511) = (-1) ^ 1755 := by norm_num
      _ = ((2 : ZMod 3511) ^ m) ^ 1755 := by rw [hm]
      _ = ((2 : ZMod 3511) ^ 1755) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [h1755, one_pow]
  have h2 : ((2 : ℕ) : ZMod 3511) = 0 := by
    have : (1 : ZMod 3511) + 1 = 0 := by
      calc (1 : ZMod 3511) + 1 = 1 + -(-1) := by ring
        _ = 0 := by rw [key]; ring
    push_cast
    rw [← this]
    norm_num
  rw [ZMod.natCast_eq_zero_iff] at h2
  norm_num at h2

theorem main : H1 → H2 → type_of% @OMA.S_mo_326123.main := by
  intro h1 h2 n hn hdvd
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hsq : p ^ 2 ∣ n := by rwa [sq]
  by_cases e2 : p = 2
  · subst e2
    -- `4 ∣ n` forces `4 ∣ 2 ^ n`, hence `4 ∣ 2`.
    have h4 : 4 ∣ 2 ^ n + 2 := hsq.trans hdvd
    have hn4 : 4 ≤ n := Nat.le_of_dvd hn hsq
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [pow_add] at h4
    norm_num at h4
    omega
  by_cases e1 : p = 1093
  · subst e1
    exact h1 n hn hdvd hsq
  by_cases e3 : p = 3511
  · subst e3
    exact not_dvd_3511 hn hdvd ((dvd_pow_self 3511 (by norm_num)).trans hsq)
  exact h2 n p hn hdvd hp e1 e3 (wieferich_of_sq_dvd hn hdvd hp e2 hsq) hsq

end OMA.R_mo_326123_R1
