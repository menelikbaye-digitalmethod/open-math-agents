import OMAStatements.S_oeis_a014945

-- Reduction oeis-a014945.R1 of OEIS A014945
-- Credit: @timehub-uk
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Let `k ∣ 4 ^ k - 1` (`k > 0`), `N = 4 ^ k - 1` and `Q = N / k`. Everything except unknown
Wieferich primes is proved here.

* `N` is odd, so `k` is odd and `2 ∤ Q`.
* If `p ^ 2 ∣ Q` for an odd prime `p`, let `g = gcd(k, p - 1)`. Then `p ∣ 4 ^ g - 1`, and lifting
  the exponent along `k = g m` gives `v_p(N) = v_p(4 ^ g - 1) + v_p(k)` (as `p ∤ g`). Since
  `v_p(N) = v_p(k) + v_p(Q) ≥ v_p(k) + 2`, `p ^ 2 ∣ 4 ^ g - 1 ∣ 4 ^ (p - 1) - 1`, and as
  `p ∤ 2 ^ (p - 1) + 1`, `p` is a Wieferich prime: `p ^ 2 ∣ 2 ^ (p - 1) - 1`
  (`wieferich_of_sq_dvd`).
* The two known Wieferich primes never divide `N`: `4 ^ k ≡ 1 (mod 1093)` with `k` odd would give
  `4 ^ 91 ≡ 1`, but `4 ^ 91 ≡ -1 (mod 1093)`; and `5 ∤ k` (else `4 ^ k ≡ 1 (mod 5)` makes `k` even),
  so `4 ^ k ≡ 1 (mod 3511)` would give `4 ^ 351 ≡ 1`, but `4 ^ 351 ≡ 785 (mod 3511)`.

Left open: a square of an unknown Wieferich prime dividing `Q`, split by whether `p ∣ k`.
-/

namespace OMA.R_oeis_a014945_R1

/-- No unknown Wieferich prime `p ∤ k` has `p ^ 2 ∣ (4 ^ k - 1) / k`. -/
def H1 : Prop :=
  ∀ k p : ℕ, 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

/-- No unknown Wieferich prime `p ∣ k` has `p ^ 2 ∣ (4 ^ k - 1) / k`. -/
def H2 : Prop :=
  ∀ k p : ℕ, 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

/-- A prime `q ∣ 4 ^ k - 1` gives `4 ^ k = 1` in `ZMod q`. -/
lemma four_pow_eq_one {q k : ℕ} (h : q ∣ 4 ^ k - 1) : (4 : ZMod q) ^ k = 1 := by
  have h0 : ((4 ^ k - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))] at h0
  push_cast at h0
  exact sub_eq_zero.mp h0

/-- `4 ^ k - 1` is odd for `k > 0`, so a divisor `k` of it is odd. -/
lemma odd_of_dvd {k : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1) : ¬ 2 ∣ k := by
  intro h2
  have h := h2.trans hkd
  have h4 : 2 ∣ 4 ^ k := (by norm_num : (2 : ℕ) ∣ 4).trans (dvd_pow_self 4 hk.ne')
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  omega

set_option maxRecDepth 100000 in
/-- `1093 ∤ 4 ^ k - 1` for odd `k`. -/
lemma not_dvd_1093 {k : ℕ} (hodd : ¬ 2 ∣ k) : ¬ 1093 ∣ 4 ^ k - 1 := by
  intro h
  have hk := four_pow_eq_one h
  have h182 : (4 : ZMod 1093) ^ 182 = 1 := by decide
  have hg : (4 : ZMod 1093) ^ Nat.gcd k 182 = 1 := pow_gcd_eq_one.2 ⟨hk, h182⟩
  have hgd : Nat.gcd k 182 ∣ 91 := by
    have h1 : Nat.Coprime (Nat.gcd k 182) 2 :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left k 182)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
    have h2 : Nat.gcd k 182 ∣ 2 * 91 := Nat.gcd_dvd_right k 182
    exact h1.dvd_of_dvd_mul_left h2
  obtain ⟨t, ht⟩ := hgd
  have h91 : (4 : ZMod 1093) ^ 91 = 1 := by rw [ht, pow_mul, hg, one_pow]
  revert h91
  decide

set_option maxRecDepth 100000 in
/-- `3511 ∤ 4 ^ k - 1` when `k ∣ 4 ^ k - 1`. -/
lemma not_dvd_3511 {k : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1) : ¬ 3511 ∣ 4 ^ k - 1 := by
  intro h
  have hodd := odd_of_dvd hk hkd
  -- `5 ∤ k`: otherwise `4 ^ k ≡ 1 (mod 5)` with `4 ≡ -1` forces `k` even.
  have h5 : ¬ 5 ∣ k := by
    intro h5
    have h45 := four_pow_eq_one (h5.trans hkd)
    have hm : (4 : ZMod 5) = -1 := by decide
    rw [hm] at h45
    rcases Nat.even_or_odd k with he | ho
    · exact hodd (even_iff_two_dvd.1 he)
    · rw [ho.neg_one_pow] at h45
      revert h45
      decide
  have hk3 := four_pow_eq_one h
  have h1755 : (4 : ZMod 3511) ^ 1755 = 1 := by
    have e : ((4 ^ 1755 : ℕ) : ZMod 3511) = ((1 : ℕ) : ZMod 3511) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    exact_mod_cast e
  have hg : (4 : ZMod 3511) ^ Nat.gcd k 1755 = 1 := pow_gcd_eq_one.2 ⟨hk3, h1755⟩
  have hgd : Nat.gcd k 1755 ∣ 351 := by
    have h1 : Nat.Coprime (Nat.gcd k 1755) 5 :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left k 1755)
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5).symm
    have h2 : Nat.gcd k 1755 ∣ 5 * 351 := Nat.gcd_dvd_right k 1755
    exact h1.dvd_of_dvd_mul_left h2
  obtain ⟨t, ht⟩ := hgd
  have h351 : (4 : ZMod 3511) ^ 351 = 1 := by rw [ht, pow_mul, hg, one_pow]
  have e : ((4 ^ 351 : ℕ) : ZMod 3511) = ((1 : ℕ) : ZMod 3511) := by exact_mod_cast h351
  rw [ZMod.natCast_eq_natCast_iff'] at e
  revert e
  decide

/-- If `k ∣ 4 ^ k - 1` and `p ^ 2 ∣ (4 ^ k - 1) / k` for an odd prime `p`, then `p` is a
Wieferich prime. -/
lemma wieferich_of_sq_dvd {k p : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1) (hp : p.Prime)
    (hp2 : p ≠ 2) (hsq : p ^ 2 ∣ (4 ^ k - 1) / k) : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set N := 4 ^ k - 1 with hN
  have hN1 : 1 < 4 ^ k := Nat.one_lt_pow hk.ne' (by norm_num)
  have hN0 : N ≠ 0 := by omega
  have hQ : N / k * k = N := Nat.div_mul_cancel hkd
  have hQ0 : N / k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ
    exact hN0 hQ.symm
  have hpN : p ∣ N := (dvd_pow_self p (by norm_num)).trans (hsq.trans (Nat.div_dvd_of_dvd hkd))
  have hp4 : ¬ p ∣ 4 := by
    intro h
    have : p ∣ 2 ^ 2 := by norm_num; exact h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
  -- `g = gcd(k, p - 1)` and `p ∣ 4 ^ g - 1`.
  set g := Nat.gcd k (p - 1) with hg
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp4 ((ZMod.natCast_eq_zero_iff _ _).1 h')
  have hg1 : (4 : ZMod p) ^ g = 1 :=
    pow_gcd_eq_one.2 ⟨four_pow_eq_one hpN, ZMod.pow_card_sub_one_eq_one h4ne⟩
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hpg : p ∣ 4 ^ g - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    rw [hg1, sub_self]
  have hgp : ¬ p ∣ g := by
    intro h
    have hle : g ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.gcd_dvd_right _ _)
    have := Nat.le_of_dvd hg0 h
    omega
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left k (p - 1)
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  -- Lifting the exponent.
  have hlte : padicValNat p N = padicValNat p (4 ^ g - 1) + padicValNat p m := by
    have h := padicValNat.pow_sub_pow (p := p) hpodd (x := 4 ^ g) (y := 1)
      (Nat.one_lt_pow hg0.ne' (by norm_num)) hpg
      (fun h => hp4 (hp.dvd_of_dvd_pow h)) hm0
    rw [one_pow, ← pow_mul, ← hm] at h
    exact h
  have hvk : padicValNat p k = padicValNat p m := by
    have hk' : k = g * m := hm
    rw [hk', padicValNat.mul hg0.ne' hm0, padicValNat.eq_zero_of_not_dvd hgp, zero_add]
  have hvN : padicValNat p N = padicValNat p (N / k) + padicValNat p k := by
    rw [← padicValNat.mul hQ0 hk.ne', hQ]
  have hvQ : 2 ≤ padicValNat p (N / k) := (padicValNat_dvd_iff_le hQ0).1 hsq
  have hv : 2 ≤ padicValNat p (4 ^ g - 1) := by omega
  have hsq4 : p ^ 2 ∣ 4 ^ g - 1 :=
    (pow_dvd_pow p hv).trans pow_padicValNat_dvd
  -- `4 ^ g - 1 ∣ 4 ^ (p - 1) - 1` and `p ∤ 2 ^ (p - 1) + 1`.
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k (p - 1)
  have hdiv : 4 ^ g - 1 ∣ 4 ^ (p - 1) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (4 ^ g) 1 t
    rwa [one_pow, ← pow_mul, ← ht] at this
  have hfac : 4 ^ (p - 1) - 1 = (2 ^ (p - 1) - 1) * (2 ^ (p - 1) + 1) := by
    have e : 4 ^ (p - 1) = 2 ^ (p - 1) * 2 ^ (p - 1) := by
      rw [← mul_pow]; norm_num
    obtain ⟨b, hb⟩ : ∃ b, 2 ^ (p - 1) = b + 1 := ⟨2 ^ (p - 1) - 1, by
      have := @Nat.one_le_two_pow (p - 1); omega⟩
    rw [e, hb, show (b + 1) * (b + 1) = (b * b + 2 * b) + 1 by ring, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    ring
  have hplus : ¬ p ∣ 2 ^ (p - 1) + 1 := by
    intro h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff _ _).1 h'))
    have h0 : ((2 ^ (p - 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h0
    rw [ZMod.pow_card_sub_one_eq_one h2ne] at h0
    have : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← h0]
      norm_num
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff _ _).1 this))
  have hcop : Nat.Coprime (p ^ 2) (2 ^ (p - 1) + 1) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hplus)
  have hall : p ^ 2 ∣ (2 ^ (p - 1) - 1) * (2 ^ (p - 1) + 1) := hfac ▸ hsq4.trans hdiv
  exact hcop.dvd_of_dvd_mul_right hall

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014945.main := by
  intro h1 h2 k hk hkd
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hsq : p ^ 2 ∣ (4 ^ k - 1) / k := by rwa [sq]
  have hpN : p ∣ 4 ^ k - 1 :=
    (dvd_pow_self p (by norm_num)).trans (hsq.trans (Nat.div_dvd_of_dvd hkd))
  by_cases e2 : p = 2
  · subst e2
    have h4 : 2 ∣ 4 ^ k := (by norm_num : (2 : ℕ) ∣ 4).trans (dvd_pow_self 4 hk.ne')
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  by_cases e1 : p = 1093
  · subst e1
    exact not_dvd_1093 (odd_of_dvd hk hkd) hpN
  by_cases e3 : p = 3511
  · subst e3
    exact not_dvd_3511 hk hkd hpN
  have hw := wieferich_of_sq_dvd hk hkd hp e2 hsq
  by_cases hpk : p ∣ k
  · exact h2 k p hk hkd hp e1 e3 hw hpk hsq
  · exact h1 k p hk hkd hp e1 e3 hw hpk hsq

end OMA.R_oeis_a014945_R1
