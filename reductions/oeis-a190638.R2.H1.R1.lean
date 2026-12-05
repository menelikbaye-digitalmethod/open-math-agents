import OMAReductions.R_oeis_a190638_R2

-- Reduction oeis-a190638.R2.H1.R1 of step oeis-a190638.R2.H1
-- Credit: @muhuuh

/-!
Step R2.H1: a composite term `n` of A190638 (least prime factor below that of `2 n - 1`) is not
divisible by 3. With 3 ∣ n the side condition on least prime factors always holds, so the step says:
no term is divisible by 3.

Put `m = 2 n - 1` and `b = n m`. From `x ≡ 0 (mod n)` a term satisfies `2^(b-1) ≡ 1 (mod n)`, and
(R2, `term_facts`) `2^b ≡ -1 (mod m)`. If `3 ∣ n` then `3 ∣ b`, and `b` is odd, so `b - 1 ≡ 2 (mod 6)`.

Closed here:
* `9 ∣ n`: `2^(b-1) ≡ 2^2 = 4 (mod 9)`, not 1.
* `7 ∣ n`: `2^(b-1) ≡ 2^2 = 4 (mod 7)`, not 1.
* `n = 3 p^e` with `p` prime: modulo `p - 1` we have `n ≡ 3` and `b - 1 ≡ 3 * 5 - 1 = 14`, so Fermat
  gives `2^14 ≡ 1 (mod p)`, hence `p ∣ 16383 = 3 * 43 * 127` and `p ∈ {43, 127}`.
  If `e ≥ 2`: modulo `φ(p^2) = p (p - 1)` we have `p^e ≡ p`, so
  `2^(b-1) ≡ 2^((3p(6p-1)-1) mod p(p-1)) (mod p^2)`, which is `1076 (mod 43^2)` resp.
  `2287 (mod 127^2)`, not 1. If `e = 1`: `n = 129` or `381`, and `m = 257` resp. `761` does not
  divide `2^b + 1`.
* `m = q^f` a prime power: `q - 1 ∣ q^f - 1 = 2 (n - 1)`, so `b = n q^f` is coprime to `q - 1`;
  from `2^(2b) ≡ 1` and `2^(q-1) ≡ 1 (mod q)` we get `2^2 ≡ 1`, so `q = 3`, but `3 ∤ m` as `3 ∣ n`.

Left open: terms `n = 3 k` (so `k` coprime to 3 and 7) where `k` has at least two distinct prime
factors and `2 n - 1` is not a prime power. H1 is the case of exactly two distinct prime factors
of `k`, H2 the case of at least three.
-/

namespace OMA.R_oeis_a190638_R2_H1_R1

open OMA.S_oeis_a190638

/-- No term `n = 3 k` (with `9 ∤ n`, `7 ∤ n`, `2 n - 1` not a prime power) where `k` has exactly
two distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → 3 ∣ n → ¬ 9 ∣ n → ¬ 7 ∣ n →
  ¬ IsPrimePow (2 * n - 1) → (n / 3).primeFactors.card = 2 → False

/-- No term `n = 3 k` (with `9 ∤ n`, `7 ∤ n`, `2 n - 1` not a prime power) where `k` has at least
three distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → 3 ∣ n → ¬ 9 ∣ n → ¬ 7 ∣ n →
  ¬ IsPrimePow (2 * n - 1) → 3 ≤ (n / 3).primeFactors.card → False

lemma pow_modEq_mod (a k L M : ℕ) (h : a ^ L ≡ 1 [MOD M]) : a ^ k ≡ a ^ (k % L) [MOD M] := by
  have := (h.pow (k / L)).mul_right (a ^ (k % L))
  rwa [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

-- A term satisfies `2^(b-1) ≡ 1 (mod n)`.
lemma term_n (n : ℕ) (h : isTerm n) : n ∣ 2 ^ (n * (2 * n - 1) - 1) - 1 := by
  obtain ⟨_, h2⟩ := h
  simp only at h2
  obtain ⟨hx, _, _⟩ := h2
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)] at hx
  exact Nat.dvd_of_mod_eq_zero hx

lemma modEq_of_dvd {n d X : ℕ} (hX : n ∣ 2 ^ X - 1) (hd : d ∣ n) : 2 ^ X ≡ 1 [MOD d] :=
  ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (hd.trans hX)).symm

-- n = 129: m = 257 and 2^b ≡ 2 (mod 257), as 2^16 ≡ 1.
lemma m129 : ¬ 257 ∣ 2 ^ 33153 + 1 := by
  intro h
  have h1 := pow_modEq_mod 2 33153 16 257 (by decide)
  rw [show 33153 % 16 = 1 by norm_num, pow_one] at h1
  unfold Nat.ModEq at h1
  generalize 2 ^ 33153 = X at h h1
  omega

-- n = 381: m = 761 and 2^b ≡ 2 (mod 761), as 2^380 ≡ 1.
lemma m381 : ¬ 761 ∣ 2 ^ 289941 + 1 := by
  intro h
  have h380 : 2 ^ 380 ≡ 1 [MOD 761] := by
    rw [show 380 = 20 * 19 by norm_num, pow_mul]
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    decide
  have h1 := pow_modEq_mod 2 289941 380 761 h380
  rw [show 289941 % 380 = 1 by norm_num, pow_one] at h1
  unfold Nat.ModEq at h1
  generalize 2 ^ 289941 = X at h h1
  omega

/-- If `3 ∣ n` for a term `n`, then `2 n - 1` is not a prime power. -/
lemma not_primePow_m (n : ℕ) (h4 : n % 4 = 1) (hn2 : 2 ≤ n) (h3d : 3 ∣ n)
    (hpow : (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1) : ¬ IsPrimePow (2 * n - 1) := by
  rintro ⟨q, f, hq, hf, hqf⟩
  rw [← Nat.prime_iff] at hq
  haveI := Fact.mk hq
  have hqm : q ∣ 2 * n - 1 := by rw [← hqf]; exact dvd_pow_self q (by omega)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    have := hq.two_le
    omega
  have hf' : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * (2 * n - 1))) = 1 := by
    rw [mul_comm, pow_mul, hpowq]; norm_num
  have hq1 : q - 1 ∣ 2 * (n - 1) := by
    have h1 : q - 1 ∣ q ^ f - 1 := Nat.sub_one_dvd_pow_sub_one q f
    rw [hqf] at h1
    have e : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
    rwa [e] at h1
  have hcop : Nat.Coprime (n * (2 * n - 1)) (q - 1) := by
    apply Nat.Coprime.mul
    · apply Nat.Coprime.coprime_dvd_right hq1
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      · exact (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right n)
    · rw [← hqf]
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_self_sub_right (by have := hq.two_le; omega)).mpr
        (Nat.coprime_one_right q)
  have hg2 : Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) ∣ 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsq, hf'⟩
  have h4one : (2 : ZMod q) ^ 2 = 1 := by
    obtain ⟨c, hc⟩ := hg2
    rw [hc, pow_mul, hgpow, one_pow]
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) ^ 2 - 1 = 0 := by rw [h4one]; ring
    push_cast
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h3zero
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero)

theorem main : H1 → H2 → OMA.R_oeis_a190638_R2.H1 := by
  intro g1 g2 n hn _ _ h3
  have h3d : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
  obtain ⟨h4, hn2, hpow⟩ := OMA.R_oeis_a190638_R2.term_facts n hn
  have hX := term_n n hn
  have hmpp := not_primePow_m n h4 hn2 h3d hpow
  set b := n * (2 * n - 1) with hb
  have hb1 : 1 ≤ b := by rw [hb]; exact Nat.mul_pos (by omega) (by omega)
  have h3b : 3 ∣ b := Dvd.dvd.mul_right h3d _
  have hbodd : b % 2 = 1 := by
    have e1 : n % 2 = 1 := by omega
    have e2 : (2 * n - 1) % 2 = 1 := by omega
    rw [hb, Nat.mul_mod, e1, e2]
  have hb6 : (b - 1) % 6 = 2 := by omega
  have hb3 : (b - 1) % 3 = 2 := by omega
  have hdvdm : 2 * n - 1 ∣ 2 ^ b + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hpow]; ring
  -- 9 does not divide n
  have h9 : ¬ 9 ∣ n := by
    intro h9
    have h := modEq_of_dvd hX h9
    have h' := pow_modEq_mod 2 (b - 1) 6 9 (by decide)
    rw [hb6] at h'
    have := h'.symm.trans h
    revert this; decide
  -- 7 does not divide n
  have h7 : ¬ 7 ∣ n := by
    intro h7
    have h := modEq_of_dvd hX h7
    have h' := pow_modEq_mod 2 (b - 1) 3 7 (by decide)
    rw [hb3] at h'
    have := h'.symm.trans h
    revert this; decide
  obtain ⟨k, hnk⟩ := id h3d
  have hdiv : n / 3 = k := by omega
  rcases Nat.lt_or_ge k.primeFactors.card 2 with hc | hc
  swap
  · rcases Nat.eq_or_lt_of_le hc with hc2 | hc3
    · exact g1 n hn h3d h9 h7 hmpp (by rw [hdiv]; exact hc2.symm)
    · exact g2 n hn h3d h9 h7 hmpp (by rw [hdiv]; exact hc3)
  -- k is a power of a single prime p
  have hk2 : 2 ≤ k := by omega
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hc1 : k.primeFactors.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨p, hp1⟩ := Finset.card_eq_one.mp hc1
  have hpk : p ∈ k.primeFactors := by rw [hp1]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpk
  have hpdk : p ∣ k := Nat.dvd_of_mem_primeFactors hpk
  have hk0 : k ≠ 0 := by omega
  have hkeq : k = p ^ k.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hk0
    (fun {d} hd hdk => by
      have hdm : d ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdk, hk0⟩
      rw [hp1] at hdm
      exact Finset.mem_singleton.mp hdm)
  set e := k.primeFactorsList.length with he
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, pow_zero] at hkeq
      omega
    · exact h
  have hn_eq : n = 3 * p ^ e := by rw [hnk, ← hkeq]
  have hpn : p ∣ n := by rw [hnk]; exact Dvd.dvd.mul_left hpdk 3
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply h9
    rw [hn_eq]
    have : 3 ∣ 3 ^ e := dvd_pow_self 3 (Nat.one_le_iff_ne_zero.mp he1)
    exact Nat.mul_dvd_mul_left 3 this
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  -- reduce the exponent modulo p - 1
  obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hpm1 : p - 1 = N := by omega
  have hp1N : ((p : ℕ) : ZMod N) = 1 := by
    rw [hN]; push_cast; rw [ZMod.natCast_self, zero_add]
  have hnN : ((n : ℕ) : ZMod N) = 3 := by
    rw [hn_eq]; push_cast; rw [hp1N, one_pow, mul_one]
  have h2n : 1 ≤ 2 * n := by omega
  have keyN : ((b - 1 : ℕ) : ZMod N) = ((14 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hb1, hb]
    push_cast [Nat.cast_sub h2n]
    rw [hnN]
    norm_num
  have hmodN : (b - 1) % N = 14 % N := (ZMod.natCast_eq_natCast_iff' _ _ _).mp keyN
  have hferm : 2 ^ N ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp, hpm1] at this
  have hpX : 2 ^ (b - 1) ≡ 1 [MOD p] := modEq_of_dvd hX hpn
  have h14 : 2 ^ 14 ≡ 1 [MOD p] := by
    have a1 := pow_modEq_mod 2 (b - 1) N p hferm
    have a2 := pow_modEq_mod 2 14 N p hferm
    rw [hmodN] at a1
    exact a2.trans (a1.symm.trans hpX)
  have hp16383 : p ∣ 3 * (43 * 127) := by
    have := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2 ^ 14)).mp h14.symm
    norm_num at this ⊢
    exact this
  have hp43 : p = 43 ∨ p = 127 := by
    rcases (Nat.Prime.dvd_mul hp).mp hp16383 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h) hp3
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
  rcases Nat.eq_or_lt_of_le he1 with he1' | he2
  · -- e = 1: n = 129 or n = 381, and m does not divide 2^b + 1
    rw [← he1', pow_one] at hn_eq
    rw [hb, hn_eq] at hdvdm
    rcases hp43 with rfl | rfl
    · revert hdvdm; norm_num; exact m129
    · revert hdvdm; norm_num; exact m381
  · -- e ≥ 2: work modulo p^2
    have hp2n : p ^ 2 ∣ n := by
      rw [hn_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow p he2) 3
    have hX2 : 2 ^ (b - 1) ≡ 1 [MOD p ^ 2] := modEq_of_dvd hX hp2n
    have hcop2 : Nat.Coprime 2 (p ^ 2) := Nat.Coprime.pow_right 2 hcop
    have heul : 2 ^ (p * N) ≡ 1 [MOD p ^ 2] := by
      have := Nat.ModEq.pow_totient hcop2
      rw [Nat.totient_prime_pow hp (by norm_num)] at this
      have h21 : p ^ (2 - 1) = p := by norm_num
      rwa [h21, hpm1] at this
    have hsq : ((p : ℕ) : ZMod (p * N)) ^ 2 = (p : ZMod (p * N)) := by
      have h' : ((p ^ 2 : ℕ) : ZMod (p * N)) = ((p * N + p : ℕ) : ZMod (p * N)) := by
        rw [show p ^ 2 = p * N + p by rw [hN]; ring]
      rw [Nat.cast_pow, Nat.cast_add, ZMod.natCast_self, zero_add] at h'
      exact h'
    have hpe : ∀ j, 1 ≤ j → ((p : ℕ) : ZMod (p * N)) ^ j = p := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact pow_one _
      | succ j hj ih => rw [pow_succ, ih, ← pow_two, hsq]
    have hnL : ((n : ℕ) : ZMod (p * N)) = 3 * p := by
      rw [hn_eq]; push_cast; rw [hpe e he1]
    have h6 : 1 ≤ 6 * p := by omega
    have h36 : 1 ≤ 3 * p * (6 * p - 1) := Nat.mul_pos (by omega) (by omega)
    have keyL : ((b - 1 : ℕ) : ZMod (p * N)) =
        ((3 * p * (6 * p - 1) - 1 : ℕ) : ZMod (p * N)) := by
      rw [Nat.cast_sub hb1, hb, Nat.cast_sub h36]
      push_cast [Nat.cast_sub h2n, Nat.cast_sub h6]
      rw [hnL]
      ring
    have hmodL := (ZMod.natCast_eq_natCast_iff' _ _ _).mp keyL
    have a1 := pow_modEq_mod 2 (b - 1) (p * N) (p ^ 2) heul
    rw [hmodL] at a1
    have fin := a1.symm.trans hX2
    rw [← hpm1] at fin
    rcases hp43 with rfl | rfl
    · rw [show (3 * 43 * (6 * 43 - 1) - 1) % (43 * (43 - 1)) = 14 * 46 by norm_num,
        pow_mul] at fin
      unfold Nat.ModEq at fin
      rw [Nat.pow_mod] at fin
      revert fin; decide
    · rw [show (3 * 127 * (6 * 127 - 1) - 1) % (127 * (127 - 1)) = 14 * 136 by norm_num,
        pow_mul] at fin
      unfold Nat.ModEq at fin
      rw [Nat.pow_mod] at fin
      revert fin; decide

end OMA.R_oeis_a190638_R2_H1_R1
