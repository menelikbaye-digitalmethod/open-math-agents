import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H1
-- Credit: @muhuuh

/-!
Write `a = v_2(n)`. If `a % (2 * k) = k` then `a / k` is odd and the Fermat number `2 ^ k + 1`
divides `2 * n` (`H1`, the unitary factor layer for the prime 2), so its odd prime factors
divide `n`. For a prime `w ∣ n` with `e = n.factorization w`, `e % (2 * d) = d` gives
`w ^ d + 1 ∣ 2 * n` (`H1` again). The only primes below 2100 dividing `n` are
2, 3, 5, 7, 19, 31, 223, 607, so a small prime factor of `w ^ d + 1` outside this list excludes
the class.
* Stratum `a % 4096 = 2048`: `974849` and `319489` divide `F11`. For `974849` the factors
  67, 13, 281, 353, 257 (d = 1, 2, 4, 16, 128) give `e % 8 = 0`, `e % 32 ≠ 16`, `e % 256 ≠ 128`;
  for `319489` the factors 43, 37, 17, 193, 257 (d = 1, 2, 4, 32, 128) give `e % 8 = 0`,
  `e % 64 ≠ 32`, `e % 256 ≠ 128`. Both are repeated primes, so both lie in `S`.
* Stratum `a % 8192 = 4096`: `26017793` divides `F12`; the factors 11, 17, 193, 257
  (d = 1, 8, 16, 64) give `e % 2 = 0`, `e % 16 ≠ 8`, `e % 32 ≠ 16`, `e % 128 ≠ 64`, so it lies
  in `S`.
* Stratum `a % 16384 = 8192`: `2710954639361` (Lucas certificate below) divides `F13`; the
  factors 59, 17, 97, 257 (d = 1, 8, 16, 128) give `e % 2 = 0`, `e % 16 ≠ 8`, `e % 32 ≠ 16`,
  `e % 256 ≠ 128`, so it lies in `S`.
`H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R2

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the forced repeated primes of the strata `k = 11`, `k = 12` and `k = 13`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    25000 ≤ z → z < 25005 * S.card →
    11 ≤ padicValNat 2 (padicValNat 2 n) → padicValNat 2 (padicValNat 2 n) ≤ 13 →
    2048 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n → 5 ≤ S.card →
    z ∈ ({114689, 163841, 188417, 778241, 974849} : Finset ℕ) →
    (padicValNat 2 n % 4096 = 2048 →
      974849 ∈ S ∧ n.factorization 974849 % 8 = 0 ∧ n.factorization 974849 % 32 ≠ 16 ∧
        n.factorization 974849 % 256 ≠ 128 ∧
      319489 ∈ S ∧ n.factorization 319489 % 8 = 0 ∧ n.factorization 319489 % 64 ≠ 32 ∧
        n.factorization 319489 % 256 ≠ 128) →
    (padicValNat 2 n % 8192 = 4096 →
      26017793 ∈ S ∧ n.factorization 26017793 % 2 = 0 ∧ n.factorization 26017793 % 16 ≠ 8 ∧
        n.factorization 26017793 % 32 ≠ 16 ∧ n.factorization 26017793 % 128 ≠ 64) →
    (padicValNat 2 n % 16384 = 8192 →
      2710954639361 ∈ S ∧ n.factorization 2710954639361 % 2 = 0 ∧
        n.factorization 2710954639361 % 16 ≠ 8 ∧ n.factorization 2710954639361 % 32 ≠ 16 ∧
        n.factorization 2710954639361 % 256 ≠ 128) →
    padicValNat 2 n ≤ A

lemma lucas_ne_one' {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)

theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine lucas_primality 2710954639361 (3 : ZMod 2710954639361) ?_
    (fun q hq hd => ?_)
  · rw [show 2710954639361 - 1 = 2710954639360 from by norm_num]
    reduce_mod_char
  · have e : 2710954639361 - 1 =
        [2 ^ 16, 5 ^ 1, 11 ^ 1, 752107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 2 = 1355477319680 from by norm_num]
      exact lucas_ne_one' (r := 2710954639360) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 5 = 542190927872 from by norm_num]
      exact lucas_ne_one' (r := 578004030706) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 11 = 246450421760 from by norm_num]
      exact lucas_ne_one' (r := 1306675758872) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 752107 = 3604480 from by norm_num]
      exact lucas_ne_one' (r := 213065350207) (by push_cast; reduce_mod_char)
        (by norm_num)


/-- Reduce `c ∣ w ^ d + 1` to a small modular computation. -/
theorem dvd_of_pow_mod {c w d : ℕ} (h : ((w % c) ^ d % c + 1 % c) % c = 0) : c ∣ w ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  exact h

/-- An odd prime factor of `w ^ d + 1` divides `n` when `e % (2 * d) = d`. -/
theorem key (L : H1) {n w d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hwp : w.Prime)
    (hwn : w ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hl : n.factorization w % (2 * d) = d) : c ∣ n := by
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcop.dvd_of_dvd_mul_left h2n

/-- A small prime factor of `w ^ d + 1` outside the list excludes `e % (2 * d) = d`. -/
theorem excl (L : H1) {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hwp : w.Prime) (hwn : w ∣ n) {d c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hlt : c < 2100) (hne : c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607) :
    n.factorization w % (2 * d) ≠ d := by
  intro hl
  obtain ⟨b, e, f, g, i, j, k⟩ := hne
  rcases hsmall c hc (key L hn hwp hwn hc hc2 hcd hl) hlt with h | h | h | h | h | h | h | h <;>
    contradiction

/-- A Fermat-type factor `2 ^ k + 1` with `a % (2 * k) = k` passes its odd factors to `n`. -/
theorem fermat_dvd (L : H1) {n k w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk0 : 0 < k)
    (hmod : padicValNat 2 n % (2 * k) = k) (hw : w ∣ 2 ^ k + 1) (hodd : Nat.Coprime w 2) :
    w ∣ n := by
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2l : n.factorization 2 % (2 * k) = k := by rw [hf]; exact hmod
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    intro h0
    rw [h0, Nat.zero_mod] at h2l
    omega)
  have hF : 2 ^ k + 1 ∣ 2 * n := L n 2 k hn Nat.prime_two h2n h2l
  exact hodd.dvd_of_dvd_mul_left (hw.trans hF)

/-- A prime of `n` with exponent at least 2 lies in `S`. -/
theorem mem_S {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hwp : w.Prime) (hw2 : w ≠ 2)
    (he : 2 ≤ n.factorization w) : w ∈ S :=
  (hS w).2 ⟨hwp, hw2, (hwp.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩

theorem p11a_prime : Nat.Prime 974849 := by norm_num
theorem p11b_prime : Nat.Prime 319489 := by norm_num

theorem F11a : 974849 ∣ 2 ^ 2048 + 1 := by
  have h : 974849 ∣ (2 ^ 64) ^ 32 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  exact h

theorem F11b : 319489 ∣ 2 ^ 2048 + 1 := by
  have h : 319489 ∣ (2 ^ 64) ^ 32 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  exact h

theorem p12_prime : Nat.Prime 26017793 := by norm_num

theorem F12 : 26017793 ∣ 2 ^ 4096 + 1 := by
  have h : 26017793 ∣ (2 ^ 64) ^ 64 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  exact h

theorem s1 : 11 ∣ 26017793 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem s8 : 17 ∣ 26017793 ^ 8 + 1 := dvd_of_pow_mod (by norm_num)
theorem s16 : 193 ∣ 26017793 ^ 16 + 1 := dvd_of_pow_mod (by norm_num)
theorem s64 : 257 ∣ 26017793 ^ 64 + 1 := dvd_of_pow_mod (by norm_num)

theorem facts12 (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 8192 = 4096) :
    26017793 ∈ S ∧ n.factorization 26017793 % 2 = 0 ∧ n.factorization 26017793 % 16 ≠ 8 ∧
      n.factorization 26017793 % 32 ≠ 16 ∧ n.factorization 26017793 % 128 ≠ 64 := by
  have hwp := p12_prime
  have hwn : 26017793 ∣ n :=
    fermat_dvd L hn (k := 4096) (by norm_num) (by omega) F12 (by norm_num)
  have hpos : 0 < n.factorization 26017793 := hwp.factorization_pos_of_dvd hn.2.ne' hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 11) (by norm_num) (by norm_num)
    s1 (by norm_num) (by norm_num)
  have e8 := excl L hn hsmall hwp hwn (d := 8) (c := 17) (by norm_num) (by norm_num)
    s8 (by norm_num) (by norm_num)
  have e16 := excl L hn hsmall hwp hwn (d := 16) (c := 193) (by norm_num) (by norm_num)
    s16 (by norm_num) (by norm_num)
  have e64 := excl L hn hsmall hwp hwn (d := 64) (c := 257) (by norm_num) (by norm_num)
    s64 (by norm_num) (by norm_num)
  exact ⟨mem_S hn hS hwp (by norm_num) (by omega), by omega, by omega, by omega, by omega⟩

theorem F13 : 2710954639361 ∣ 2 ^ 8192 + 1 := by
  have h : 2710954639361 ∣ (2 ^ 128) ^ 64 + 1 := dvd_of_pow_mod (by norm_num)
  rw [← pow_mul] at h
  exact h

theorem a1 : 67 ∣ 974849 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem a2 : 13 ∣ 974849 ^ 2 + 1 := dvd_of_pow_mod (by norm_num)
theorem a4 : 281 ∣ 974849 ^ 4 + 1 := dvd_of_pow_mod (by norm_num)
theorem a16 : 353 ∣ 974849 ^ 16 + 1 := dvd_of_pow_mod (by norm_num)
theorem a128 : 257 ∣ 974849 ^ 128 + 1 := dvd_of_pow_mod (by norm_num)

theorem b1 : 43 ∣ 319489 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem b2 : 37 ∣ 319489 ^ 2 + 1 := dvd_of_pow_mod (by norm_num)
theorem b4 : 17 ∣ 319489 ^ 4 + 1 := dvd_of_pow_mod (by norm_num)
theorem b32 : 193 ∣ 319489 ^ 32 + 1 := dvd_of_pow_mod (by norm_num)
theorem b128 : 257 ∣ 319489 ^ 128 + 1 := dvd_of_pow_mod (by norm_num)

theorem t1 : 59 ∣ 2710954639361 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem t8 : 17 ∣ 2710954639361 ^ 8 + 1 := dvd_of_pow_mod (by norm_num)
theorem t16 : 97 ∣ 2710954639361 ^ 16 + 1 := dvd_of_pow_mod (by norm_num)
theorem t128 : 257 ∣ 2710954639361 ^ 128 + 1 := dvd_of_pow_mod (by norm_num)

theorem facts11a (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 4096 = 2048) :
    974849 ∈ S ∧ n.factorization 974849 % 8 = 0 ∧ n.factorization 974849 % 32 ≠ 16 ∧
      n.factorization 974849 % 256 ≠ 128 := by
  have hwp := p11a_prime
  have hwn : 974849 ∣ n :=
    fermat_dvd L hn (k := 2048) (by norm_num) (by omega) F11a (by norm_num)
  have hpos : 0 < n.factorization 974849 := hwp.factorization_pos_of_dvd hn.2.ne' hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 67) (by norm_num) (by norm_num)
    a1 (by norm_num) (by norm_num)
  have e2 := excl L hn hsmall hwp hwn (d := 2) (c := 13) (by norm_num) (by norm_num)
    a2 (by norm_num) (by norm_num)
  have e4 := excl L hn hsmall hwp hwn (d := 4) (c := 281) (by norm_num) (by norm_num)
    a4 (by norm_num) (by norm_num)
  have e16 := excl L hn hsmall hwp hwn (d := 16) (c := 353) (by norm_num) (by norm_num)
    a16 (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    a128 (by norm_num) (by norm_num)
  exact ⟨mem_S hn hS hwp (by norm_num) (by omega), by omega, by omega, by omega⟩

theorem facts11b (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 4096 = 2048) :
    319489 ∈ S ∧ n.factorization 319489 % 8 = 0 ∧ n.factorization 319489 % 64 ≠ 32 ∧
      n.factorization 319489 % 256 ≠ 128 := by
  have hwp := p11b_prime
  have hwn : 319489 ∣ n :=
    fermat_dvd L hn (k := 2048) (by norm_num) (by omega) F11b (by norm_num)
  have hpos : 0 < n.factorization 319489 := hwp.factorization_pos_of_dvd hn.2.ne' hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 43) (by norm_num) (by norm_num)
    b1 (by norm_num) (by norm_num)
  have e2 := excl L hn hsmall hwp hwn (d := 2) (c := 37) (by norm_num) (by norm_num)
    b2 (by norm_num) (by norm_num)
  have e4 := excl L hn hsmall hwp hwn (d := 4) (c := 17) (by norm_num) (by norm_num)
    b4 (by norm_num) (by norm_num)
  have e32 := excl L hn hsmall hwp hwn (d := 32) (c := 193) (by norm_num) (by norm_num)
    b32 (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    b128 (by norm_num) (by norm_num)
  exact ⟨mem_S hn hS hwp (by norm_num) (by omega), by omega, by omega, by omega⟩

theorem facts13 (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 16384 = 8192) :
    2710954639361 ∈ S ∧ n.factorization 2710954639361 % 2 = 0 ∧
      n.factorization 2710954639361 % 16 ≠ 8 ∧ n.factorization 2710954639361 % 32 ≠ 16 ∧
      n.factorization 2710954639361 % 256 ≠ 128 := by
  have hwp := prime_2710954639361
  have hwn : 2710954639361 ∣ n :=
    fermat_dvd L hn (k := 8192) (by norm_num) (by omega) F13 (by norm_num)
  have hpos : 0 < n.factorization 2710954639361 := hwp.factorization_pos_of_dvd hn.2.ne' hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 59) (by norm_num) (by norm_num)
    t1 (by norm_num) (by norm_num)
  have e8 := excl L hn hsmall hwp hwn (d := 8) (c := 17) (by norm_num) (by norm_num)
    t8 (by norm_num) (by norm_num)
  have e16 := excl L hn hsmall hwp hwn (d := 16) (c := 97) (by norm_num) (by norm_num)
    t16 (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    t128 (by norm_num) (by norm_num)
  exact ⟨mem_S hn hS hwp (by norm_num) (by omega), by omega, by omega, by omega, by omega⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1.H1 := by
  intro L H
  obtain ⟨A, hA⟩ := H
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk11 hk13 h2048 hnot16 hc5 hzm
  refine hA n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk11 hk13 h2048 hnot16 hc5 hzm ?_ ?_ ?_
  · intro hm
    obtain ⟨a1, a2, a3, a4⟩ := facts11a L hn hS hsmall hm
    obtain ⟨b1, b2, b3, b4⟩ := facts11b L hn hS hsmall hm
    exact ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩
  · intro hm
    exact facts12 L hn hS hsmall hm
  · intro hm
    exact facts13 L hn hS hsmall hm

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R2
